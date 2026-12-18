module

public import SpatialRelaxation.NeumannTruncLimit

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem bounded_mul_L2 {s y : X → ℝ} (ms : AEStronglyMeasurable s μ)
    {K : ℝ} (bs : ∀ᵐ x ∂μ, |s x| ≤ K) (my : MemLp y 2 μ) : MemLp (s*y) 2 μ := by
  refine (my.const_mul K).mono (ms.mul my.aestronglyMeasurable) ?_
  filter_upwards [bs] with x hx
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self _)) (abs_nonneg _)

theorem bounded_multiplier_limit {a b : ℕ → X → ℝ} {v w : X → ℝ}
    (ma : ∀ j, MemLp (a j) 2 μ) (mv : MemLp v 2 μ)
    (mb : ∀ j, AEStronglyMeasurable (b j) μ) (mw : AEStronglyMeasurable w μ)
    {K : ℝ} (bb : ∀ j x, |b j x| ≤ K)
    (la : Tendsto (fun j => ∫ x, (a j x-v x)^2 ∂μ) atTop (𝓝 0))
    (lb : ∀ᵐ x ∂μ, Tendsto (fun j => b j x) atTop (𝓝 (w x))) :
    Tendsto (fun j => ∫ x, (b j x*a j x - w x*v x)^2 ∂μ) atTop (𝓝 0) := by
  have bw : ∀ᵐ x ∂μ, |w x| ≤ K := by
    filter_upwards [lb] with x hx
    exact le_of_tendsto hx.abs (Eventually.of_forall fun j => bb j x)
  have m := bounded_mul_L2 mw bw mv
  have s (j) := (bounded_mul_L2 (mb j) (Eventually.of_forall (bb j)) mv).sub m
  have t : Tendsto (fun j => ∫ x, (b j x*v x - w x*v x)^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x => (K+K)^2 * (v x)^2)
    · exact fun j => (s j).integrable_sq.aestronglyMeasurable
    · exact mv.integrable_sq.const_mul _
    · intro j
      filter_upwards [bw] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sub_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (bb j x) hx)) _
    filter_upwards [lb] with x hx
    simpa using (((hx.mul_const (v x)).sub_const (w x*v x)).pow 2)
  have r : Tendsto (fun j => ∫ x, (K*(a j x-v x))^2 ∂μ) atTop (𝓝 0) := by
    simp_rw [mul_pow,integral_const_mul]
    simpa only [mul_zero] using la.const_mul (K^2)
  refine Truncation.sq_limit (a := fun j x => K*(a j x-v x))
    (b := fun j x => b j x*v x-w x*v x)
    (fun j => ((ma j).sub mv).const_mul K) s
    (fun j => (bounded_mul_L2 (mb j) (Eventually.of_forall (bb j)) (ma j)).sub m)
    r t (fun j x => ?_)
  have h := abs_sub_le (b j x*a j x) (b j x*v x) (w x*v x)
  rw [← mul_sub,abs_mul] at h
  rw [abs_mul K]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right ((bb j x).trans (le_abs_self _))
    (abs_nonneg _)) le_rfl)

end SpatialRDAttractor.Entry
