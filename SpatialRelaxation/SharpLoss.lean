module

public import SpatialRelaxation.SharpObserve
public import SpatialRelaxation.ProfileExpansion

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

theorem sharp_small {ξ P D : ℝ} (xp : 0 < ξ) (pp : 0 < P) (dp : 0 < D)
    (ρ : ℝ) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
      P*exp (-(ρ+ξ)*t) ≤ D*((1+t)^k*exp (-ρ*t)) := by
  refine ⟨P/D/ξ,by positivity,?_⟩
  intro t late
  have pt := (show 0 < P/D/ξ by positivity).trans_le late
  have a : P/D ≤ exp (ξ*t) := by
    refine ((div_le_iff₀ xp).mp late).trans ?_
    linarith only [add_one_le_exp (ξ*t)]
  have h : P*exp (-(ξ*t)) ≤ D := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm D]
    exact (div_le_iff₀ dp).mp a
  rw [show -(ρ+ξ)*t = -(ξ*t)+ -ρ*t by ring,exp_add,← mul_assoc,← mul_assoc D]
  exact mul_le_mul_of_nonneg_right
    (h.trans (le_mul_of_one_le_right dp.le (one_le_pow₀ (by linarith)))) (exp_pos _).le

theorem sharp_square {S J : Type*} [Fintype S] (s : Finset J) (j : J)
    (hj : j ∈ s) (Y : J → S → ℝ) :
    ‖Y j‖^2 ≤ ∑ l ∈ s, ∑ i, Y l i^2 := by
  refine le_trans (b := ∑ i, Y j i^2) ?_
    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hj)
  have h : ‖Y j‖ ≤ √(∑ i, Y j i^2) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs,← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S] {q : S → ℝ}
    {b : NeumannBasis U} {s : Finset b.ι}

theorem sharp_triangle [IsFiniteMeasure (domainMeasure U)]
    (u : (Fin n → ℝ) → S → ℝ) (iu : ∀ i, Integrable (fun x => u x i) (domainMeasure U))
    (q : S → ℝ) (s : Finset b.ι) (Y : b.ι → S → ℝ) :
    (∑ i, ∫ x, |√(q i)*b.synthesis s Y x i| ∂domainMeasure U) ≤
      (∑ i, ∫ x, |u x i-q i| ∂domainMeasure U) + profileError U q u (b.synthesis s Y) := by
  unfold profileError
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have a := (iu i).sub (integrable_const (q i))
  have z := (b.synthesis_integrable s Y i).const_mul (√(q i))
  erw [← integral_add a.abs (a.sub z).abs]
  refine integral_mono z.abs (a.abs.add (a.sub z).abs) fun x => ?_
  simpa only [Pi.add_apply,Pi.sub_apply,sub_sub_cancel] using
    abs_sub (u x i-q i) (u x i-q i-√(q i)*b.synthesis s Y x i)

end SpatialRDAttractor.Entry

