module

public import SpatialRelaxation.EulerTimeCells
public import SpatialRelaxation.EulerGridSlope
public import SpatialRelaxation.EulerSampleLimit

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

/-- Pass to the derivative of the time test on a refining grid. The
initial pairing stays fixed at each mesh size. -/
theorem euler_time_limit {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {T K M L : ℝ}
    {h : ℕ → ℝ} {m : ℕ → ℕ} (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, (m j:ℝ)*h j = T)
    {v : ℕ → ℕ → (Fin n → ℝ) → ℝ} {w : (Fin n → ℝ) → ℝ}
    {u : ℝ × (Fin n → ℝ) → ℝ} {η : ℝ → (Fin n → ℝ) → ℝ}
    (mv : ∀ j k, MemLp (v j k) 2 (domainMeasure U))
    (bv : ∀ j k, ∀ᵐ x ∂domainMeasure U, |v j k x| ≤ K)
    (init : ∀ j, v j 0 = w)
    (cv : ∀ᵐ z ∂cylMeasure U T,
      Tendsto (fun j => v j (⌊z.1/h j⌋₊+1) z.2) atTop (𝓝 (u z)))
    (ce : Continuous (Function.uncurry η)) (se : ∀ x, ContDiff ℝ 1 (fun t => η t x))
    (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (de : ∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η r x) t| ≤ L) :
    Tendsto (fun j => ∫ x, v j 0 x * η (((0:ℕ):ℝ)*h j) x +
      ∑ k ∈ Finset.range (m j), v j (k+1) x *
        (η (((k+1:ℕ):ℝ)*h j) x - η ((k:ℝ)*h j) x) ∂domainMeasure U)
      atTop (𝓝 ((∫ x, w x * η 0 x ∂domainMeasure U) +
        ∫ z, deriv (fun t => η t z.2) z.1 * u z ∂cylMeasure U T)) := by
  let a := fun j (k : ℕ) => η ((k:ℝ)*h j)
  have ma (j k) : MemLp (a j k) 2 (domainMeasure U) := by
    have c : Continuous (a j k) := ce.comp (continuous_const.prodMk continuous_id')
    exact MemLp.of_bound c.aestronglyMeasurable M
      (ae_of_all _ (be _ (mul_nonneg (Nat.cast_nonneg k) (hp j).le)))
  let G := fun j (z : ℝ × (Fin n → ℝ)) =>
    (a j (⌊z.1/h j⌋₊+1) z.2-a j ⌊z.1/h j⌋₊ z.2)/h j * v j (⌊z.1/h j⌋₊+1) z.2
  have mg (j) : AEStronglyMeasurable (G j) (cylMeasure U T) := by
    have a₀ := (euler_sample_lift (hp j) _ (mt j) (ma j)).1
    have a₁ := (euler_sample_lift (hp j) _ (mt j) (w := fun k => a j (k+1))
      fun k => ma j (k+1)).1
    have v₁ := (euler_sample_lift (hp j) _ (mt j) (w := fun k => v j (k+1))
      fun k => mv j (k+1)).1
    simp only [G,div_eq_mul_inv]
    exact (((a₁.sub a₀).mul_const (h j)⁻¹).integrable_mul v₁).aestronglyMeasurable
  have bg (j) : ∀ᵐ z ∂cylMeasure U T, ‖G j z‖ ≤ L*K := by
    have vb : ∀ᵐ z ∂cylMeasure U T, ∀ k, |v j k z.2| ≤ K :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr (bv j))
    filter_upwards [cyl_interior U T,vb] with z hz hb
    have e := euler_grid_slope_bound (hp j) hz.1.le (se z.2) (fun r hr => de r hr z.2)
    unfold G a
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Nat.cast_succ]
    exact mul_le_mul e (hb _) (abs_nonneg _) ((abs_nonneg _).trans e)
  have lim : Tendsto (fun j => ∫ z, G j z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, deriv (fun t => η t z.2) z.1 * u z ∂cylMeasure U T)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => L*K) mg (integrable_const _) bg ?_
    filter_upwards [cyl_interior U T,cv] with z hz hc
    simp only [G,a,Nat.cast_succ]
    exact (euler_grid_slope hp ht hz.1.le (se z.2)).mul hc
  refine (lim.const_add (∫ x, w x * η 0 x ∂domainMeasure U)).congr'
    (Eventually.of_forall fun j => ?_)
  simpa only [G,a,init j,Nat.cast_zero,zero_mul] using
    (euler_time_cells (hp j) _ (mt j) (ma j) (mv j)).symm

end SpatialRDAttractor.Entry
