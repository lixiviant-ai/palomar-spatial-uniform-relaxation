module

public import SpatialRelaxation.EulerBlendLocal

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T L : ℝ}

/-- The larger cylinder already excludes negative times. Its restriction
to times strictly below the shorter endpoint is the shorter cylinder. -/
theorem cylMeasure_restrict (tl : T ≤ L) :
    (cylMeasure U L).restrict (Iio T ×ˢ univ) = cylMeasure U T := by
  have eq : Iio T ∩ Ico 0 L = Ico 0 T := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le tl⟩⟩
  unfold cylMeasure
  rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict measurableSet_Iio,eq]

theorem cylMeasure_mono (tl : T ≤ L) : cylMeasure U T ≤ cylMeasure U L := by
  rw [← cylMeasure_restrict tl]
  exact Measure.restrict_le_self

/-- A zero terminal node eliminates the entire tail, so integrating the
blend requires no additional control of the field after the last cell. -/
theorem euler_blend_restrict {τ : ℝ} (hp : 0 < τ) (m : ℕ) (mt : (m:ℝ)*τ = T)
    (tl : T ≤ L) {b : ℕ → (Fin n → ℝ) → ℝ} (be : b m = 0)
    (F : ℝ × (Fin n → ℝ) → ℝ) :
    (∫ z, cellBlend τ m b z * F z ∂cylMeasure U L) =
      ∫ z, cellBlend τ m b z * F z ∂cylMeasure U T := by
  have full (i : ℕ) (r : ℝ) (hr : ((i:ℝ)+1)*τ ≤ r) : cellRamp τ i r = 1 := by
    have a : 1 ≤ (r-i*τ)/τ := by
      rw [le_div_iff₀ hp]
      linarith only [hr]
    rw [cellRamp,min_eq_left a,max_eq_right zero_le_one]
  rw [← cylMeasure_restrict tl]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have h : T ≤ z.1 := le_of_not_gt fun lt => hz ⟨lt,mem_univ _⟩
  rw [cellBlend,nodeBlend_end hp full _ m (mt.trans_le h),be,Pi.zero_apply,zero_mul]

end SpatialRDAttractor.Entry
