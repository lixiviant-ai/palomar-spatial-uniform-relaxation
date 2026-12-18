module

public import SpatialRelaxation.WindowTail
public import SpatialRelaxation.WindowProduction

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {X S : Type*} [MeasurableSpace X] [Fintype S]

/-- On an interval of length one a uniform bound on the spatial measures
of measurable time sections is also a bound on their space-time measure. -/
theorem unit_volume_upper {μ : Measure X} [IsProbabilityMeasure μ] {a C : ℝ}
    {D : Set (ℝ × X)} (md : MeasurableSet D)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a (a+1)), μ.real {x | (t,x) ∈ D} ≤ C) :
    ((volume.restrict (Ioc a (a+1))).prod μ).real D ≤ C := by
  let τ := (volume : Measure ℝ).restrict (Ioc a (a+1))
  let g := D.indicator (fun _ => (1 : ℝ))
  have ig : Integrable g (τ.prod μ) := (integrable_const _).indicator md
  have b : (∫ t, ∫ x, g (t,x) ∂μ ∂τ) ≤ ∫ _ : ℝ, C ∂τ := by
    refine integral_mono_ae ig.integral_prod_left (integrable_const _) ?_
    filter_upwards [h] with t ht
    have mt : MeasurableSet {x | (t,x) ∈ D} := (measurable_const.prodMk measurable_id) md
    have eq : (fun x => g (t,x)) = {x | (t,x) ∈ D}.indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases e : (t,x) ∈ D <;> simp [g, Set.indicator, e]
    rw [eq, integral_indicator_const _ mt, smul_eq_mul, mul_one]
    exact ht
  rw [← integral_prod _ ig, integral_const, smul_eq_mul] at b
  have ht : τ.real univ = 1 := by
    unfold τ
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc]
    simp
  rw [ht, one_mul] at b
  unfold g at b
  rwa [integral_indicator_const _ md, smul_eq_mul, mul_one] at b

theorem unit_probability (a : ℝ) :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc a (a+1))) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

/-- The union of all insufficient-input events uses at most a quarter
of a unit window, also when the source complex is empty. -/
theorem input_union {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {z : Y → S → ℝ} {b : ℝ} {m : S → ℕ}
    (small : ∀ k, 0 < m k → ν.real {y | z y k ≤ b} ≤ 1/(4*((Fintype.card S:ℝ)+1))) :
    ν.real (⋃ k, {y | 0 < m k ∧ z y k ≤ b}) ≤ 1/4 := by
  let c := (Fintype.card S : ℝ)
  have hp : 0 ≤ c := Nat.cast_nonneg _
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : S, 1/(4*(c+1)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h : 0 < m k
      · exact (measureReal_mono (fun y hy => hy.2)).trans (small k h)
      · simp only [h, false_and, Set.ofPred_false, measureReal_empty]
        positivity
    _ ≤ 1 / 4 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change c * (1 / (4*(c+1))) ≤ _
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith

end SpatialRDAttractor.Entry
