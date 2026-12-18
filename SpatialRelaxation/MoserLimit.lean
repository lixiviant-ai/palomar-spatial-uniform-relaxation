module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

/-- A dyadic sequence of moments already detects every level above
the proposed essential bound, even when that bound vanishes. -/
theorem moser_limit {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} {B : ℝ} (bp : 0 ≤ B) (mf : Measurable f)
    (int : ∀ j : ℕ, Integrable (fun z => |f z|^(2^j : ℕ)) ν)
    (mom : ∀ j : ℕ, (∫ z, |f z|^(2^j : ℕ) ∂ν) ≤ B^(2^j : ℕ)) :
    ∀ᵐ z ∂ν, |f z| ≤ B := by
  have level (a : ℝ) (ab : B < a) : ∀ᵐ z ∂ν, |f z| ≤ a := by
    let s := {z | a < |f z|}
    have ms : MeasurableSet s := measurableSet_lt measurable_const (continuous_abs.measurable.comp mf)
    have ap := bp.trans_lt ab
    have bound (j : ℕ) : ν.real s ≤ (B/a)^(2^j : ℕ) := by
      let p := (2^j : ℕ)
      rw [div_pow,le_div_iff₀ (pow_pos ap _)]
      have h : (∫ z, s.indicator (fun _ => a^p) z ∂ν) ≤ ∫ z, |f z|^p ∂ν := by
        refine integral_mono ((integrable_const _).indicator ms) (int j) ?_
        intro z
        by_cases hz : z ∈ s
        · rw [Set.indicator_of_mem hz]
          exact pow_le_pow_left₀ ap.le (le_of_lt hz) _
        rw [Set.indicator_of_notMem hz]
        exact pow_nonneg (abs_nonneg _) _
      rw [integral_indicator_const _ ms,smul_eq_mul] at h
      exact h.trans (mom j)
    have cv := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bp ap.le)
      ((div_lt_one ap).mpr ab)
    have dy : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    have zero : ν.real s = 0 := le_antisymm
      (ge_of_tendsto (cv.comp dy) (Eventually.of_forall bound)) measureReal_nonneg
    rw [ae_iff]
    simpa only [s,not_le] using (measureReal_eq_zero_iff (measure_ne_top ν s)).mp zero
  have seq (j : ℕ) := level (B+1/((j : ℝ)+1)) (lt_add_of_pos_right _ (by positivity))
  have cv := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add B
  rw [add_zero] at cv
  filter_upwards [ae_all_iff.mpr seq] with z hz
  exact ge_of_tendsto cv (Eventually.of_forall hz)

end SpatialRDAttractor.Entry

