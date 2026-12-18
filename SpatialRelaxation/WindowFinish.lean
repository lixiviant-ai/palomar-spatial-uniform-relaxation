module

public import SpatialRelaxation.WindowSpread
public import SpatialRelaxation.WindowEnableCore

/-! A marked species occupies almost the entire domain after one time unit. -/

@[expose] public section

open MeasureTheory Set

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X]
    {N : Network S E} {hi : ℝ}

/-- Choose a regular intermediate slice by averaging over the first unit
interval. The endpoint of that interval need not itself be regular.
The resulting threshold is independent of the track and both endpoint times. -/
theorem windowFinish (μ : Measure X) [IsProbabilityMeasure μ]
    {q : S → ℝ} {w : ∀ i, PresenceFamily N n hi i} {lo B : ℝ}
    (F : ℝ) {P : ℝ} (T : ℝ) (i : S) {b p η : ℝ}
    (hq : ∀ j, 0 < q j) (hw : (w i).coversBoxes) (hB : 0 ≤ B)
    (hl : 0 < lo) (hP : 0 ≤ P) (hb : 0 < b) (hp : 0 < p) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ {v R}, WindowTrack μ q w lo B F P T v R →
      ∀ a ∈ R, ∀ t ∈ R, a+1 ≤ t → t ≤ T → p ≤ μ.real {x | b < v a x i} →
        μ.real {x | v t x i ≤ d} < η := by
  obtain ⟨c,hc,spread⟩ := windowSpread μ F T i hq hw hB hl hP hb hp
    (show 0 < η/16 by positivity)
  obtain ⟨d,hd,last⟩ := windowSpreadSlice μ lo F P T i hq hw hB hc hη
  refine ⟨d,hd,?_⟩
  intro v R h a ha t ht hat hT mark
  have bad := spread h a ha t ht ((lt_add_one a).le.trans hat) hT mark
  let τ := (volume : Measure ℝ).restrict (Ioc a (a+1))
  let _ : IsProbabilityMeasure τ := unit_probability a
  let ν := τ.prod μ
  let D := {y : ℝ × X | v y.1 y.2 i ≤ c}
  let G := {y : ℝ × X | c < v y.1 y.2 i}
  have small : ν.real D ≤ η/16 := by
    have sub : ν ≤ (volume.restrict (Ioc a t)).prod μ :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hat) le_rfl) le_rfl
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (sub D)).trans bad
  have good : ∃ r ∈ R, r ∈ Ioc a (a+1) ∧ 1-η/8 ≤ μ.real {x | c < v r x i} := by
    by_contra! absent
    have mg : MeasurableSet G := measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp h.meas)
    have upper : ν.real G ≤ 1-η/8 := by
      apply unit_volume_upper mg
      filter_upwards [ae_restrict_of_ae h.full,ae_restrict_mem measurableSet_Ioc] with r hr m
      exact (absent r (hr ((h.nonneg a ha).trans m.1.le)) m).le
    have cover : (univ : Set (ℝ × X)) ⊆ D ∪ G := fun y _ => le_or_gt (v y.1 y.2 i) c
    have htot := (measureReal_mono (μ := ν) cover).trans
      ((measureReal_union_le _ _).trans (add_le_add small upper))
    rw [probReal_univ] at htot
    linarith only [htot,hη]
  obtain ⟨r,hr,hm,hmass⟩ := good
  exact last h r hr t ht (hm.2.trans hat) hT hmass

end SpatialRDAttractor.Entry

