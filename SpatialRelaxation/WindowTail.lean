module

public import SpatialRelaxation.WindowSeed

/-! Uniform removal of large concentrations on spatial slices in Lemma 4.1. -/

@[expose] public section

open MeasureTheory Real Set

namespace SpatialRDAttractor.Entry

variable {Y S : Type*} [MeasurableSpace Y] [Fintype S]

/-- A lower bound on an event survives discarding any measurable exceptional
set of volume at most η, provided the integrand is nonnegative elsewhere. -/
theorem windowEvent {μ : Measure Y} [IsFiniteMeasure μ] {E D : Set Y} {a η : ℝ} {F : Y → ℝ}
    (mE : MeasurableSet E) (mD : MeasurableSet D) (ha : 0 ≤ a) (hD : μ.real Dᶜ ≤ η)
    (hi : Integrable F μ) (hn : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hl : ∀ᵐ x ∂μ, x ∈ E → x ∈ D → a ≤ F x) :
    a * (μ.real E - η) ≤ ∫ x, F x ∂μ := by
  have he : E ⊆ (E ∩ D) ∪ Dᶜ := by
    intro x hx
    by_cases h : x ∈ D
    · exact .inl ⟨hx,h⟩
    · exact .inr h
  have hb : μ.real E - η ≤ μ.real (E ∩ D) := by
    apply sub_le_iff_le_add.mpr
    exact (measureReal_mono he).trans ((measureReal_union_le _ _).trans (add_le_add_right hD _))
  have hm : ∀ᵐ x ∂μ, (E ∩ D).indicator (fun _ => a) x ≤ F x := by
    filter_upwards [hn,hl] with x hx hx'
    by_cases h : x ∈ E ∩ D
    · rw [indicator_of_mem h]
      exact hx' h.1 h.2
    · rw [indicator_of_notMem h]
      exact hx
  have h := integral_mono_ae ((integrable_const a).indicator (mE.inter mD)) hi hm
  rw [integral_indicator (mE.inter mD), setIntegral_const, smul_eq_mul, mul_comm] at h
  exact (mul_le_mul_of_nonneg_left hb ha).trans h

theorem windowBox_measurable {v : Y → S → ℝ} (mv : Measurable v) (K : ℝ) :
    MeasurableSet {x | ∀ i, v x i ≤ K} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply i).comp mv) measurable_const

/-- One entropy sublevel gives a common box for all coordinates at once.
Outside it the pointwise entropy exceeds the sublevel, so the bound on its
integral directly controls the discarded volume. -/
theorem windowBox (μ : Measure Y) [IsProbabilityMeasure μ] {q : S → ℝ} {B η : ℝ}
    (hq : ∀ i, 0 < q i) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ v : Y → S → ℝ, Measurable v →
      (∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) → Integrable (fun x => entropy q (v x)) μ →
      (∫ x, entropy q (v x) ∂μ) ≤ B → μ.real {x | ¬ ∀ i, v x i ≤ K} ≤ η := by
  let M := 1 + B / η
  have hp : 0 < M := by unfold M; positivity
  obtain ⟨K,hK,hbox⟩ := entropy_box hq M
  refine ⟨K,hK,fun v mv hn he hlim => ?_⟩
  let E := {x | ¬ ∀ i, v x i ≤ K}
  have mE : MeasurableSet E := (windowBox_measurable mv K).compl
  have h : M * (μ.real E - 0) ≤ ∫ x, entropy q (v x) ∂μ := by
    refine windowEvent mE (MeasurableSet.univ (α := Y)) hp.le (by simp) he ?_ ?_
    · filter_upwards [hn] with x hx
      exact Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq i)
    · filter_upwards [hn] with x hx he' _
      exact le_of_not_gt fun ht => he' (hbox (v x) hx ht.le)
  rw [sub_zero] at h
  apply le_of_mul_le_mul_left _ hp
  refine h.trans (hlim.trans ?_)
  unfold M
  rw [add_mul, one_mul, div_mul_cancel₀ _ hη.ne']
  exact le_add_of_nonneg_left hη.le

end SpatialRDAttractor.Entry

