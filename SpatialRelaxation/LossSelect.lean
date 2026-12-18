module

public import SpatialRelaxation.BudgetLimit

/-! A regular low-loss slice from a small space-time dissipation budget. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SpatialRDAttractor.Entry

/-- The closed-cone reaction loss may be infinite at the boundary.
Lower semicontinuity suffices for its measurability. -/
theorem totalLoss_measurable {S E Y : Type*} [Fintype S] [Fintype E] [MeasurableSpace Y]
    {n : ℕ} (N : Network S E) {q : S → ℝ} {u : Y → S → ℝ}
    {p : Y → Fin n → S → ℝ} {A : Y → S → Fin n → Fin n → ℝ}
    (hq : ∀ i, 0 < q i) (mu : Measurable u) (mp : Measurable p) (ma : Measurable A) :
    Measurable (fun y => totalLoss N q (u y) (p y) (A y)) := by
  unfold totalLoss diffusion
  refine ((N.extendedDissipation_lsc hq).measurable.comp mu).add
    (ENNReal.continuous_ofReal.measurable.comp ?_)
  fun_prop

/-- Select within a prescribed full-measure set of times. The factor two
allows a strict contradiction without any pointwise estimate on L. -/
theorem lossSelect {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {t δ : ℝ} {P : ℝ → Prop} {L : ℝ × X → ℝ≥0∞}
    (hL : Measurable L) (hδ : 0 < δ)
    (hp : ∀ᵐ r ∂volume.restrict (Ioc t (t+1)), P r)
    (h : (∫⁻ z, L z ∂(volume.restrict (Ioc t (t+1))).prod μ) ≤ ENNReal.ofReal δ) :
    ∃ r ∈ Ioc t (t+1), P r ∧ (∫⁻ x, L (r,x) ∂μ) ≤ ENNReal.ofReal (2*δ) := by
  by_contra! bad
  rw [lintegral_prod _ hL.aemeasurable] at h
  have lower : (∫⁻ _r, ENNReal.ofReal (2*δ) ∂volume.restrict (Ioc t (t+1))) ≤
      ENNReal.ofReal δ := by
    refine (lintegral_mono_ae ?_).trans h
    filter_upwards [hp, ae_restrict_mem measurableSet_Ioc] with r hr hmem
    exact (bad r hmem hr).le
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
    add_sub_cancel_left, ENNReal.ofReal_one, mul_one] at lower
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).mpr (by linarith : δ < 2*δ) |>.not_ge lower

end SpatialRDAttractor.Entry

