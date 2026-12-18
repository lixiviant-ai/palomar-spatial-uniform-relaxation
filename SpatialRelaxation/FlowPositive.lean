module

public import SpatialRelaxation.FlowFailure

/-! Simultaneous lower bounds on a finite window for a failure sequence. -/

@[expose] public section

open MeasureTheory Set

namespace SpatialRDAttractor.Entry.SpatialFlow.Failure

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B γ : ℝ} (h : Failure U N q lo hi B γ)

/-- One floor for every species and every trajectory in a fixed finite window.
Dividing by one plus the species count also covers the empty species set. -/
theorem windowAll (L : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ j, ∀ t ∈ h.D j, (Fintype.card S:ℝ)+1 ≤ t → t ≤ L →
      (domainMeasure U).real {x | ∃ i, (h.g j).u t x i ≤ d} < η := by
  let r : Ioi (0:ℝ) := ⟨η / ((Fintype.card S:ℝ)+1), div_pos he (by positivity)⟩
  refine ⟨h.d L r,h.dp L r,?_⟩
  intro j t ht hl hu
  let D := fun i => {x | (h.g j).u t x i ≤ h.d L r}
  have sub : {x | ∃ i, (h.g j).u t x i ≤ h.d L r} ⊆ ⋃ i, D i :=
    fun _ hx => mem_iUnion.mpr hx
  refine lt_of_le_of_lt ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)) ?_
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => (h.window j L r t ht hl hu i).le)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card S:ℝ) * (η / ((Fintype.card S:ℝ)+1)) < η
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

/-- Each regular slice beyond the initial delay is strictly positive
almost everywhere, without any pointwise lower bound independent of time. -/
theorem positive_ae (j : ℕ) {t : ℝ} (ht : t ∈ h.D j)
    (hl : (Fintype.card S:ℝ)+1 ≤ t) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < (h.g j).u t x i := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  by_contra! hp
  obtain ⟨d,hd,cap⟩ := h.windowAll t hp
  apply (cap j t ht hl le_rfl).not_ge
  refine measureReal_mono ?_
  rintro x ⟨i,hi⟩
  exact ⟨i, hi.trans hd.le⟩

end SpatialRDAttractor.Entry.SpatialFlow.Failure

