module

public import SpatialRelaxation.FlowLimits
public import SpatialRelaxation.MeanContinuous

@[expose] public section

open MeasureTheory Set

namespace SpatialRDAttractor.Entry.SpatialFlow.Failure

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B γ : ℝ}

/-- The continuous face mass agrees with the physical mass on a dense set.
A further full-measure refinement may specify the regular endpoints for the caps. -/
theorem trace [IsProbabilityMeasure (domainMeasure U)] (h : Failure U N q lo hi B γ)
    (hq : N.Balanced q) (Z : Finset S) (Q : ℕ → Set ℝ)
    (full : ∀ j, ∀ᵐ t : ℝ, 0 < t → t ∈ Q j) :
    ∃ (x : ℕ → ℝ → ℝ) (R : ℕ → Set ℝ), (∀ j, Continuous (x j)) ∧
      (∀ j, Dense (R j)) ∧ (∀ j, ∀ᵐ t : ℝ, 0 < t → t ∈ R j) ∧
      ∀ j t, t ∈ R j → 0 < t → t ∈ h.D j ∧ t ∈ Q j ∧ x j t = ∑ i ∈ Z, h.mean j t i := by
  choose m c _ eq using fun j =>
    (h.ad j).continuous_mean (h.reg j).toEnergyTimes hq.1
  let x (j : ℕ) (t : ℝ) := ∑ i ∈ Z, m j t i
  let R (j : ℕ) := {t : ℝ | 0 < t → t ∈ h.D j ∧ t ∈ Q j ∧ x j t = ∑ i ∈ Z, h.mean j t i}
  have ae (j) : ∀ᵐ t : ℝ, t ∈ R j := by
    filter_upwards [(h.reg j).full,full j,eq j] with t ht qt et tp
    exact ⟨ht tp,qt tp,Finset.sum_congr rfl fun i _ => et tp i⟩
  refine ⟨x,R,?_,fun j => Measure.dense_of_ae (ae j),
    fun j => (ae j).mono fun _ ht _ => ht,fun _ _ ht => ht⟩
  intro j
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (c j)

end SpatialRDAttractor.Entry.SpatialFlow.Failure
