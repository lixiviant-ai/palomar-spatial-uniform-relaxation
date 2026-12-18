module

public import SpatialRelaxation.PresenceProduction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! From local production at a regular slice to propagation on the whole spatial domain. -/

@[expose] public section

open MeasureTheory

namespace SpatialRDAttractor.Network

variable {S I Ω : Type*} [Fintype S] [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Ω → S → ℝ} (N : Network S I)

/-- An enabled arrow for the almost-everywhere support is enabled pointwise
outside one common null set, since there are finitely many inputs.
This implication does not require the spatial dichotomy. -/
theorem ae_closed_support (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i)
    (hp : ∀ᵐ x ∂μ, ∀ i, u x i = 0 → N.production (u x) i = 0) :
    N.ClosedSupport {i | ∀ᵐ x ∂μ, 0 < u x i} := by
  intro e he i hi
  have hall : ∀ᵐ x ∂μ, ∀ j, 0 < N.src e j → 0 < u x j := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : 0 < N.src e j
    · exact (show ∀ᵐ x ∂μ, 0 < u x j from he j h).mono fun _ hx _ => hx
    · exact Filter.Eventually.of_forall fun _ hj => (h hj).elim
  change ∀ᵐ x ∂μ, 0 < u x i
  filter_upwards [hn,hp,hall] with x hx hx' ha
  exact N.closed_of_production_zero hx hx' e ha i hi

/-- The spatial dichotomy turns an exclusion of total absence into positivity
almost everywhere. Every species in the reaction closure is then present. -/
theorem ae_presence_closure {P : Set S} (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i)
    (hd : ∀ i, (∀ᵐ x ∂μ, u x i = 0) ∨ (∀ᵐ x ∂μ, 0 < u x i))
    (hp : ∀ᵐ x ∂μ, ∀ i, u x i = 0 → N.production (u x) i = 0)
    (hi : ∀ i ∈ P, ¬ ∀ᵐ x ∂μ, u x i = 0) :
    ∀ᵐ x ∂μ, ∀ i ∈ N.closure P, 0 < u x i := by
  have hs : P ⊆ {i | ∀ᵐ x ∂μ, 0 < u x i} := fun i h => (hd i).resolve_left (hi i h)
  apply ae_all_iff.mpr
  intro i
  by_cases h : i ∈ N.closure P
  · exact (show ∀ᵐ x ∂μ, 0 < u x i from h _ hs (N.ae_closed_support hn hp)).mono
      fun _ hx _ => hx
  · exact Filter.Eventually.of_forall fun _ hj => (h hj).elim

/-- A seeded initial mean forces simultaneous positivity almost everywhere
on every slice retaining its initially present species and satisfying the
production condition on zero sets. -/
theorem seeded_ae_positive {m : S → ℝ} (hm : ∀ i, 0 ≤ m i) (hs : N.Seeded m)
    (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i)
    (hp : ∀ᵐ x ∂μ, ∀ i, u x i = 0 → N.production (u x) i = 0)
    (hi : ∀ i, 0 < m i → ∀ᵐ x ∂μ, 0 < u x i) :
    ∀ᵐ x ∂μ, ∀ i, 0 < u x i := by
  apply ae_all_iff.mpr
  intro i
  have h : i ∈ N.closure {j | 0 < m j} := by
    rw [(N.seeded_iff_closure hm).mp hs]
    exact Set.mem_univ _
  exact h _ (fun j hj => hi j hj) (N.ae_closed_support hn hp)

/-- Version for the regular slices obtained from the concave logarithm test.
It suffices that an initially present species cannot vanish on an entire slice. -/
theorem seeded_ae_positive_of_dichotomy {m : S → ℝ} (hm : ∀ i, 0 ≤ m i) (hs : N.Seeded m)
    (hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i)
    (hd : ∀ i, (∀ᵐ x ∂μ, u x i = 0) ∨ (∀ᵐ x ∂μ, 0 < u x i))
    (hp : ∀ᵐ x ∂μ, ∀ i, u x i = 0 → N.production (u x) i = 0)
    (hi : ∀ i, 0 < m i → ¬ ∀ᵐ x ∂μ, u x i = 0) :
    ∀ᵐ x ∂μ, ∀ i, 0 < u x i :=
  N.seeded_ae_positive hm hs hn hp (fun i h => (hd i).resolve_left (hi i h))

end SpatialRDAttractor.Network

