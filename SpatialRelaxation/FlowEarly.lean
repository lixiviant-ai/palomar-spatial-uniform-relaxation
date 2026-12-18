module

public import SpatialRelaxation.FlowPlateau
public import SpatialRelaxation.FlowPositive
public import SpatialRelaxation.ProductPlateau

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

variable {γ : ℝ}
namespace Failure
variable (h : Failure U N q lo hi B γ)
variable (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo)

include op bd conn lip hq hl


/-- Choose the positive compact region after fixing the early window.
Its exceptional mass can be prescribed before that choice. -/
theorem early_region (Z : Finset S) (r : ℝ) (P : Set (S → ℝ)) {η : ℝ} (he : 0 < η)
    (near : ∀ z ∈ h.limits, BoundaryState N q B h.ε z →
      (∑ i ∈ Z, z i) ≤ r → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∑ i, |v i - z i|) < ρ → v ∈ P) :
    ∀ᶠ A : ℕ in atTop, ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, ∀ t, h.valid j t →
      t ∈ Icc (A:ℝ) (A+1) → (∑ i ∈ Z, h.mean j t i) ≤ r →
      (domainMeasure U).real {x | (h.g j).u t x ∈ P ∧ ∀ i, d < (h.g j).u t x i}ᶜ < η := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨M,late⟩ := h.plateau op bd conn lip hq hl Z r P (half_pos he) near
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (Fintype.card S+1)] with A ma ca
  obtain ⟨d,dp,all⟩ := h.windowAll ((A:ℝ)+1) (half_pos he)
  refine ⟨d,dp,?_⟩
  filter_upwards [eventually_ge_atTop M] with j mj
  intro t vt it small
  have tp : (Fintype.card S:ℝ)+1 ≤ t :=
    le_trans (by exact_mod_cast ca : (Fintype.card S:ℝ)+1 ≤ (A:ℝ)) it.1
  have first := late j mj t vt ((Nat.cast_le.mpr ma).trans it.1) small
  have second := all j t vt.1 tp it.2
  refine lt_of_le_of_lt ?_ ((add_lt_add first second).trans_eq (add_halves η))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro x hx
  by_cases xp : (h.g j).u t x ∈ P
  · right
    by_contra bad
    exact hx ⟨xp,fun i => lt_of_not_ge fun hi => bad ⟨i,hi⟩⟩
  · exact Or.inl xp

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
