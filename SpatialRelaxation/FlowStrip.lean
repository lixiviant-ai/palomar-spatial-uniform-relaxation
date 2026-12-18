module

public import SpatialRelaxation.FlowFace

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


/-- Transfer a strict inequality at constant limits to one common gap
on all late visits. The observable may depend on the full spatial profile,
and convergence is needed only along regular slices in the strip. -/
theorem strip_gap (Z : Finset S) (l r : ℝ) (G : ℕ → ℝ → ℝ)
    (pos : ∀ z ∈ h.limits, BoundaryState N q B h.ε z →
      (∑ i ∈ Z, z i) ∈ Icc l r →
      ∀ (s : ℕ → ℕ) (a : ℕ → ℝ), (∀ j, h.valid (s j) (a j)) →
      (∀ i, Tendsto (fun j => ∫ x, |(h.g (s j)).u (a j) x i - z i| ∂domainMeasure U)
        atTop (𝓝 0)) →
      ∃ g : ℝ, 0 < g ∧ Tendsto (fun j => G (s j) (a j)) atTop (𝓝 g)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ j ≥ M, ∀ t, h.valid j t → (M:ℝ) ≤ t →
      (∑ i ∈ Z, h.mean j t i) ∈ Icc l r → δ ≤ G j t := by
  by_contra! bad
  let d (m : ℕ) := 1 / ((m:ℝ)+1)
  have dp (m) : 0 < d m := by unfold d; positivity
  choose s hs a va ha strip tiny using fun m => bad (d m) (dp m) m
  have ts : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  have ta : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_natCast_atTop_atTop
  obtain ⟨σ,z,mono,mem,state,lim⟩ := h.extract op bd conn lip hq hl ts ta va
  have valid' : ∀ j, h.valid ((s ∘ σ) j) ((a ∘ σ) j) := fun j => va (σ j)
  have ml := h.mean_limit op bd conn hq valid' lim
  have sum : Continuous (fun y : S → ℝ => ∑ i ∈ Z, y i) := by fun_prop
  have zm : (∑ i ∈ Z, z i) ∈ Icc l r :=
    isClosed_Icc.mem_of_tendsto ((sum.tendsto z).comp ml)
      (Eventually.of_forall fun j => strip (σ j))
  obtain ⟨g,gp,gl⟩ := pos z mem state zm _ _ valid' lim
  have zero : Tendsto (d ∘ σ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  exact gp.not_ge (le_of_tendsto_of_tendsto' gl zero fun j => (tiny (σ j)).le)

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
