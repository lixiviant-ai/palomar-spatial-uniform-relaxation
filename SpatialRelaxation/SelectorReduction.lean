module

public import SpatialRelaxation.FlowBarrier
public import SpatialRelaxation.SelectorScreen

@[expose] public section

open MeasureTheory Set Filter
open SpatialBarrier.Network (touches zeroActivity)

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

/-- Raising the resident floor only restricts the endpoint and budget hypotheses. -/
theorem LocalCaps.raise_floor {A : Finset S} {d δ : ℝ}
    (p : LocalCaps U N q lo hi B A d) (hd : d ≤ δ) :
    Nonempty (LocalCaps U N q lo hi B A δ) := by
  have sub (z) (hz : Box q B A δ p.s z) : Box q B A d p.s z :=
    ⟨hz.1,fun i hi => hd.trans (hz.2.1 i hi),hz.2.2⟩
  refine ⟨⟨p.s,p.sp,p.C,p.cp,p.P,p.mp,fun z hz => p.near z (sub z hz),
    p.G,p.k,p.main,p.plateau,fun e z hz => p.endpoint e z (sub z hz),?_⟩⟩
  intro f D hf r
  obtain ⟨Q,full,budget⟩ := p.budget f D hf r
  refine ⟨Q,full,?_⟩
  intro e c b hc hb cd bd le pos box
  exact budget e c b hc hb cd bd le pos (box.mono fun _ ht mem => sub _ (ht mem))

/-- Vanishing monomials identify the faces to which the selector applies.
The upper bound on the means determines how far to lower the resident floor. -/
theorem barrier_of_small (hq : N.Balanced q)
    (h : ∀ A : Finset S, A.Nonempty →
      (∀ e, touches A (N.src e) ↔ touches A (N.dst e)) →
      ∀ κ : ℝ, 0 < κ → meanCeiling q B ≤ 1/(2*κ) →
      Nonempty (LocalCaps U N q lo hi B A (2*κ))) : Barrier U N q lo hi B := by
  intro A ne z zero pos _ eq δ dp
  have iffzero (i) : i ∈ A ↔ z i = 0 :=
    ⟨zero i,fun hi => Classical.byContradiction fun no => (pos i no).ne' hi⟩
  have cut (e) : touches A (N.src e) ↔ touches A (N.dst e) := by
    rw [← zeroActivity q z hq.1 A iffzero,← zeroActivity q z hq.1 A iffzero]
    exact ⟨fun he => (eq e).symm.trans he,fun he => (eq e).trans he⟩
  let d := min δ (1/(meanCeiling q B + 1))
  have mp := meanCeiling_nonneg q B
  have hp : 0 < d := lt_min dp (by positivity)
  have bound : meanCeiling q B ≤ 1 / (2 * (d/2)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have l := (le_div_iff₀ (by positivity : 0 < meanCeiling q B + 1)).mp
      (show d ≤ 1/(meanCeiling q B + 1) from min_le_right _ _)
    rw [le_div_iff₀ hp]
    linarith only [l,hp]
  obtain ⟨p⟩ := h A ne cut (d/2) (half_pos hp) bound
  exact p.raise_floor (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact min_le_left _ _)

end SpatialRDAttractor.Entry.SpatialFlow
