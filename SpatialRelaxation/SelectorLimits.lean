module

public import SpatialRelaxation.SelectorDirection

@[expose] public section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network

namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (D : Selection N A F e ι) {M : S → ℝ} {κ : ℝ}
    {G : (Fin n → ℝ) → ℝ} {L R H Z : ℝ}

/-- One physical size works for every label, cap, and positive sample.
Only the raw profile on the support of the product cutoff needs regularity. -/
theorem selectorLimits (kp : 0 < κ)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k))
    (reg : D.Regular (residentBox A M κ))
    (price : ValidPrice G L R H Z) (gz : G 0 = 0) (I : Finset (Fin n))
    (base : Fin n) (hn : 0 ≤ H) (pos : ∀ i j, 0 < (D.T i).K j) :
    ∃ τ > (0:ℝ), ∀ s χ, s ≤ τ → PhysicalCut A M κ s χ →
      let P : Selection N A F e ι := { D with cut := χ }
      ∀ l, ∀ δ > (0:ℝ), ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) →
      ∀ v : Fin n → S → ℝ, (∀ j i, 0 < v j i) →
      Tendsto (fun m => (translate (t m) 1 (P.raw l v)).kernel D.T G I δ)
        atTop (𝓝 ((P.raw l v).kernel D.T G I δ)) ∧
      Tendsto (fun m => fderiv ℝ (fun y => (translate (t m) 1 (P.raw l y)).kernel D.T G I δ)
        v (N.field ∘ v)) atTop (𝓝 (fderiv ℝ (fun y => (P.raw l y).kernel D.T G I δ)
          v (N.field ∘ v))) := by
  obtain ⟨η,ep,lim⟩ := rawDirection D price gz I base hn pos
  obtain ⟨τ,tp,size⟩ := D.supportSize fam pk M kp ep
  refine ⟨τ,tp,?_⟩
  intro s χ st cut P l δ pd t t0 v pv
  have pr : P.Regular (residentBox A M κ) :=
    ⟨reg.share,reg.stationary,reg.speed,reg.yield,reg.motion,reg.patch,
      fun y _ => ⟨(cut.bound y).1,(cut.bound y).2,(cut.smooth y).self_of_nhds⟩⟩
  have ready (h : v ∈ tsupport (fun y => (P.raw l y).χ)) :
      SmoothFields (P.raw l) v ∧ (P.raw l v).Positive ∧ ClosedInputs D.T (P.raw l v) ∧
      (P.raw l v).total < η := by
    have nn : 0 ≤ v := fun j i => (pv j i).le
    have supp : ∀ j, v j ∈ tsupport χ := P.rawSupport l h
    have box (j) := (cut.cover _ (supp j) (nn j)).1
    exact ⟨pr.smooth l box,pr.positive l box pv,pr.closed l box nn,size s χ st cut l v nn supp⟩
  simpa only [one_mul,one_smul] using
    lim χ l v pv ready (α := 1) zero_lt_one pd t0 (N.field ∘ v)

end SpatialBarrier.Entry
