module

public import SpatialRelaxation.Equilibrium
public import SpatialRelaxation.Seed

/-! Equilibrium selection even when the initial mean has zero components. -/

@[expose] public section

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

omit [Fintype I] in
theorem classChain {u v m : S → ℝ} (hu : N.SameClass u v) (hv : N.SameClass v m) :
    N.SameClass u m := by
  intro w hw
  have h := congrArg₂ (fun a b : ℝ => a+b) (hu w hw) (hv w hw)
  simp only [← Finset.sum_add_distrib, ← mul_add, sub_add_sub_cancel, add_zero] at h
  exact h

/-- The equilibrium assertion of Theorem 1.1. The witness of balance can lie in
a different compatibility class. Uniqueness ranges over all positive field zeros. -/
theorem seededEquilibrium {r m : S → ℝ} (hr : N.Balanced r)
    (hm : ∀ i, 0 ≤ m i) (hs : N.Seeded m) :
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      ∀ u, (∀ i, 0 < u i) → N.SameClass u m → N.field u = 0 → u = q := by
  obtain ⟨v, hv, cv⟩ := N.seeded_positive_compatible hm hs
  obtain ⟨q, hq, cq⟩ := N.existsBalanced hr v hv
  have c := N.classChain cq cv
  exact ⟨q, hq, c, N.balancedZero hq, fun _ => N.uniqueEquilibrium hq c⟩

end SpatialRDAttractor.Network
