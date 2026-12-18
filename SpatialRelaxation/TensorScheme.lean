module

public import SpatialRelaxation.TensorPair

@[expose] public section
open Set
namespace SpatialRDAttractor.Entry

/-- A common reaction flow works on every positive mesh. The following
implicit solve uses the coefficients of the current time slab. -/
theorem tensor_scheme {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi M : ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (lp : 0 < lo) :
    ∃ Φ : (S → ℝ) → ℝ → S → ℝ,
      (∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)) ∧
      (∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
        (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
        (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
        ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m) ∧
      ∀ τ : ℝ, 0 < τ → ∀ (C : ℕ → TensorSlab U S lo hi M) (v : EulerProfile U S),
        ∃ (w : ℕ → EulerProfile U S) (g : ℕ → S → neumannForm U),
          w 0 = v ∧ ∀ j : ℕ, TensorPair (C j) τ Φ (w j) (w (j+1)) (g j) := by
  obtain ⟨Φ,ct,flow⟩ := euler_reaction hq
  refine ⟨Φ,ct,flow,?_⟩
  intro τ tp C v
  choose T G law using fun j => (C j).pair op bd ne tp lp (ct τ tp.le)
    (fun m hm => (flow m hm).2.2.1 τ tp.le)
  let w : ℕ → EulerProfile U S := Nat.rec v (fun j a => T j a)
  exact ⟨w,fun j => G j (w j),rfl,fun j => law j (w j)⟩

end SpatialRDAttractor.Entry
