module

public import SpatialRelaxation.EulerPair

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ}

/-- Exact reactions followed by specieswise implicit Neumann diffusion.
One flow works for every mesh and all bounded initial profiles. -/
theorem euler_scheme (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hd : ∀ i, 0 < d i) :
    ∃ Φ : (S → ℝ) → ℝ → S → ℝ,
      (∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)) ∧
      (∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
        (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
        (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
        ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m) ∧
      ∀ τ : ℝ, 0 < τ → ∀ v : EulerProfile U S,
        ∃ (w : ℕ → EulerProfile U S) (g : ℕ → S → neumannForm U),
          w 0 = v ∧ ∀ j : ℕ, EulerPair U d τ Φ (w j) (w (j+1)) (g j) := by
  obtain ⟨Φ,ct,flow⟩ := euler_reaction hq
  refine ⟨Φ,ct,flow,?_⟩
  intro τ tp v
  choose T G law using euler_pair op bd ne tp hd (ct τ tp.le)
    (fun m hm => (flow m hm).2.2.1 τ tp.le)
  let w : ℕ → EulerProfile U S := Nat.rec v (fun _ a => T a)
  exact ⟨w,fun j => G (w j),rfl,fun j => law (w j)⟩

end SpatialRDAttractor.Entry
