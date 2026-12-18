module

public import SpatialRelaxation.TensorUniform

@[expose] public section

namespace SpatialRDAttractor.Entry

/-- A downward-closed condition valid at some positive scale for each
corner holds at one positive scale simultaneously for all corners. -/
theorem corner_radius {S : Type*} [Fintype S] (l h : ℝ) (P : (S → ℝ) → ℝ → Prop)
    (pos : ∀ d : S → ℝ, (∀ i, d i = l ∨ d i = h) → ∃ r > (0:ℝ), P d r)
    (down : ∀ d r s, 0 < s → s ≤ r → P d r → P d s) :
    ∃ r > (0:ℝ), ∀ d : S → ℝ, (∀ i, d i = l ∨ d i = h) → P d r := by
  classical
  let corner (m : S → Bool) := fun i => if m i then l else h
  have valid (m : S → Bool) (i : S) : corner m i = l ∨ corner m i = h := by
    unfold corner
    split <;> simp
  choose r rp ok using fun m => pos (corner m) (valid m)
  obtain ⟨m,_,least⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨r m,rp m,?_⟩
  intro d hd
  let a : S → Bool := fun i => decide (d i = l)
  have eq : d = corner a := by
    funext i
    simp only [corner,a,decide_eq_true_eq]
    split
    · assumption
    · exact (hd i).resolve_left (by assumption)
  rw [eq]
  exact down _ _ _ (rp m) (least a (Finset.mem_univ _)) (ok a)

end SpatialRDAttractor.Entry
