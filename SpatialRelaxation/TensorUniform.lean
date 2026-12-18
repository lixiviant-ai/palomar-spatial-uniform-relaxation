module

public import SpatialRelaxation.TensorLift

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S]

/-- A common loss constant can be taken before the tensor and the
evaluation point, even when the scalar bound was chosen per corner. -/
theorem common_corner_bound (l r : ℝ) (P : (S → ℝ) → ℝ → Prop)
    (bound : ∀ d, ∃ C : ℝ, 0 ≤ C ∧ P d C)
    (up : ∀ d a b, a ≤ b → P d a → P d b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : S → ℝ, (∀ i, d i = l ∨ d i = r) → P d C := by
  classical
  let corner (m : S → Bool) := fun i => if m i then l else r
  choose c cp b using fun m => bound (corner m)
  obtain ⟨m,_,maximal⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  refine ⟨c m,cp m,?_⟩
  intro d hd
  let a : S → Bool := fun i => decide (d i = l)
  have eq : d = corner a := by
    funext i
    simp only [corner,a,decide_eq_true_eq]
    split
    · assumption
    · exact (hd i).resolve_left (by assumption)
  rw [eq]
  exact up _ _ _ (maximal a (Finset.mem_univ _)) (b a)

end SpatialRDAttractor.Entry
