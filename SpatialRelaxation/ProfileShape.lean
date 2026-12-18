module

public import SpatialRelaxation.NeumannOrient

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry.NeumannBasis
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} (b : NeumannBasis U)

noncomputable def shapeSign (j : b.ι) : ℝ := by
  classical
  exact if j = b.zero then b.orientation else 1

theorem shapeSign_sq (j : b.ι) : b.shapeSign j ^ 2 = 1 := by
  classical
  by_cases h : j = b.zero <;> simp [shapeSign,h,b.orientation_sq]

noncomputable def synthesis (s : Finset b.ι) (Y : b.ι → S → ℝ)
    (x : Fin n → ℝ) (i : S) : ℝ :=
  ∑ j ∈ s, b.e j x * (b.shapeSign j * Y j i)

end SpatialRDAttractor.Entry.NeumannBasis

