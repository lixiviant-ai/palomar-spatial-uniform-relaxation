module

public import SpatialRelaxation.LocalCaps

@[expose] public section

namespace SpatialRDAttractor.Entry.SpatialFlow

/-- A tube of mean profiles with a specified finite coordinate ceiling. -/
def MeanTube {S : Type*} (B : ℝ) (Z : Finset S) (δ s : ℝ) (y : S → ℝ) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ B) ∧
  (∀ i ∉ Z, δ ≤ y i) ∧ (∑ i ∈ Z, y i) < s

end SpatialRDAttractor.Entry.SpatialFlow
