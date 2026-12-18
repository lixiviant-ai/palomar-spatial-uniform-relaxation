module

public import SpatialRelaxation.NeumannEdge
public import SpatialRelaxation.NeumannRemainder
public import SpatialRelaxation.NeumannSplit

@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ}

/-- The reaction term is extended valued. The lower bound includes
zero concentrations and applies even if the edge entropy is infinite. -/
theorem production_gain (n : ℕ) (hq : N.Balanced q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u z : S → ℝ), (∀ i, 0 ≤ u i) →
      (∀ i, z i = √(u i) - √(q i)) →
      ENNReal.ofReal (2*(∑ i, z i * N.gramOp q z i) - C*(∑ i, |z i|^gainPower n)) ≤
        N.extendedDissipation q u := by
  obtain ⟨A,ap,b⟩ := gram_bound hq
  obtain ⟨M,mp,h⟩ := dissipation_cubic hq
  obtain ⟨C,cp,g⟩ := neumann_remainder n (fun x => 2*(∑ i, x i*N.gramOp q x i))
    (fun x => N.extendedDissipation q (fun i => (√(q i)+x i)^2)) ap mp b h
  refine ⟨C,cp,?_⟩
  intro u z nn root
  have eq : (fun i => (√(q i)+z i)^2) = u := by
    funext i
    rw [root,add_sub_cancel,sq_sqrt (nn i)]
  have a := g z
  rwa [eq] at a

end SpatialRDAttractor.Entry

