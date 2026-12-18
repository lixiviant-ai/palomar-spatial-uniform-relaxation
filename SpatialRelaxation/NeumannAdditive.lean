module

public import SpatialRelaxation.NeumannResolvent
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section
open Set Filter
open scoped InnerProduct
namespace SpatialRDAttractor.Entry

theorem neumann_resolve_function {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]
    (j : V → H) (add : ∀ x y, j (x+y) = j x + j y)
    (zero : j 0 = 0)
    (cont : Continuous j) (hc : IsCompactOperator j) (dense : DenseRange j)
    (contract : ∀ v, ‖j v‖ ≤ ‖v‖) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) (w : ι → V),
      (∀ i, 0 ≤ μ i) ∧ (∀ i, j (w i) = e i) ∧
      (∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (j v)) ∧
      (∀ M : ℝ, {i | μ i ≤ M}.Finite) := by
  let A : V →+ H := { toFun := j, map_add' := add, map_zero' := zero }
  let J : V →L[ℝ] H := A.toRealLinearMap cont
  exact neumann_resolvent (J := J) hc dense contract

theorem neumann_high_function {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (j : V → H) (add : ∀ x y, j (x+y) = j x + j y)
    (zero : j 0 = 0)
    (cont : Continuous j) {ι : Type} (e : HilbertBasis ι ℝ H)
    (μ : ι → ℝ) (w : ι → V) (jw : ∀ i, j (w i) = e i)
    (weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (j v))
    (M : ℝ) (s : Finset ι) (high : ∀ i ∉ s, M ≤ μ i) (v : V) :
    (∑ i ∈ s, μ i * inner ℝ (e i) (j v)^2) +
      M*(‖j v‖^2 - ∑ i ∈ s, inner ℝ (e i) (j v)^2) ≤ ‖v‖^2 - ‖j v‖^2 := by
  let A : V →+ H := { toFun := j, map_add' := add, map_zero' := zero }
  let J : V →L[ℝ] H := A.toRealLinearMap cont
  exact neumann_high_modes J e μ w jw weak M s high v

end SpatialRDAttractor.Entry

