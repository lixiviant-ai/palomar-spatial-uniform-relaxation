module

public import SpatialRelaxation.EulerScalarAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]

/-- Classical concentrations with continuous ambient extensions of the value,
time derivative and spatial differential. The scalar Green identity is the
linear Neumann formulation at each time, with no nonlinear test assumption. -/
structure ClassicalGreen (U : Set (Fin n → ℝ)) (N : Network S E) (d : S → ℝ)
    (u V : ℝ → (Fin n → ℝ) → S → ℝ) : Prop where
  cu : Continuous (Function.uncurry u)
  cv : Continuous (Function.uncurry V)
  cx : ∀ t : ℝ, ContDiff ℝ 1 (u t)
  cg : Continuous (fun z : ℝ × (Fin n → ℝ) => fderiv ℝ (u z.1) z.2)
  dt : ∀ t ≥ (0:ℝ), ∀ x ∈ U, HasDerivAt (fun r => u r x) (V t x) t
  nn : ∀ t ≥ (0:ℝ), ∀ x ∈ U, ∀ i, 0 ≤ u t x i
  green : ∀ t ≥ (0:ℝ), ∀ i, ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 ψ →
    (∫ x, ψ x * (V t x i - N.field (u t x) i) ∂domainMeasure U) =
      -(∫ x, ∑ k, coordGradient ψ x k * (d i * fderiv ℝ (u t) x (Pi.single k 1) i)
        ∂domainMeasure U)

end SpatialRDAttractor.Entry
