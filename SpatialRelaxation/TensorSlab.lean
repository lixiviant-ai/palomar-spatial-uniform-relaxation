module

public import SpatialRelaxation.TensorSolve

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {lo hi M τ : ℝ}

/-- Spatial coefficients on one implicit time interval. The last two identities
express zero normal flux and incompressibility on linear and quadratic tests. -/
structure TensorSlab (U : Set (Fin n → ℝ)) (S : Type*) (lo hi M : ℝ) where
  A : (Fin n → ℝ) → S → Fin n → Fin n → ℝ
  b : (Fin n → ℝ) → Fin n → ℝ
  ma : Measurable A
  ha : ∀ᵐ x ∂domainMeasure U, Elliptic lo hi (A x)
  mb : Measurable b
  hb : ∀ᵐ x ∂domainMeasure U, ∀ k, |b x k| ≤ M
  cancel : ∀ v : neumannForm U,
    (∑ k, ∫ x, b x k * formInclusion U v x * v.val.snd k x ∂domainMeasure U) = 0
  div : ∀ v : neumannForm U, (∑ k, ∫ x, b x k * v.val.snd k x ∂domainMeasure U) = 0

theorem TensorSlab.solve (C : TensorSlab U S lo hi M) (tp : 0 < τ) (lp : 0 < lo)
    (i : S) (f : DomainL2 U) : ∃ u : neumannForm U, TensorStep τ C.A C.b i f u :=
  tensor_solve tp lp C.ma C.ha C.mb C.hb C.cancel i f

end SpatialRDAttractor.Entry
