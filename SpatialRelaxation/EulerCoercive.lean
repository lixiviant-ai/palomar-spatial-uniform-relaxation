module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section
open InnerProductSpace
namespace SpatialRDAttractor.Entry

/-- The implicit variational step accepts nonsymmetric coercive forms. -/
theorem euler_coercive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V →L[ℝ] ℝ) (F : V →L[ℝ] ℝ) {c : ℝ}
    (cp : 0 < c) (co : ∀ v, c*‖v‖^2 ≤ A v v) :
    ∃ u, ∀ v, A u v = F v := by
  have h : IsCoercive A := ⟨c,cp,fun v => by rw [mul_assoc,← sq]; exact co v⟩
  obtain ⟨u,hu⟩ := h.continuousLinearEquivOfBilin.surjective ((toDual ℝ V).symm F)
  refine ⟨u,fun v => ?_⟩
  rw [← h.continuousLinearEquivOfBilin_apply,hu,toDual_symm_apply]

end SpatialRDAttractor.Entry

