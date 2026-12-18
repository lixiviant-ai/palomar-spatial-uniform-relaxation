module

public import SpatialRelaxation.EulerCoercive
public import SpatialRelaxation.NeumannFormInner
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
open MeasureTheory Set InnerProductSpace
open scoped InnerProduct
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- Backward Euler equation with the Neumann condition in form sense.
The coefficient is diffusivity times the step length. -/
def EulerStep (a : ℝ) (f : DomainL2 U) (u : neumannForm U) : Prop :=
  ∀ v : neumannForm U, inner ℝ (formInclusion U u) (formInclusion U v) +
    a*(∫ x, ∑ k, u.val.snd k x * v.val.snd k x ∂domainMeasure U) =
    inner ℝ f (formInclusion U v)

theorem euler_solve {a : ℝ} (ap : 0 < a) (f : DomainL2 U) :
    ∃ u : neumannForm U, EulerStep a f u := by
  have mk {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (J : V →L[ℝ] H) (g : H) :
      ∃ (A : V →L[ℝ] V →L[ℝ] ℝ) (F : V →L[ℝ] ℝ),
        (∀ u v, A u v = a*inner ℝ u v + (1-a)*inner ℝ (J u) (J v)) ∧
        ∀ v, F v = inner ℝ g (J v) := by
    let T : V →L[ℝ] V :=
      a • ContinuousLinearMap.id ℝ _ + (1-a) • (J†).comp J
    refine ⟨(toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap.comp T,
      (toDual ℝ H g).comp J,?_,fun v => rfl⟩
    intro u v
    change inner ℝ (a • u + (1-a) • ((J†) (J u))) v = _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,J.adjoint_inner_left]
  let J := formInclusion U
  obtain ⟨A,F,af,ff⟩ := mk (V := ↥(neumannForm U)) (H := DomainL2 U) J f
  have ident (u v : neumannForm U) : A u v =
      inner ℝ (J u) (J v) +
        a*(∫ x, ∑ k, u.val.snd k x * v.val.snd k x ∂domainMeasure U) := by
    rw [af,form_inner]
    unfold J
    ring
  have co (v : neumannForm U) : min 1 a*‖v‖^2 ≤ A v v := by
    rw [ident,real_inner_self_eq_norm_sq,form_norm_sq,mul_add]
    simp only [← sq]
    have pos : 0 ≤ ∫ x, ∑ k, (v.val.snd k x)^2 ∂domainMeasure U :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) pos)
  obtain ⟨u,hu⟩ := euler_coercive A F
    (lt_min one_pos ap) co
  refine ⟨u,fun v => ?_⟩
  exact (ident u v).symm.trans ((hu v).trans (ff v))

end SpatialRDAttractor.Entry
