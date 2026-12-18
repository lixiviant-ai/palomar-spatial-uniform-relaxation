module

public import SpatialRelaxation.EulerResolve

@[expose] public section
open MeasureTheory Set InnerProductSpace
open scoped InnerProduct
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem tensor_variational {τ lo : ℝ} (tp : 0 < τ) (lp : 0 < lo)
    (B : (neumannForm U) →L[ℝ] (neumannForm U) →L[ℝ] ℝ)
    (lower : ∀ v : neumannForm U,
      lo * (∫ x, ∑ k, (v.val.snd k x)^2 ∂domainMeasure U) ≤ B v v)
    (f : DomainL2 U) :
    ∃ u : neumannForm U, ∀ v : neumannForm U,
      inner ℝ (formInclusion U u) (formInclusion U v) + τ * B u v =
        inner ℝ f (formInclusion U v) := by
  have mk {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (J : V →L[ℝ] H) (g : H) :
      ∃ (A : V →L[ℝ] V →L[ℝ] ℝ) (F : V →L[ℝ] ℝ),
        (∀ u v, A u v = inner ℝ (J u) (J v)) ∧
        ∀ v, F v = inner ℝ g (J v) := by
    refine ⟨(toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap.comp ((J†).comp J),
      (toDual ℝ H g).comp J,?_,fun v => rfl⟩
    intro u v
    exact J.adjoint_inner_left v (J u)
  let J := formInclusion U
  obtain ⟨A,F,af,ff⟩ := mk (V := ↥(neumannForm U)) (H := DomainL2 U) J f
  have co (v : neumannForm U) : min 1 (τ*lo)*‖v‖^2 ≤ (A + τ • B) v v := by
    change _ ≤ A v v + τ * B v v
    rw [af,real_inner_self_eq_norm_sq,form_norm_sq,mul_add]
    have pos : 0 ≤ ∫ x, ∑ k, (v.val.snd k x)^2 ∂domainMeasure U :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)) ?_
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) pos).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lower v) tp.le
  obtain ⟨u,hu⟩ := euler_coercive (A + τ • B) F (lt_min one_pos (mul_pos tp lp)) co
  refine ⟨u,fun v => ?_⟩
  rw [← af]
  exact (hu v).trans (ff v)

end SpatialRDAttractor.Entry
