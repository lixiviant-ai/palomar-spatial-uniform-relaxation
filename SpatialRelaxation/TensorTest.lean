module

public import SpatialRelaxation.TensorSolve
public import SpatialRelaxation.EulerOrder

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Test the implicit tensor step with arbitrary Sobolev representatives
of the value and its spatial derivatives. -/
theorem TensorStep.test {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {τ : ℝ}
    {A : (Fin n → ℝ) → S → Fin n → Fin n → ℝ} {b : (Fin n → ℝ) → Fin n → ℝ}
    {i : S} {f : DomainL2 U} {u : neumannForm U} (e : TensorStep τ A b i f u)
    {v : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) v p) :
    (∫ x, formInclusion U u x * v x ∂domainMeasure U) +
    τ * ((∑ k, ∑ l, ∫ x, A x i k l * u.val.snd l x * p x k ∂domainMeasure U) -
      ∑ k, ∫ x, b x k * formInclusion U u x * p x k ∂domainMeasure U) =
    ∫ x, f x * v x ∂domainMeasure U := by
  obtain ⟨w,hw,hp⟩ := h.exists_form
  have g (z : DomainL2 U) : inner ℝ z (formInclusion U w) =
      ∫ x, z x * v x ∂domainMeasure U := by
    rw [domainL2_inner]
    exact integral_congr_ae ((ae_eq_refl _).mul hw)
  have d : tensorPair A b i u w =
      (∑ k, ∑ l, ∫ x, A x i k l * u.val.snd l x * p x k ∂domainMeasure U) -
      ∑ k, ∫ x, b x k * formInclusion U u x * p x k ∂domainMeasure U := by
    unfold tensorPair
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
    · exact integral_congr_ae ((ae_eq_refl (fun x => A x i k l * u.val.snd l x)).mul (hp k))
    · exact integral_congr_ae ((ae_eq_refl (fun x => b x k * formInclusion U u x)).mul (hp k))
  simpa only [g,d] using e w

end SpatialRDAttractor.Entry
