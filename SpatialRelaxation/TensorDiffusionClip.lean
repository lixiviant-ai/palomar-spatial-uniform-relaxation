module

public import SpatialRelaxation.EulerOrder
public import SpatialRelaxation.TensorSolve

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Both gradient factors can be clipped on the same set since outside
it the test gradient already vanishes. Ellipticity then applies to the
full quadratic form, including its off-diagonal terms. -/
theorem tensor_diffusion_clip {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {lo hi : ℝ}
    {A : (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {u : neumannForm U} {P : (Fin n → ℝ) → Prop} [DecidablePred P]
    {z : (Fin n → ℝ) → ℝ}
    (hg : SobolevGradient (domainMeasure U) z (fun x k => if P x then u.val.snd k x else 0))
    (ma : Measurable A) (ha : ∀ᵐ x ∂domainMeasure U, Elliptic lo hi (A x))
    (lp : 0 < lo) (i : S) :
    0 ≤ ∑ k, ∑ l, ∫ x, A x i k l * u.val.snd l x *
      (if P x then u.val.snd k x else 0) ∂domainMeasure U := by
  obtain ⟨v,_,hv⟩ := hg.exists_form
  have low : 0 ≤ lo * (∫ x, ∑ k, (v.val.snd k x)^2 ∂domainMeasure U) :=
    mul_nonneg lp.le (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (low.trans (tensor_form_lower ma ha i v)).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  apply integral_congr_ae
  filter_upwards [hv l,hv k] with x hl hk
  rw [hl,hk]
  by_cases h : P x <;> simp [h]

end SpatialRDAttractor.Entry
