module

public import SpatialRelaxation.EulerResolve
public import SpatialRelaxation.EulerClip

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {a : ℝ} {f : DomainL2 U} {u : neumannForm U}

theorem EulerStep.test (e : EulerStep a f u)
    {v : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) v p) :
    (∫ x, formInclusion U u x * v x ∂domainMeasure U) +
    a*(∫ x, ∑ k, u.val.snd k x * p x k ∂domainMeasure U) =
    ∫ x, f x * v x ∂domainMeasure U := by
  obtain ⟨w,hw,hp⟩ := h.exists_form
  have g (z : DomainL2 U) : inner ℝ z (formInclusion U w) =
      ∫ x, z x * v x ∂domainMeasure U := by
    rw [domainL2_inner]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
  have d : (∫ x, ∑ k, u.val.snd k x * w.val.snd k x ∂domainMeasure U) =
      ∫ x, ∑ k, u.val.snd k x * p x k ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hp] with x hx
    simp only [hx]
  have r := e w
  rw [g,g,d] at r
  exact r

theorem EulerStep.nonneg (e : EulerStep a f u) (ap : 0 ≤ a)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hf : ∀ᵐ x ∂domainMeasure U, 0 ≤ f x) :
    ∀ᵐ x ∂domainMeasure U, 0 ≤ formInclusion U u x := by
  let z := fun x => min (formInclusion U u x) 0
  have clip := euler_clip op bd ne (form_gradient u)
  have b : (∫ x, (z x)^2 ∂domainMeasure U) ≤ 0 := by
    have h := e.test clip
    have eq (x) : (z x)^2 = formInclusion U u x * z x := by
      unfold z
      rcases le_total (formInclusion U u x) 0 with l|l
      · rw [min_eq_left l,sq]
      · rw [min_eq_right l]; ring
    simp_rw [eq]
    refine le_trans (le_add_of_nonneg_right ?_) (h.trans_le ?_)
    · apply mul_nonneg ap
      apply integral_nonneg
      intro x
      apply Finset.sum_nonneg
      intro i _
      split
      · exact mul_self_nonneg _
      · rw [mul_zero]
    · apply integral_nonpos_of_ae
      filter_upwards [hf] with x hx
      exact mul_nonpos_of_nonneg_of_nonpos hx (min_le_right _ _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => sq_nonneg (z x)) clip.1.integrable_sq).mp
    (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hz] with x hx
  exact (sq_eq_zero_iff.mp hx).ge.trans (min_le_left _ _)

theorem EulerStep.upper (e : EulerStep a f u) (ap : 0 ≤ a)
    [IsProbabilityMeasure (domainMeasure U)] {K : ℝ}
    (hf : ∀ᵐ x ∂domainMeasure U, f x ≤ K) :
    ∀ᵐ x ∂domainMeasure U, formInclusion U u x ≤ K := by
  let z := fun x => max (formInclusion U u x-K) 0
  have clip := (form_gradient u).trunc K
  have b : (∫ x, (z x)^2 ∂domainMeasure U) ≤ 0 := by
    have h := e.test clip
    have im : Integrable (fun x => (formInclusion U u x)*z x) (domainMeasure U) :=
      (Lp.memLp _).integrable_mul clip.1
    have ir : Integrable (fun x => f x*z x) (domainMeasure U) :=
      (Lp.memLp _).integrable_mul clip.1
    have c : (∫ x, (z x)^2 ∂domainMeasure U) ≤
        ∫ x, (formInclusion U u x)*z x - f x*z x ∂domainMeasure U := by
      refine integral_mono_ae clip.1.integrable_sq (im.sub ir) ?_
      filter_upwards [hf] with x hx
      change z x ^ 2 ≤ formInclusion U u x*z x - f x*z x
      rw [← sub_mul,sq]
      unfold z
      rcases le_total (formInclusion U u x) K with l|l
      · rw [max_eq_right (sub_nonpos.mpr l),mul_zero,mul_zero]
      · rw [max_eq_left (sub_nonneg.mpr l)]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left hx _) (sub_nonneg.mpr l)
    rw [integral_sub im ir] at c
    refine c.trans (sub_nonpos.mpr ((le_add_of_nonneg_right ?_).trans_eq h))
    apply mul_nonneg ap
    apply integral_nonneg
    intro x
    apply Finset.sum_nonneg
    intro i _
    split
    · exact mul_self_nonneg _
    · rw [mul_zero]
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => sq_nonneg (z x)) clip.1.integrable_sq).mp
    (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hz] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (sq_eq_zero_iff.mp hx).le)

end SpatialRDAttractor.Entry
