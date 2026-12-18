module

public import SpatialRelaxation.TensorSlab
public import SpatialRelaxation.TensorTest
public import SpatialRelaxation.TensorDiffusionClip
public import SpatialRelaxation.TensorTransportClip

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} {lo hi M τ : ℝ} {f : DomainL2 U} {u : neumannForm U} {i : S}

theorem TensorSlab.clip (C : TensorSlab U S lo hi M) (e : TensorStep τ C.A C.b i f u)
    (tp : 0 ≤ τ) (lp : 0 < lo) {P : (Fin n → ℝ) → Prop} [DecidablePred P]
    {c : ℝ} {z : (Fin n → ℝ) → ℝ}
    (hg : SobolevGradient (domainMeasure U) z (fun x k => if P x then u.val.snd k x else 0))
    (hz : ∀ x, P x → formInclusion U u x = z x + c) :
    (∫ x, formInclusion U u x * z x ∂domainMeasure U) ≤ ∫ x, f x * z x ∂domainMeasure U := by
  have eq := e.test hg
  rw [tensor_transport_clip hg hz C.mb C.hb C.cancel C.div,sub_zero] at eq
  exact (le_add_of_nonneg_right (mul_nonneg tp
    (tensor_diffusion_clip hg C.ma C.ha lp i))).trans_eq eq

theorem TensorSlab.nonneg (C : TensorSlab U S lo hi M) (e : TensorStep τ C.A C.b i f u)
    (tp : 0 ≤ τ) (lp : 0 < lo)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hf : ∀ᵐ x ∂domainMeasure U, 0 ≤ f x) :
    ∀ᵐ x ∂domainMeasure U, 0 ≤ formInclusion U u x := by
  let z := fun x => min (formInclusion U u x) 0
  have clip := euler_clip op bd ne (form_gradient u)
  have b : (∫ x, (z x)^2 ∂domainMeasure U) ≤ 0 := by
    have h := C.clip e tp lp (P := fun x => formInclusion U u x < 0) (c := 0) clip
      (fun _ hx => by rw [min_eq_left hx.le,add_zero])
    have eq (x) : (z x)^2 = formInclusion U u x * z x := by
      unfold z
      rcases le_total (formInclusion U u x) 0 with l|l
      · rw [min_eq_left l,sq]
      · rw [min_eq_right l]; ring
    simp_rw [eq]
    refine h.trans (integral_nonpos_of_ae ?_)
    filter_upwards [hf] with x hx
    exact mul_nonpos_of_nonneg_of_nonpos hx (min_le_right _ _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => sq_nonneg (z x)) clip.1.integrable_sq).mp
    (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hz] with x hx
  exact (sq_eq_zero_iff.mp hx).ge.trans (min_le_left _ _)

theorem TensorSlab.upper (C : TensorSlab U S lo hi M) (e : TensorStep τ C.A C.b i f u)
    (tp : 0 ≤ τ) (lp : 0 < lo) {K : ℝ}
    (hf : ∀ᵐ x ∂domainMeasure U, f x ≤ K) :
    ∀ᵐ x ∂domainMeasure U, formInclusion U u x ≤ K := by
  let z := fun x => max (formInclusion U u x-K) 0
  have clip := (form_gradient u).trunc K
  have b : (∫ x, (z x)^2 ∂domainMeasure U) ≤ 0 := by
    have h := C.clip e tp lp (P := fun x => K < formInclusion U u x) (c := K) clip
      (fun _ hx => by rw [max_eq_left (sub_nonneg.mpr hx.le),sub_add_cancel])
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
    exact c.trans (sub_nonpos.mpr h)
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => sq_nonneg (z x)) clip.1.integrable_sq).mp
    (le_antisymm b (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hz] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (sq_eq_zero_iff.mp hx).le)

end SpatialRDAttractor.Entry
