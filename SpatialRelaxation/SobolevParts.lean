module

public import SpatialRelaxation.SobolevDefs
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Compact interior testing of ambient smooth functions. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- Integrate by parts in ambient space, using the interior support of the test
and its derivative to pass between the domain and the full-space integral. -/
theorem smoothParts {n : ℕ} {U : Set (Fin n → ℝ)}
    (_op : IsOpen U) (_bd : Bornology.IsBounded U)
    {v ψ : (Fin n → ℝ) → ℝ} (hv : ContDiff ℝ 1 v) (hs : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U) (k : Fin n) :
    (∫ x, ψ x * coordGradient v x k ∂domainMeasure U) =
      -(∫ x, coordGradient ψ x k * v x ∂domainMeasure U) := by
  let e : Fin n → ℝ := Pi.single k 1
  have hs' : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hv' : Continuous (fun x => fderiv ℝ v x e) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ ψ x e * v x) volume :=
    (hs'.mul hv.continuous).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ e).mul_right
  have h2 : Integrable (fun x => ψ x * fderiv ℝ v x e) volume :=
    (hs.continuous.mul hv').integrable_of_hasCompactSupport hk.mul_right
  have h3 : Integrable (fun x => ψ x * v x) volume :=
    (hs.continuous.mul hv.continuous).integrable_of_hasCompactSupport hk.mul_right
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := ψ) (g := v) (v := e) h1 h2 h3
    (fun x _ => hs.differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  have hl : ∀ x, x ∉ U → ψ x * coordGradient v x k = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@sub x) hx), zero_mul]
  have hr : ∀ x, x ∉ U → coordGradient ψ x k * v x = 0 := by
    intro x hx
    rw [coordGradient, fderiv_of_notMem_tsupport ℝ (mt (@sub x) hx)]
    simp
  unfold domainMeasure
  rw [integral_smul_measure, integral_smul_measure,
      setIntegral_eq_integral_of_forall_compl_eq_zero hl,
      setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  unfold coordGradient
  unfold e at hi
  rw [hi, smul_neg]

end SpatialRDAttractor.Entry

