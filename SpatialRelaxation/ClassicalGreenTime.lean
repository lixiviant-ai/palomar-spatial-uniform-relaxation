module

public import SpatialRelaxation.ClassicalGreen

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {d : S → ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

/-- Time integration uses only the classical derivative at interior spatial
points. The terminal term vanishes and the prescribed profile is u at zero. -/
theorem ClassicalGreen.time [IsProbabilityMeasure (domainMeasure U)]
    (h : ClassicalGreen U N d u V) (op : IsOpen U)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ)
    {T : ℝ} (tp : 0 < T) {η : ℝ × (Fin n → ℝ) → ℝ}
    (smooth : ContDiff ℝ ∞ η) (kg : HasCompactSupport η)
    (off : ∀ t ≥ T, ∀ x, η (t,x) = 0) :
    (∫ t in (0:ℝ)..T, ∫ x, η (t,x) * fderiv ℝ φ (u t x) (V t x) ∂domainMeasure U) =
      -(∫ x, η (0,x) * φ (u 0 x) ∂domainMeasure U) -
        ∫ t in (0:ℝ)..T, ∫ x, fderiv ℝ η (t,x) (1,0) * φ (u t x) ∂domainMeasure U := by
  let F := fun y : ℝ × (Fin n → ℝ) =>
    η y * fderiv ℝ φ (u y.1 y.2) (V y.1 y.2)
  let G := fun y : ℝ × (Fin n → ℝ) => fderiv ℝ η y (1,0) * φ (u y.1 y.2)
  have cf : Continuous F := smooth.continuous.mul
    (((sm.continuous_fderiv (by simp)).comp h.cu).clm_apply h.cv)
  have cg : Continuous G := ((smooth.continuous_fderiv (by simp)).clm_apply
    continuous_const).mul (sm.continuous.comp h.cu)
  let τ := volume.restrict (Ioc (0:ℝ) T)
  let μ := domainMeasure U
  have fi : Integrable F (τ.prod μ) := cf.integrable_of_hasCompactSupport kg.mul_right
  have gi : Integrable G (τ.prod μ) :=
    cg.integrable_of_hasCompactSupport ((kg.fderiv_apply ℝ (1,0)).mul_right)
  rw [eq_sub_iff_add_eq,intervalIntegral.integral_of_le tp.le,
    intervalIntegral.integral_of_le tp.le]
  change (∫ t, ∫ x, F (t,x) ∂μ ∂τ) + (∫ t, ∫ x, G (t,x) ∂μ ∂τ) = _
  rw [← integral_prod F fi,← integral_prod G gi,← integral_add' fi gi,
    integral_prod_symm _ (fi.add gi),← integral_neg]
  refine integral_congr_ae ((domainSupport op).mono fun x hx => ?_)
  let W := fun t => η (t,x) * φ (u t x)
  let D := fun t => F (t,x) + G (t,x)
  have hd (t) (ht : t ∈ uIcc 0 T) : HasDerivAt W (D t) t := by
    rw [uIcc_of_le tp.le] at ht
    have h₁ : HasDerivAt (fun s => (s,x)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    have h₂ := (smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t h₁
    have h₃ := (sm.differentiable (by simp) (u t x)).hasFDerivAt.comp_hasDerivAt t (h.dt t ht.1 x hx)
    unfold D F G
    rw [add_comm]
    exact h₂.mul h₃
  have cd : Continuous D :=
    (cf.add cg).comp (continuous_id.prodMk continuous_const)
  change (∫ t in Ioc (0:ℝ) T, D t) = -(η (0,x) * φ (u 0 x))
  rw [← intervalIntegral.integral_of_le tp.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cd.intervalIntegrable _ _)]
  simp only [W,off T le_rfl,zero_mul,zero_sub]

end SpatialRDAttractor.Entry
