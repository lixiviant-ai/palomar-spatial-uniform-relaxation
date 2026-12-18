module

public import SpatialRelaxation.Weak
public import SpatialRelaxation.Equilibrium
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]

/-- A spatially constant trajectory satisfies the full no-flux identity.
Only the time equation contributes, regardless of the diffusion tensors. -/
theorem homogeneous_weak {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {N : Network S E} {u : ℝ → S → ℝ} (ct : Continuous u)
    (ode : ∀ t ≥ (0:ℝ), HasDerivAt u (N.field (u t)) t)
    (A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ) :
    WeakIdentity μ N A (fun _ _ => 0) (fun _ => u 0) (fun t _ => u t) (fun _ _ => 0) := by
  intro φ sm _ T tp η smooth kg off
  have gz (z : S → ℝ) : gradient z (0 : Fin n → S → ℝ) = 0 := by
    ext
    simp [gradient]
  have dz (B : S → Fin n → Fin n → ℝ) (k : Fin n) : diffusion B 0 k = 0 := by
    ext
    simp [diffusion]
  simp only [rate,gz,dz,Pi.zero_apply,map_zero,mul_zero,Finset.sum_const_zero,
    sub_zero,show ((0:ℝ),(0:Fin n → ℝ)) = 0 from rfl, add_zero]
  let F := fun y : ℝ × (Fin n → ℝ) =>
    η y * fderiv ℝ φ (u y.1) (N.field (u y.1))
  let G := fun y : ℝ × (Fin n → ℝ) => fderiv ℝ η y (1,0) * φ (u y.1)
  have cf : Continuous F := smooth.continuous.mul
    (((sm.continuous_fderiv (by simp)).comp (ct.comp continuous_fst)).clm_apply
      (N.continuousField.comp (ct.comp continuous_fst)))
  have cg : Continuous G := ((smooth.continuous_fderiv (by simp)).clm_apply
    continuous_const).mul (sm.continuous.comp (ct.comp continuous_fst))
  let τ := volume.restrict (Ioc (0:ℝ) T)
  have fi : Integrable F (τ.prod μ) :=
    cf.integrable_of_hasCompactSupport (kg.mul_right)
  have gi : Integrable G (τ.prod μ) :=
    cg.integrable_of_hasCompactSupport ((kg.fderiv_apply ℝ (1,0)).mul_right)
  rw [eq_sub_iff_add_eq,intervalIntegral.integral_of_le tp.le,
    intervalIntegral.integral_of_le tp.le]
  change (∫ t, ∫ x, F (t,x) ∂μ ∂τ) + (∫ t, ∫ x, G (t,x) ∂μ ∂τ) = _
  rw [← integral_prod F fi,← integral_prod G gi,← integral_add' fi gi,
    integral_prod_symm _ (fi.add gi),← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  let V := fun t => η (t,x) * φ (u t)
  let D := fun t => F (t,x) + G (t,x)
  have hd (t) (ht : t ∈ uIcc 0 T) : HasDerivAt V (D t) t := by
    rw [uIcc_of_le tp.le] at ht
    have h₁ : HasDerivAt (fun s => (s,x)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    have h₂ := (smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t h₁
    have h₃ := (sm.differentiable (by simp) (u t)).hasFDerivAt.comp_hasDerivAt t (ode t ht.1)
    unfold D F G
    rw [add_comm]
    exact h₂.mul h₃
  have cd : Continuous D :=
    (cf.add cg).comp (continuous_id.prodMk continuous_const)
  change (∫ t in Ioc (0:ℝ) T, D t) = -(η (0,x) * φ (u 0))
  rw [← intervalIntegral.integral_of_le tp.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cd.intervalIntegrable _ _)]
  simp only [V,off T le_rfl,zero_mul,zero_sub]

end SpatialRDAttractor.Entry
