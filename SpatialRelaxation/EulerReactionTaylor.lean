module

public import SpatialRelaxation.EulerReactionTest

@[expose] public section
open Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- A quadratic error uniform in the initial point. The first-order
estimate applies again to the derivative of the test along the field. -/
theorem euler_reaction_taylor {S E : Type*} [Fintype S] [Fintype E] (N : Network S E)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ → S → ℝ,
      (∀ t ≥ (0:ℝ), HasDerivAt v (N.field (v t)) t) →
      ∀ τ : ℝ, 0 ≤ τ → |φ (v τ)-φ (v 0)-τ*fderiv ℝ φ (v 0) (N.field (v 0))| ≤ C*τ^2 := by
  have field : ContDiff ℝ ∞ N.field := by
    apply contDiff_pi.mpr
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  let F := fun z => fderiv ℝ φ z (N.field z)
  have sf : ContDiff ℝ ∞ F := (sm.fderiv_right (by simp)).clm_apply field
  have kf : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (kg.fderiv ℝ)
    intro z hz
    by_contra h
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
    exact hz (by simp [F,e])
  obtain ⟨C,cp,hC⟩ := euler_reaction_test N sf kf
  refine ⟨C,cp,?_⟩
  intro v ode τ hp
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) τ) :
      HasDerivWithinAt (fun u => φ (v u)-u*F (v 0)) (F (v t)-F (v 0)) (Icc 0 τ) t := by
    have d := (sm.differentiable (by simp) (v t)).hasFDerivAt.comp_hasDerivAt t (ode t ht.1)
    simpa only [one_mul,Function.comp_def] using!
      (d.sub ((hasDerivAt_id' t).mul_const (F (v 0)))).hasDerivWithinAt (s := Icc 0 τ)
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) τ) : ‖F (v t)-F (v 0)‖ ≤ C*τ := by
    rw [Real.norm_eq_abs]
    exact (hC v ode t ht.1).trans (mul_le_mul_of_nonneg_left ht.2 cp.le)
  have a := (convex_Icc (0:ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le h bound
    (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)
  rw [sub_right_comm, sq, ← mul_assoc]
  simpa only [zero_mul,sub_zero,Real.norm_eq_abs,abs_of_nonneg hp] using a

end SpatialRDAttractor.Entry
