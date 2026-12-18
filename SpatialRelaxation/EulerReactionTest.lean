module

public import SpatialRelaxation.NeumannGradient
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
open Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The reaction field need only be bounded on the support of the test
derivative. The same constant works for every initial concentration. -/
theorem euler_reaction_test {S E : Type*} [Fintype S] [Fintype E] (N : Network S E)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ → S → ℝ,
      (∀ t ≥ (0:ℝ), HasDerivAt v (N.field (v t)) t) →
      ∀ τ : ℝ, 0 ≤ τ → |φ (v τ)-φ (v 0)| ≤ C*τ := by
  have field : Continuous N.field := by
    apply continuous_pi
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  let F := fun z => fderiv ℝ φ z (N.field z)
  have cf : Continuous F := (sm.continuous_fderiv (by simp)).clm_apply field
  obtain ⟨M,hM⟩ := IsCompact.exists_bound_of_continuousOn (kg.fderiv ℝ) cf.continuousOn
  have bound (z) : ‖F z‖ ≤ |M|+1 := by
    by_cases hz : z ∈ tsupport (fderiv ℝ φ)
    · exact (hM z hz).trans ((le_abs_self _).trans (lt_add_one _).le)
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    simp only [F,e,zero_apply,norm_zero]
    positivity
  refine ⟨|M|+1,by positivity,?_⟩
  intro v ode τ hp
  have h (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivWithinAt (φ ∘ v) (F (v t)) (Ici (0:ℝ)) t :=
    ((sm.differentiable (by simp) (v t)).hasFDerivAt.comp_hasDerivAt t (ode t ht)).hasDerivWithinAt
  have a := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun t _ => bound (v t)) (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) (show τ ∈ Ici (0:ℝ) from hp)
  simpa only [Function.comp_apply,sub_zero,Real.norm_eq_abs,abs_of_nonneg hp] using a

end SpatialRDAttractor.Entry

