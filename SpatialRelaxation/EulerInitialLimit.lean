module

public import SpatialRelaxation.EulerCapSample

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H M : ℝ} {q d : S → ℝ}

theorem euler_initial_limit (p : ∀ j, EulerPath U N q d (h j) H)
    (ht : Tendsto h atTop (𝓝 0)) {u : (Fin n → ℝ) → S → ℝ}
    (init : ∀ x, ∀ᶠ j in atTop, ((p j).w 0).val x = u x)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {η : (Fin n → ℝ) → ℝ} (me : Measurable η) (vb : ∀ x, |η x| ≤ M) :
    Tendsto (fun j => eulerProbe φ η ((p j).w 0) +
      h j * eulerInitial N φ η ((p j).w 0)) atTop
      (𝓝 (∫ x, η x * φ (u x) ∂domainMeasure U)) := by
  have aux (F : (S → ℝ) → ℝ) (cf : Continuous F) (kf : HasCompactSupport F) :
      Tendsto (fun j => eulerProbe F η ((p j).w 0)) atTop
        (𝓝 (∫ x, η x * F (u x) ∂domainMeasure U)) := by
    obtain ⟨B,b⟩ := kf.exists_bound_of_continuous cf
    unfold eulerProbe
    refine tendsto_integral_of_dominated_convergence (fun _ => M*B)
      (fun j => (me.mul (cf.measurable.comp ((p j).w 0).meas)).aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul,Real.norm_eq_abs (η x)]
      exact mul_le_mul (vb x) (b _) (norm_nonneg _) ((abs_nonneg _).trans (vb x))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [init x] with j hj
      rw [hj]
  let F := fun z => fderiv ℝ φ z (N.field z)
  have field : Continuous N.field := by
    apply continuous_pi
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  have cf : Continuous F := (sm.continuous_fderiv (by simp)).clm_apply field
  have kf : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (kg.fderiv ℝ)
    intro z hz
    by_contra a
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp a).self_of_nhds
    exact hz (by simp [F,e])
  have r := (aux φ sm.continuous kg).add (ht.mul (aux F cf kf))
  rw [zero_mul,add_zero] at r
  exact r

end SpatialRDAttractor.Entry
