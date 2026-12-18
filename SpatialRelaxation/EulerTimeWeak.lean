module

public import SpatialRelaxation.EulerScalarBalance

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T L : ℝ} {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}

theorem euler_interval (tp : 0 < T) {f : ℝ × (Fin n → ℝ) → ℝ}
    (hf : Integrable f (cylMeasure U T)) :
    (∫ z, f z ∂cylMeasure U T) =
      ∫ t in (0:ℝ)..T, ∫ x, f (t,x) ∂domainMeasure U := by
  unfold cylMeasure at hf ⊢
  rw [integral_prod _ hf,intervalIntegral.integral_of_le tp.le,integral_Ico_eq_integral_Ioc]

theorem euler_time_weak (tp : 0 < T)
    {v : ℝ × (Fin n → ℝ) → S → ℝ}
    (mv : Measurable v) (nv : ∀ z i, 0 ≤ v z i)
    (mh : ∀ i, MemLp (fun z => √(v z i)) 2 (cylMeasure U T))
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    {η : ℝ × (Fin n → ℝ) → ℝ} (se : ContDiff ℝ ∞ η)
    (de : ∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η (r,x)) t| ≤ L)
    (dt : ∀ t x, deriv (fun r => η (r,x)) t = fderiv ℝ η (t,x) (1,0)) :
    (∫ z, deriv (fun t => η (t,z.2)) z.1 * φ (v z) ∂cylMeasure U T) =
      ∫ t in (0:ℝ)..T, ∫ x, fderiv ℝ η (t,x) (1,0) * φ (v (t,x)) ∂domainMeasure U := by
  have iv (i) : Integrable (fun z => v z i) (cylMeasure U T) :=
    (mh i).integrable_sq.congr (ae_of_all _ fun z => Real.sq_sqrt (nv z i))
  obtain ⟨B,b⟩ := kg.exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  have ic : Integrable (fun z => φ (v z)) (cylMeasure U T) := by
    refine (((integrable_finsetSum Finset.univ (fun i _ => iv i)).const_mul |B|).add
      (integrable_const |φ 0|)).mono' (sm.continuous.measurable.comp mv).aestronglyMeasurable ?_
    filter_upwards with z
    have h := (convex_univ (𝕜 := ℝ) (E := S → ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => sm.differentiable (by simp) x) (fun x _ => (b x).trans (le_abs_self B))
      (mem_univ 0) (mem_univ (v z))
    rw [sub_zero] at h
    have r : ‖v z‖ ≤ ∑ i, v z i := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => nv z i)).mpr
      intro i
      rw [Real.norm_of_nonneg (nv z i)]
      exact Finset.single_le_sum (f := v z) (fun j _ => nv z j) (Finset.mem_univ i)
    exact (norm_le_norm_sub_add (φ (v z)) (φ 0)).trans (add_le_add
      (h.trans (mul_le_mul_of_nonneg_left r (abs_nonneg _))) le_rfl)
  have ce : Continuous (fun z => fderiv ℝ η z (1,0)) :=
    (se.continuous_fderiv (by simp)).clm_apply continuous_const
  have m := ic.bdd_mul (c := L) ce.aestronglyMeasurable (by
    filter_upwards [cyl_interior U T] with z hz
    rw [Real.norm_eq_abs,← dt z.1 z.2]
    exact de _ hz.1.le _)
  simp_rw [dt]
  exact euler_interval tp m

end SpatialRDAttractor.Entry
