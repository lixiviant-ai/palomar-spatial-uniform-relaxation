module

public import SpatialRelaxation.StrongPair

/-! A shared integrable time budget for all uniformly bounded spatial tests. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {lo hi : ℝ}


private theorem budget_point {M a : ℝ} (am : |a| ≤ M) (r : ℝ) (d F : Fin n → ℝ) :
    |a*r - ∑ k, d k * F k| ≤
      M * |r| + (∑ k, F k ^ 2) + ∑ k, d k ^ 2 := by
  rw [add_assoc]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right am (abs_nonneg _)
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (d k + F k)],
    by nlinarith [sq_nonneg (d k - F k)]⟩

theorem AverageData.pair_budget (h : AverageData μ N A b u₀ u p lo hi)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L)
    {M : ℝ} (hm : 0 ≤ M) :
    ∃ G : ℝ → ℝ, (∀ t, 0 ≤ G t) ∧ (∀ T > (0:ℝ), IntegrableOn G (Ioc 0 T)) ∧
      ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, |ψ x| ≤ M) →
        ∃ V : ℝ → ℝ, (∀ T > (0:ℝ), IntegrableOn V (Ioc 0 T)) ∧
          (∀ T > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T), |V t| ≤ G t +
            (∫ x, ∑ k, (coordGradient ψ x k)^2 ∂μ)) ∧
          ∀ᵐ t : ℝ, 0 < t → (∫ x, ψ x * φ (u t x) ∂μ) =
            (∫ x, ψ x * φ (u₀ x) ∂μ) + primitive 0 V t := by
  let R := fun z : ℝ × (Fin n → ℝ) =>
    M * |rate N φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2)| +
      ∑ k, (flux φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) (b z.1 z.2) k)^2
  have ir (T : ℝ) (tp : 0 < T) : Integrable R ((volume.restrict (Ioc 0 T)).prod μ) :=
    ((integrable_rate N h.mu h.mp h.ma (h.ell T tp) (h.energy T tp) sm
      (kg.fderiv ℝ)).abs.const_mul M).add (h.flux_sq sm kg mb bb T tp)
  refine ⟨fun t => ∫ x, R (t,x) ∂μ,fun t => integral_nonneg fun x => ?_,
    fun T tp => (ir T tp).integral_prod_left,?_⟩
  · exact add_nonneg (mul_nonneg hm (abs_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro ψ sp kp bm
  have i := h.pair_integrable sm kg sp kp mb bb
  refine ⟨fun t => ∫ x, ψ x * rate N φ (u t x) (p t x) (A t x) -
    ∑ k, coordGradient ψ x k * flux φ (u t x) (p t x) (A t x) (b t x) k ∂μ,
    fun T tp => (i T tp).2.1.integral_prod_left,?_,?_⟩
  · intro T tp
    have dc := sp.continuous_fderiv (by simp)
    obtain ⟨D,hd⟩ := (kp.fderiv ℝ).exists_bound_of_continuous dc
    have idg : Integrable (fun x => ∑ k, (coordGradient ψ x k)^2) μ := by
      refine integrable_finsetSum _ fun k _ => ?_
      let e := (Pi.single k 1 : Fin n → ℝ)
      have c : Continuous (fun x => coordGradient ψ x k) := dc.clm_apply continuous_const
      refine (integrable_const ((D * ‖e‖)^2)).mono' (c.pow 2).aestronglyMeasurable ?_
      refine Eventually.of_forall fun x => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ ψ x).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))) _
    filter_upwards [(ir T tp).prod_right_ae] with t ht
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (ht.add idg) ?_).trans ?_)
    · exact Eventually.of_forall fun x => budget_point (bm x) _ (coordGradient ψ x)
        (flux φ (u t x) (p t x) (A t x) (b t x))
    · exact (integral_add ht idg).le
  have e := (h.pair sm kg sp kp mb bb).endpoint
    (fun T tp => by
      rw [intervalIntegrable_iff,uIoc_of_le tp.le]
      exact (i T tp).1.integral_prod_left)
    (fun T tp => by
      rw [intervalIntegrable_iff,uIoc_of_le tp.le]
      exact (i T tp).2.1.integral_prod_left)
  filter_upwards [e] with t ht tp
  simpa only [primitive,zero_add] using ht tp.le

end SpatialRDAttractor.Entry

