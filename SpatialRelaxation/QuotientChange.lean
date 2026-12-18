module

public import SpatialRelaxation.NeumannTaylor
public import SpatialRelaxation.NeumannRayleigh

@[expose] public section
open Real Set Metric
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E]

/-- Rescaling the root perturbation first keeps the derivative on a
fixed compact set. The compatibility correction costs one extra power. -/
theorem quotient_change (F : (S → ℝ) → ℝ) (smooth : ContDiff ℝ 1 F)
    (scale : ∀ v (c : ℝ), F (c • v) = c^2*F v) (x : S → ℝ)
    {C L : ℝ} (cp : 0 < C) (_lp : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a t : ℝ) (r : S → ℝ), 0 < a → a ≤ 1 → |t| ≤ L →
      ‖r‖ ≤ C*a^2 → |F (r+(a*t) • x) - (a*t)^2*F x| ≤ K*a^3 := by
  let R := C+L*‖x‖
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : S → ℝ) R).exists_bound_of_continuousOn
    (smooth.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨(|M|+1)*C,by positivity,?_⟩
  intro a t r ap au ht hr
  let v := t • x
  let u := a⁻¹ • r + v
  have nv : ‖v‖ ≤ L*‖x‖ := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have diff : ‖u-v‖ ≤ C*a := by
    unfold u
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),
      inv_mul_le_iff₀ ap]
    exact hr.trans_eq (by ring)
  have vu : v ∈ closedBall (0 : S → ℝ) R := by
    rw [mem_closedBall,dist_zero_right]
    exact nv.trans (le_add_of_nonneg_left cp.le)
  have uu : u ∈ closedBall (0 : S → ℝ) R := by
    rw [mem_closedBall,dist_zero_right]
    have h := norm_add_le (u-v) v
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (diff.trans (mul_le_of_le_one_right cp.le au)) nv)
  have b := (convex_closedBall (0 : S → ℝ) R).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => smooth.differentiable one_ne_zero y) hm vu uu
  have h : |F u-F v| ≤ (|M|+1)*(C*a) := by
    rw [← Real.norm_eq_abs]
    exact b.trans (mul_le_mul ((le_abs_self M).trans (lt_add_one _).le)
      diff (norm_nonneg _) (by positivity))
  have eq : a • u = r+(a*t) • x := by
    unfold u v
    rw [smul_add,smul_inv_smul₀ ap.ne',smul_smul]
  rw [← eq,scale,mul_pow,mul_assoc (a^2),← scale x t,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg a)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans_eq (by ring)

theorem quotient_gram (N : Network S E) (q x : S → ℝ)
    {C L : ℝ} (cp : 0 < C) (lp : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a t : ℝ) (r : S → ℝ), 0 < a → a ≤ 1 → |t| ≤ L →
      ‖r‖ ≤ C*a^2 →
      let z := r+(a*t) • x
      |(∑ i, z i*N.gramOp q z i) - (a*t)^2*(∑ i, x i*N.gramOp q x i)| ≤ K*a^3 := by
  exact quotient_change (fun z => ∑ i, z i*N.gramOp q z i)
    (by unfold Network.gramOp Network.jumpPair Network.complexPair; fun_prop)
    (N.gram_scale q) x cp lp

theorem quotient_mass (x : S → ℝ) {C L : ℝ} (cp : 0 < C) (lp : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a t : ℝ) (r : S → ℝ), 0 < a → a ≤ 1 → |t| ≤ L →
      ‖r‖ ≤ C*a^2 →
      |(∑ i, (r+(a*t) • x) i ^ 2) - (a*t)^2*(∑ i, x i^2)| ≤ K*a^3 := by
  exact quotient_change (fun z => ∑ i, z i^2) (by fun_prop)
    (by intro v c; simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]) x cp lp

end SpatialRDAttractor.Entry

