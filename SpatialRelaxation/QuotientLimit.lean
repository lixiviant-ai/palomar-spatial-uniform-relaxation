module

public import SpatialRelaxation.QuotientRay
public import SpatialRelaxation.NeumannStatic

@[expose] public section
open Real Filter Set Topology
open scoped ENNReal
namespace SpatialRDAttractor.Entry

/-- An arbitrarily small trial slice can have quotient within ε of
the chosen block value, independently of the entropy cutoff τ. -/
theorem quotient_choose {l K δ ε τ : ℝ} (lp : 0 < l) (kp : 0 < K) (dp : 0 < δ)
    (ep : 0 < ε) (tp : 0 < τ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ δ ∧ ∀ H : ℝ, 2*a^2-K*a^3 ≤ H → H ≤ 9*a^2+K*a^3 →
      0 < H ∧ H < τ ∧ (2*a^2*l+K*a^3)/H ≤ l+ε := by
  let B := (1+l+ε)*K
  have bp : 0 < B := by unfold B; positivity
  let a := min δ (min 1 (min (1/K) (min (τ/11) (ε/B))))
  have ap : 0 < a := by unfold a; positivity
  have h : a ≤ δ ∧ a ≤ 1 ∧ a ≤ 1/K ∧ a ≤ τ/11 ∧ a ≤ ε/B := by
    simpa only [le_min_iff] using (show a ≤ min δ (min 1 (min (1/K) (min (τ/11) (ε/B))))
      from le_rfl)
  obtain ⟨ad,au,ak,at',ab⟩ := h
  refine ⟨a,ap,ad,?_⟩
  intro H lo hi
  have small : K*a^3 ≤ a^2 := by
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ kp).mp ak) (sq_nonneg a)]
  have hp : 0 < H := by linarith only [lo,small,sq_pos_of_pos ap]
  refine ⟨hp,by linarith only [hi,small,at',ap,mul_le_mul_of_nonneg_left au ap.le],?_⟩
  rw [div_le_iff₀ hp]
  have err := mul_le_mul_of_nonneg_right ((le_div_iff₀ bp).mp ab) (sq_nonneg a)
  unfold B at err
  linarith only [err,mul_le_mul_of_nonneg_left lo (add_pos lp ep).le,
    mul_nonneg ep.le (sq_nonneg a)]

theorem quotient_floor {ε : ℝ} (n : ℕ) (ep : 0 < ε) (l C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ H : ℝ, 0 < H → H < δ →
      l-ε ≤ (l*H-C*H^rootOrder n)/H := by
  have p : 0 < rootOrder n - 1 := sub_pos.mpr (rootOrder_bounds n).1
  have ct : Continuous (fun x : ℝ => C*x^(rootOrder n-1)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr p.le)
  have near : ∀ᶠ x : ℝ in 𝓝 0, C*x^(rootOrder n-1) ≤ ε :=
    ct.continuousAt.eventually (Iic_mem_nhds (by simpa [zero_rpow p.ne'] using ep))
  obtain ⟨δ,dp,h⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min δ 1,lt_min dp one_pos,min_le_right _ _,?_⟩
  intro H hp small
  have a : C*H^(rootOrder n-1) ≤ ε := h (by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hp]
    exact small.trans_le (min_le_left _ _))
  rw [le_div_iff₀ hp]
  have eq : H^rootOrder n = H^(rootOrder n-1)*H := by
    rw [← Real.rpow_add_one hp.ne',sub_add_cancel]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right a hp.le]

end SpatialRDAttractor.Entry

