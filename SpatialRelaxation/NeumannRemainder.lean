module

public import SpatialRelaxation.NeumannSobolev

@[expose] public section

open Real Set Filter Topology Metric
open scoped ENNReal
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S]

/-- The sum of coordinate powers controls the sup norm even for the
empty species set. -/
theorem gain_norm_sum (n : ℕ) (x : S → ℝ) :
    ‖x‖ ^ gainPower n ≤ ∑ i, |x i| ^ gainPower n := by
  have gp : 0 < gainPower n := by unfold gainPower; positivity
  by_contra! h
  have p : 0 < ‖x‖ := by
    by_contra! b
    rw [le_antisymm b (norm_nonneg _),Real.zero_rpow gp.ne'] at h
    exact h.not_ge (Finset.sum_nonneg fun i _ => by positivity)
  refine (lt_irrefl ‖x‖) ((pi_norm_lt_iff p).mpr ?_)
  intro i
  rw [Real.norm_eq_abs]
  by_contra! ge
  exact h.not_ge ((Real.rpow_le_rpow (norm_nonneg _) ge gp.le).trans
    (Finset.single_le_sum (f := fun j => |x j| ^ gainPower n)
      (fun j _ => by positivity) (Finset.mem_univ i)))

/-- Convert a local cubic remainder to a global error controlled by
the Sobolev gain. Only the quadratic upper bound is used outside the ball. -/
theorem neumann_remainder (n : ℕ) (Q : (S → ℝ) → ℝ) (D : (S → ℝ) → ℝ≥0∞)
    {A C : ℝ} (ap : 0 < A) (cp : 0 < C) (bound : ∀ x, Q x ≤ A*‖x‖^2)
    (localBound : ∀ᶠ x in 𝓝 0, ENNReal.ofReal (Q x - C*‖x‖^3) ≤ D x) :
    ∃ M : ℝ, 0 < M ∧ ∀ x,
      ENNReal.ofReal (Q x - M*(∑ i, |x i|^gainPower n)) ≤ D x := by
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp localBound
  let r := min δ 1
  let α := 1/((n:ℝ)+1)
  have hp : 0 < α := by unfold α; positivity
  have hu : α ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1) |>.trans_eq (by norm_num)
  have rp : 0 < r := lt_min dp one_pos
  let M := C+A/r^α
  have mp : 0 < M := by unfold M; positivity
  refine ⟨M,mp,?_⟩
  intro x
  have main := mul_le_mul_of_nonneg_left (gain_norm_sum n x) mp.le
  refine (ENNReal.ofReal_le_ofReal (sub_le_sub_left main _)).trans ?_
  rcases lt_or_ge ‖x‖ r with small|large
  · have j := near (mem_ball_zero_iff.mpr (small.trans_le (min_le_left _ _)))
    have e : ‖x‖ ^ (3:ℕ) ≤ ‖x‖ ^ gainPower n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (small.le.trans (min_le_right _ _))
        (by unfold gainPower; positivity) (by change 2+α ≤ _; norm_num; linarith)
    refine (ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _)).trans j
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) e (by positivity) mp.le
  have b : A*‖x‖^2 ≤ M * ‖x‖^gainPower n := by
    change _ ≤ M * ‖x‖ ^ ((2:ℝ)+α)
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) hp.le,Real.rpow_two]
    calc
      _ = A/r^α * (‖x‖^2 * r^α) := by field_simp
      _ ≤ M * (‖x‖^2 * ‖x‖^α) := mul_le_mul (le_add_of_nonneg_left cp.le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le large hp.le) (sq_nonneg _))
        (by positivity) mp.le
  rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr ((bound x).trans b))]
  exact bot_le

end SpatialRDAttractor.Entry
