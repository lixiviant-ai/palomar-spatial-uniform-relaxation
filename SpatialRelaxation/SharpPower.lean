module

public import SpatialRelaxation.SlowGroup

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- After multiplying by time, the entire lower-degree part costs at
most a fixed multiple of the leading power. This includes degree zero. -/
theorem sharp_power (c : ℂ) (k : ℕ) (z : ℕ → V) (nz : z k ≠ 0) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 < D ∧ ∀ t ≥ T,
      D*(t^k*exp (c.re*t)) ≤ ‖∑ m ∈ Finset.range (k+1), jordanCoeff c m t • z m‖ := by
  let a := fun m : ℕ => ‖z m‖ / (m.factorial : ℝ)
  have an (m) : 0 ≤ a m := by unfold a; positivity
  have ap : 0 < a k := div_pos (norm_pos_iff.mpr nz) (by positivity)
  let B := ∑ m ∈ Finset.range k, a m
  refine ⟨max 1 (B/(a k/2)),a k/2,le_max_left _ _,half_pos ap,?_⟩
  intro t ht
  have tp := (le_max_left _ _).trans ht
  have pt := zero_lt_one.trans_le tp
  have bt := (div_le_iff₀ (half_pos ap)).mp ((le_max_right _ _).trans ht)
  have eq (m) : ‖jordanCoeff c m t • z m‖ = a m*(t^m*exp (c.re*t)) := by
    rw [norm_smul,jordanCoeff,Complex.norm_div,Complex.norm_mul,Complex.norm_pow,
      Complex.norm_exp,Complex.re_ofReal_mul,Complex.norm_of_nonneg pt.le,
      Complex.norm_natCast,mul_comm t c.re]
    unfold a
    ring
  let R := ∑ m ∈ Finset.range k, jordanCoeff c m t • z m
  have low : t*‖R‖ ≤ B*(t^k*exp (c.re*t)) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) pt.le).trans ?_
    unfold B
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [eq,show t*(a m*(t^m*exp (c.re*t))) = a m*(t^(m+1)*exp (c.re*t)) by
      rw [pow_succ]; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ tp (Finset.mem_range.mp hm)) (exp_pos _).le) (an m)
  have small : ‖R‖ ≤ a k/2*(t^k*exp (c.re*t)) := by
    apply le_of_mul_le_mul_left _ pt
    rw [← mul_assoc t (a k/2)]
    exact low.trans (mul_le_mul_of_nonneg_right bt (by positivity))
  rw [Finset.sum_range_succ]
  have h := norm_sub_le (R + jordanCoeff c k t • z k) R
  rw [add_sub_cancel_left,eq] at h
  change _ ≤ ‖R + jordanCoeff c k t • z k‖
  linarith only [small,h]

end SpatialRDAttractor.Entry

