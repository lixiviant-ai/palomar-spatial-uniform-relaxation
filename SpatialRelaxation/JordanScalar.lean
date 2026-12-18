module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SpatialRDAttractor.Entry

/-- On the spectral boundary only the allowed Jordan orders occur.
Strictly faster exponentials absorb any fixed polynomial degree. -/
theorem jordan_scalar (c : ℂ) (ρ : ℝ) (m k : ℕ)
    (hc : c.re ≤ -ρ) (hk : c.re = -ρ → m ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖Complex.exp (t*c) * (t:ℂ)^m / (m.factorial:ℂ)‖ ≤ C*(1+t)^k*Real.exp (-ρ*t) := by
  have eq (t : ℝ) (tp : 0 ≤ t) :
      ‖Complex.exp (t*c) * (t:ℂ)^m / (m.factorial:ℂ)‖ =
        Real.exp (t*c.re) * (t^m / (m.factorial:ℝ)) := by
    rw [Complex.norm_div,Complex.norm_mul,Complex.norm_pow,Complex.norm_exp,Complex.re_ofReal_mul,
      Complex.norm_of_nonneg tp,Complex.norm_natCast,mul_div_assoc]
  rcases hc.eq_or_lt with h|h
  · refine ⟨1,one_pos,fun t tp => ?_⟩
    rw [eq t tp,h,mul_comm t,one_mul,mul_comm (Real.exp _)]
    have a : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have b : t^m ≤ (1+t)^k :=
      (pow_le_pow_left₀ tp (le_add_of_nonneg_left zero_le_one) m).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right tp) (hk h))
    exact mul_le_mul_of_nonneg_right ((div_le_self (by positivity) a).trans b) (Real.exp_pos _).le
  let d := -ρ-c.re
  have dp : 0 < d := sub_pos.mpr h
  refine ⟨(d^m)⁻¹,by positivity,fun t tp => ?_⟩
  have e := Real.pow_div_factorial_le_exp (d*t) (mul_nonneg dp.le tp) m
  rw [mul_pow,mul_div_assoc] at e
  have b := (le_inv_mul_iff₀ (pow_pos dp m)).mpr e
  rw [eq t tp]
  calc
    _ ≤ Real.exp (t*c.re) * ((d^m)⁻¹ * Real.exp (d*t)) :=
      mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
    _ = (d^m)⁻¹ * Real.exp (-ρ*t) := by
      rw [mul_left_comm,← Real.exp_add,show t*c.re + d*t = -ρ*t by unfold d; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right tp)))
      (Real.exp_pos _).le

end SpatialRDAttractor.Entry
