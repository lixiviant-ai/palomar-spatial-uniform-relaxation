module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A finite dyadic decomposition of the excess over the quadratic power. -/

@[expose] public section

namespace SpatialRDAttractor.Entry

private theorem dyadic_root (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (bound : x ≤ 2*((2:ℝ)^m)^(n+1)) :
    x^(1/((n:ℝ)+1)) ≤ 2 * (2:ℝ)^m := by
  have b : x ≤ (2 * (2:ℝ)^m)^(n+1) := by
    rw [mul_pow]
    exact bound.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_ne_zero n)) (by positivity))
  have r := Real.rpow_le_rpow hx b (by positivity : 0 ≤ 1/((n:ℝ)+1))
  rw [one_div,← Nat.cast_add_one,Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero n)] at r
  simpa only [one_div,Nat.cast_add_one] using r

/-- On the last nontrivial dyadic layer, the preceding truncation retains
at least half the input. Its weight pays for the fractional power. -/
theorem neumann_dyadic (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (bound : x ≤ 2*((2:ℝ)^m)^(n+1)) :
    x^(2+1/((n:ℝ)+1) : ℝ) ≤ 16*(x^2 + ∑ i ∈ Finset.range m,
      (2:ℝ)^i * max (x-((2:ℝ)^i)^(n+1)) 0 ^ 2) := by
  rw [Real.rpow_add_of_nonneg hx (by norm_num) (by positivity),Real.rpow_two]
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero]
    have r := dyadic_root n hx 0 bound
    rw [pow_zero,mul_one] at r
    linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg x),sq_nonneg x]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases h : x ≤ 2*((2:ℝ)^m)^(n+1)
    · exact (ih h).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (le_add_of_nonneg_right (by positivity))) (by norm_num))
    have e := dyadic_root n hx (m+1) bound
    rw [pow_succ] at e
    have p : x/2 ≤ max (x-((2:ℝ)^m)^(n+1)) 0 :=
      le_trans (by linarith only [h]) (le_max_left _ _)
    have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) p 2)
      (by positivity : 0 ≤ (2:ℝ)^m)
    have s : 0 ≤ ∑ i ∈ Finset.range m, (2:ℝ)^i * max (x-((2:ℝ)^i)^(n+1)) 0 ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith only [q,s,sq_nonneg x,mul_le_mul_of_nonneg_left e (sq_nonneg x)]

end SpatialRDAttractor.Entry

