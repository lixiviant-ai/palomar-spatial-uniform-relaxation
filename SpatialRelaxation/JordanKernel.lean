module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SpatialRDAttractor.Entry

/-- Bound the Jordan kernel uniformly inside the i-th unit interval.
The one-unit loss in exponential decay is independent of both indices. -/
theorem kernel_unit {ρ a b t : ℝ} {m i : ℕ} (rp : 0 ≤ ρ) (k : ℕ)
    (hb : b ∈ Set.Ioc (a+m) (a+m+1)) (ht : a ≤ t) (tb : t ≤ b) (tu : t ≤ a+i+1) :
    (1+(b-t))^k*Real.exp (-ρ*(b-t)) ≤
      2^k * Real.exp ρ * (1+(m:ℝ))^k * Real.exp (-ρ*((m:ℝ)-i)) := by
  have p : (1+(b-t))^k ≤ (2*(1+(m:ℝ)))^k :=
    pow_le_pow_left₀ (by linarith) (by linarith [hb.2,Nat.cast_nonneg (α := ℝ) m]) _
  have e : -ρ*(b-t) ≤ ρ + -ρ*((m:ℝ)-i) := by
    have d : (m:ℝ)-i-1 ≤ b-t := by linarith [hb.1]
    linarith only [mul_le_mul_of_nonneg_left d rp]
  refine (mul_le_mul p (Real.exp_le_exp.mpr e) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_pow,Real.exp_add]
  ring

end SpatialRDAttractor.Entry
