module

public import SpatialRelaxation.JordanScalar
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace SpatialRDAttractor.Entry

/-- Coefficient of the m-th nilpotent power in a Jordan block exponential. -/
noncomputable def jordanCoeff (c : ℂ) (m : ℕ) (t : ℝ) :=
  Complex.exp (t*c) * (t:ℂ)^m / (m.factorial:ℂ)

theorem jordanCoeff_zero (c : ℂ) (m : ℕ) :
    jordanCoeff c m 0 = if m = 0 then 1 else 0 := by
  cases m <;> simp [jordanCoeff]

theorem jordanCoeff_deriv (c : ℂ) (m : ℕ) (t : ℝ) :
    HasDerivAt (jordanCoeff c m)
      (c * jordanCoeff c m t + (if m = 0 then 0 else jordanCoeff c (m-1) t)) t := by
  have id := hasDerivAt_id' (t:ℂ)
  have d := ((((id.mul_const c).cexp).fun_mul (id.fun_pow m)).div_const
    (m.factorial:ℂ)).comp_ofReal
  unfold jordanCoeff
  convert d using 1
  cases m with
  | zero => simp [mul_comm]
  | succ l =>
    have hn : ((l+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    have hf : (l.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,mul_one,
      one_mul]
    field_simp

end SpatialRDAttractor.Entry
