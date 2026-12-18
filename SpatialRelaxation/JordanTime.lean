module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Real
namespace SpatialRDAttractor.Entry

/-- Translate all exceptional sets before choosing the integer part
of the time elapsed since T+1. No regularity of H is needed. -/
theorem grid_to_time {H : ℝ → ℝ} {T L r : ℝ} {k : ℕ}
    (tp : 0 ≤ T) (lp : 0 ≤ L) (rp : 0 ≤ r)
    (h : ∀ᵐ a : ℝ, T < a → ∀ m : ℕ, H (a+m) ≤ L*(1+m:ℝ)^k*Real.exp (-r*m)) :
    ∀ᵐ t : ℝ, T+1 ≤ t → H t ≤ (L*Real.exp (r*(T+2)))*(1+t)^k*Real.exp (-r*t) := by
  filter_upwards [ae_all_iff.mpr (fun m : ℕ =>
    (measurePreserving_add_right volume (-(m:ℝ))).quasiMeasurePreserving.ae h)] with t ht tt
  let m := ⌊t-(T+1)⌋₊
  have lo : (m:ℝ) ≤ t-(T+1) := Nat.floor_le (sub_nonneg.mpr tt)
  have hi : t-(T+1) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have b := ht m (show T < t + -(m:ℝ) by linarith) m
  rw [neg_add_cancel_right] at b
  have p : (1+(m:ℝ))^k ≤ (1+t)^k :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have e : exp (-r*(m:ℝ)) ≤ exp (r*(T+2)) * exp (-r*t) := by
    rw [← exp_add,exp_le_exp]
    nlinarith only [mul_nonneg rp (show 0 ≤ T+2+(m:ℝ)-t by linarith)]
  refine b.trans ((mul_le_mul (mul_le_mul_of_nonneg_left p lp) e (exp_pos _).le
    (mul_nonneg lp ((by positivity : 0 ≤ (1+(m:ℝ))^k).trans p))).trans_eq ?_)
  ring

end SpatialRDAttractor.Entry
