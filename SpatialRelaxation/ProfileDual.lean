module

public import SpatialRelaxation.Entropy
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Positivity

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

private theorem tilt_bound {q x a r u : ℝ} (hq : 0 < q) (hx : 0 ≤ x)
    (ha : |a| ≤ r) (hu : |u| ≤ r) (hr : 2*r ≤ 1) :
    u*(x-q-q*a) ≤ rel q x - a*(x-q) + q*a^2/2 + q*(u^2/2+8*r^3) := by
  have e : |a+u| ≤ 2*r := (abs_add_le _ _).trans (by linarith)
  have h := Real.exp_bound (e.trans hr) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have p := pow_le_pow_left₀ (abs_nonneg _) e 3
  have b : exp (a+u) - 1 ≤ a+u + (a+u)^2/2 + 8*r^3 := by
    linarith only [(abs_le.mp h).2,p,show 0 ≤ |a+u|^3 by positivity]
  linarith only [rel_dual hx hq (a+u),mul_le_mul_of_nonneg_left b hq.le]

/-- Testing at both signs of the additional tilt controls the physical
error directly, even at zero concentration. -/
theorem profile_dual {q x a r u : ℝ} (hq : 0 < q) (hx : 0 ≤ x)
    (ha : |a| ≤ r) (up : 0 ≤ u) (hu : u ≤ r) (hr : 2*r ≤ 1) :
    u*|x-q-q*a| ≤ rel q x - a*(x-q) + q*a^2/2 + q*(u^2/2+8*r^3) := by
  rcases le_total 0 (x-q-q*a) with h|h
  · rw [abs_of_nonneg h]
    exact tilt_bound hq hx ha ((abs_of_nonneg up).le.trans hu) hr
  rw [abs_of_nonpos h,← neg_mul_eq_mul_neg]
  have m := tilt_bound hq hx ha (show |-u| ≤ r by rwa [abs_neg,abs_of_nonneg up]) hr
  rwa [neg_sq,neg_mul] at m

end SpatialRDAttractor.Entry

