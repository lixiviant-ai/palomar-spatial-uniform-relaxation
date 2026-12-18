module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Real

namespace SpatialRDAttractor.Cycle

noncomputable def heatTerm (l t : ℝ) (n : ℕ) := exp (-l * (n:ℝ)^2 * t)

noncomputable def heatSum (l t : ℝ) := ∑' n : ℕ, heatTerm l t (n+1)

/-- The resonant coefficient is the continuous extension of the divided difference. -/
noncomputable def convTerm (l g t : ℝ) (n : ℕ) :=
  if g = l*(n:ℝ)^2 then t*exp (-g*t) else (heatTerm l t n - exp (-g*t))/(g-l*(n:ℝ)^2)

noncomputable def convSum (l g t : ℝ) := ∑' n : ℕ, convTerm l g t (n+1)

theorem heatTerm_pos (l t : ℝ) (n : ℕ) : 0 < heatTerm l t n := exp_pos _

theorem convTerm_nonneg (l g : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ convTerm l g t n := by
  unfold convTerm heatTerm
  rw [neg_mul l]
  split
  · exact mul_nonneg ht (exp_pos _).le
  rename_i ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h.le) ht))) (sub_nonpos.mpr h.le)
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h.le) ht))) (sub_nonneg.mpr h.le)

theorem heatSum_nonneg (l t : ℝ) : 0 ≤ heatSum l t :=
  tsum_nonneg fun _ => (heatTerm_pos _ _ _).le

theorem convSum_nonneg (l g : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ convSum l g t :=
  tsum_nonneg fun _ => convTerm_nonneg l g ht _

end SpatialRDAttractor.Cycle
