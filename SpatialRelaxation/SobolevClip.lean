module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Smooth scalar tests recovering the gradient on the zero level set. -/

@[expose] public section

open Real Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- A uniformly bounded primitive whose derivative concentrates at zero. -/
noncomputable def zeroClip (j : ℕ) (x : ℝ) := arctan (((j:ℝ)+1)*x) / ((j:ℝ)+1)

theorem zeroClip_smooth (j : ℕ) : ContDiff ℝ 1 (zeroClip j) :=
  (contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _

private theorem zeroClip_estimate (j : ℕ) (x : ℝ) :
    |zeroClip j x| ≤ 2 / ((j:ℝ)+1) := by
  unfold zeroClip
  rw [abs_div, abs_of_pos (show 0 < (j:ℝ)+1 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [pi_le_four, arctan_lt_pi_div_two (((j:ℝ)+1)*x),
    neg_pi_div_two_lt_arctan (((j:ℝ)+1)*x)]

theorem zeroClip_bound (j : ℕ) (x : ℝ) : |zeroClip j x| ≤ 2 := by
  refine (zeroClip_estimate j x).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem zeroClip_limit (x : ℝ) : Tendsto (fun j => zeroClip j x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht.const_div_atTop 2)
    (fun _ => abs_nonneg _) (fun j => zeroClip_estimate j x)

theorem zeroClip_deriv (j : ℕ) (x : ℝ) :
    deriv (zeroClip j) x = 1 / (1 + (((j:ℝ)+1)*x)^2) := by
  have hd : HasDerivAt (fun y : ℝ => ((j:ℝ)+1)*y) ((j:ℝ)+1) x := by
    simpa using (hasDerivAt_id' x).const_mul ((j:ℝ)+1)
  have hp : 0 < (j:ℝ)+1 := by positivity
  exact (hd.arctan.div_const ((j:ℝ)+1)).deriv.trans (mul_div_cancel_right₀ _ hp.ne')

theorem zeroClip_slope (j : ℕ) (x : ℝ) : |deriv (zeroClip j) x| ≤ 1 := by
  rw [zeroClip_deriv, abs_of_pos (by positivity), div_le_iff₀ (by positivity), one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem zeroClip_slope_limit (x : ℝ) :
    Tendsto (fun j => deriv (zeroClip j) x) atTop (𝓝 (if x = 0 then 1 else 0)) := by
  simp only [zeroClip_deriv]
  by_cases hx : x = 0
  · subst x
    simp
  rw [ite_eq_right hx]
  have ht : Tendsto (fun j : ℕ => 1 + (((j:ℝ)+1)*x)^2) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (sq_pos_of_ne_zero hx))
    intro j
    rw [mul_pow]
    have hj : (j:ℝ) ≤ ((j:ℝ)+1)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j:ℝ)]
    exact (mul_le_mul_of_nonneg_right hj (sq_nonneg x)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact ht.const_div_atTop 1

end SpatialRDAttractor.Entry

