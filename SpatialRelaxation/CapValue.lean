module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The normalized outer barrier for every positive real cap. The logarithmic
formula is adapted from the Apache-2.0 companion Spatial.Part08. -/

@[expose] public section

open Real Filter Topology Set
namespace SpatialRDAttractor.Entry

noncomputable def capValue (δ x : ℝ) :=
  -(log δ - 2 * log (√x + √(x+δ))) / (1+|log δ|)

variable {δ x y : ℝ}

theorem capValue_zero (hd : 0 < δ) : capValue δ 0 = 0 := by
  unfold capValue
  rw [sqrt_zero,zero_add,zero_add,log_sqrt hd.le]
  ring

theorem capValue_pos (hd : 0 < δ) (hx : 0 < x) : 0 < capValue δ x := by
  have l := log_lt_log (sqrt_pos.mpr hd)
    ((sqrt_le_sqrt (le_add_of_nonneg_left hx.le)).trans_lt
      (lt_add_of_pos_left _ (sqrt_pos.mpr hx)))
  rw [log_sqrt hd.le] at l
  exact div_pos (by linarith only [l]) (by positivity)

theorem capValue_mono (hd : 0 < δ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    capValue δ x ≤ capValue δ y := by
  have l := log_le_log (show 0 < √x + √(x+δ) by positivity)
    (add_le_add (sqrt_le_sqrt hxy) (sqrt_le_sqrt (add_le_add hxy (le_refl δ))))
  exact div_le_div_of_nonneg_right (by linarith only [l]) (by positivity)

theorem capValue_nonneg (hd : 0 < δ) (hx : 0 ≤ x) : 0 ≤ capValue δ x :=
  (capValue_zero hd).symm.le.trans (capValue_mono hd le_rfl hx)

theorem capValue_bound (hd : 0 < δ) (hu : δ ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |capValue δ x| ≤ 5 := by
  have up := log_le_sub_one_of_pos (show 0 < √x + √(x+δ) by positivity)
  have a : √(x+δ) ≤ 2 := by nlinarith [sq_sqrt (show 0 ≤ x+δ by positivity)]
  have b : √x ≤ 1 := by nlinarith [sq_sqrt hx]
  rw [abs_of_nonneg (capValue_nonneg hd hx),capValue,div_le_iff₀ (by positivity)]
  linarith only [up,a,b,neg_le_abs (log δ),abs_nonneg (log δ)]

theorem capValue_continuousOn (hd : 0 < δ) : ContinuousOn (capValue δ) (Ici 0) := by
  intro x hx
  have hx' : 0 ≤ x := hx
  exact ((continuousWithinAt_const.sub (continuousWithinAt_const.mul
    ((continuousWithinAt_id.sqrt.add (continuousWithinAt_id.add continuousWithinAt_const).sqrt).log
      (by change √x + √(x+δ) ≠ 0; positivity)))).neg).div_const _

theorem cap_normalizer_top : Tendsto (fun δ : ℝ => 1+|log δ|) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-b))] with δ h
  linarith only [h,neg_le_abs (log δ)]

theorem capValue_limit (hx : 0 < x) :
    Tendsto (fun δ => capValue δ x) (𝓝[>] 0) (𝓝 1) := by
  have z : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l := ((tendsto_const_nhds (x := √x)).add (z.const_add x).sqrt).log (by positivity)
  have t := ((l.const_mul 2).sub_const 1).div_atTop cap_normalizer_top
  have u := t.const_add 1
  rw [add_zero] at u
  refine u.congr' ?_
  filter_upwards [self_mem_nhdsWithin, z.eventually (gt_mem_nhds zero_lt_one)] with δ hd hu
  change 1 + (2*log (√x + √(x+δ)) - 1) / (1+|log δ|) = capValue δ x
  have p : 0 < 1 + |log δ| := by positivity
  rw [capValue,eq_div_iff p.ne', add_mul, one_mul, div_mul_cancel₀ _ p.ne',
    abs_of_nonpos (log_nonpos (le_of_lt hd) (le_of_lt hu))]
  ring

end SpatialRDAttractor.Entry
