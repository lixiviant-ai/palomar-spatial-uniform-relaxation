module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The logarithmic approximation to the indicator of nonzero concentration. -/

@[expose] public section

open Real Filter Topology Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- Normalizing logarithm at the upper edge of the concentration box. -/
noncomputable def logLevel (K δ : ℝ) := log (1 + K / δ)

/-- Concave test attaining 0 at zero and 1 at the positive box edge. -/
noncomputable def logPresence (K δ y : ℝ) := log (1 + y / δ) / logLevel K δ

variable {K δ y : ℝ}

theorem logLevel_pos (hK : 0 < K) (hd : 0 < δ) : 0 < logLevel K δ :=
  log_pos (lt_add_of_pos_right _ (div_pos hK hd))

theorem logPresence_bounds (hK : 0 < K) (hd : 0 < δ) (hy : 0 ≤ y) (hb : y ≤ K) :
    logPresence K δ y ∈ Icc (0:ℝ) 1 := by
  have hl := logLevel_pos hK hd
  have ha : 1 ≤ 1 + y / δ := le_add_of_nonneg_right (div_nonneg hy hd.le)
  refine ⟨div_nonneg (log_nonneg ha) hl.le, (div_le_iff₀ hl).mpr ?_⟩
  rw [one_mul]
  exact log_le_log (zero_lt_one.trans_le ha)
    (add_le_add (le_refl 1) (div_le_div_of_nonneg_right hb hd.le))

private theorem log_arg_pos (hd : 0 < δ) (hy : 0 < y+δ) : 0 < 1 + y / δ := by
  rw [show 1+y/δ = (y+δ)/δ by field_simp; ring]
  exact div_pos hy hd

theorem logPresence_smooth (K : ℝ) (hd : 0 < δ) (hy : 0 < y+δ) :
    ContDiffAt ℝ ∞ (logPresence K δ) y :=
  ((contDiffAt_const.add (contDiffAt_id.div_const δ)).log
    (log_arg_pos hd hy).ne').div_const _

theorem logPresence_hasDerivAt (hK : 0 < K) (hd : 0 < δ) (hy : 0 < y+δ) :
    HasDerivAt (logPresence K δ) (1 / (logLevel K δ * (y+δ))) y := by
  have ha := log_arg_pos hd hy
  have hl := logLevel_pos hK hd
  have ht : HasDerivAt (fun x : ℝ => 1+x/δ) (1/δ) y :=
    ((hasDerivAt_id' y).div_const δ).const_add 1
  convert! (ht.log ha.ne').div_const (logLevel K δ) using 1
  rw [show 1+y/δ = (y+δ)/δ by field_simp; ring]
  field_simp

theorem logPresence_deriv (hK : 0 < K) (hd : 0 < δ) (hy : 0 ≤ y) :
    deriv (logPresence K δ) y = 1 / (logLevel K δ * (y+δ)) :=
  (logPresence_hasDerivAt hK hd (add_pos_of_nonneg_of_pos hy hd)).deriv

theorem logPresence_curvature (hK : 0 < K) (hd : 0 < δ) (hy : 0 ≤ y) :
    -deriv (deriv (logPresence K δ)) y = logLevel K δ * (deriv (logPresence K δ) y)^2 := by
  have ha := add_pos_of_nonneg_of_pos hy hd
  have hl := logLevel_pos hK hd
  have h : HasDerivAt (fun x : ℝ => logLevel K δ * (x+δ)) (logLevel K δ) y := by
    simpa using (((hasDerivAt_id' y).add_const δ).const_mul (logLevel K δ))
  have ht : HasDerivAt (deriv (logPresence K δ))
      (-(logLevel K δ) / (logLevel K δ * (y+δ))^2) y := by
    apply (h.fun_inv (mul_pos hl ha).ne').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show -δ < y by linarith)] with x hx
    rw [(logPresence_hasDerivAt hK hd (show 0 < x+δ by linarith)).deriv, one_div]
  rw [ht.deriv, logPresence_deriv hK hd hy]
  field_simp

theorem logLevel_limit (hK : 0 < K) :
    Tendsto (logLevel K) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun x : ℝ => K/x) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hK
  exact tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun x => le_add_of_nonneg_left zero_le_one) ht)

private theorem logLevel_sub (hK : 0 < K) (hd : 0 < δ) :
    logLevel K δ = log (K+δ) - log δ := by
  unfold logLevel
  rw [show 1+K/δ = (K+δ)/δ by field_simp; ring, log_div (by positivity) hd.ne']

private theorem log_add_shift (hK : 0 < K) :
    Tendsto (fun δ : ℝ => log (K+δ)) (𝓝[>] 0) (𝓝 (log K)) := by
  have ht : Tendsto (fun δ : ℝ => K+δ) (𝓝[>] 0) (𝓝 K) := by
    simpa using (tendsto_const_nhds (x := K)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  exact (continuousAt_log hK.ne').tendsto.comp ht

theorem logLevel_mul_limit (hK : 0 < K) :
    Tendsto (fun δ => δ * logLevel K δ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => δ * log δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using continuous_mul_log.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  have hu : Tendsto (fun δ : ℝ => δ * log (K+δ) - δ * log δ) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.mul (log_add_shift hK)).sub ht
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd
  rw [logLevel_sub hK hd, mul_sub]

theorem logPresence_limit (hK : 0 < K) (hy : 0 ≤ y) :
    Tendsto (fun δ => logPresence K δ y) (𝓝[>] 0) (𝓝 (if 0 < y then 1 else 0)) := by
  rcases hy.eq_or_lt with h|h
  · subst y
    simp [logPresence]
  rw [ite_eq_left h]
  have ht := ((log_add_shift h).sub (log_add_shift hK)).div_atTop (logLevel_limit hK)
  have hh : Tendsto (fun δ => 1 + (log (y+δ) - log (K+δ)) / logLevel K δ)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ht
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd
  have hl := logLevel_pos hK hd
  change 1 + _ = logLevel y δ / logLevel K δ
  rw [eq_div_iff hl.ne', add_mul, one_mul, div_mul_cancel₀ _ hl.ne',
    logLevel_sub hK hd, logLevel_sub h hd]
  ring


/-- The negative increment is controlled by the concentration, so its cost
after testing is bounded independently of the state, including at zero. -/
theorem logPresence_reaction {C P Q : ℝ} (hK : 0 < K) (hd : 0 < δ) (hy : 0 ≤ y)
    (hc : 0 ≤ C) (hq : Q ≤ C*y) :
    P / (logLevel K δ * (y+δ)) - C / logLevel K δ ≤
      deriv (logPresence K δ) y * (P-Q) := by
  rw [logPresence_deriv hK hd hy]
  have hl := logLevel_pos hK hd
  have ha := add_pos_of_nonneg_of_pos hy hd
  field_simp
  linarith only [hq, mul_nonneg hc hd.le]

end SpatialRDAttractor.Entry

