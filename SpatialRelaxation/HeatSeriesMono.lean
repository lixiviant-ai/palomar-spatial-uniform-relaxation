module

public import SpatialRelaxation.HeatSeriesIntegral
public import SpatialRelaxation.HeatSeriesTails
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Real MeasureTheory Filter Topology

namespace SpatialRDAttractor.Cycle

variable {l₀ l g t : ℝ}

theorem heatTerm_mono (le : l₀ ≤ l) (ht : 0 ≤ t) (n : ℕ) :
    heatTerm l t n ≤ heatTerm l₀ t n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg le) (sq_nonneg _)) ht)

theorem convTerm_mono (le : l₀ ≤ l) (g : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    convTerm l g t n ≤ convTerm l₀ g t n := by
  have c (a : ℝ) : Continuous (fun s => exp (-g*(t-s)) * heatTerm a s n) := by
    unfold heatTerm
    fun_prop
  rw [← convTerm_integral,← convTerm_integral]
  exact intervalIntegral.integral_mono_on ht ((c l).intervalIntegrable _ _)
    ((c l₀).intervalIntegrable _ _) fun s hs =>
      mul_le_mul_of_nonneg_left (heatTerm_mono le hs.1 _) (exp_pos _).le

theorem heatSum_mono (hl₀ : 0 < l₀) (le : l₀ ≤ l) (ht : 0 < t) :
    heatSum l t ≤ heatSum l₀ t :=
  (heatTerm_summable (hl₀.trans_le le) ht).tsum_le_tsum
    (fun _ => heatTerm_mono le ht.le _) (heatTerm_summable hl₀ ht)

theorem convSum_mono (hl₀ : 0 < l₀) (le : l₀ ≤ l) (hg : 0 < g) (ht : 0 < t) :
    convSum l g t ≤ convSum l₀ g t :=
  (convTerm_summable (hl₀.trans_le le) hg ht.le).tsum_le_tsum
    (fun _ => convTerm_mono le g ht.le _) (convTerm_summable hl₀ hg ht.le)

private theorem heatDecay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => exp (-a*t)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha

theorem heatSum_limit (hl : 0 < l) : Tendsto (heatSum l) atTop (𝓝 0) := by
  have lim := (heatDecay hl).div
    ((heatDecay (show 0 < l*3 by positivity)).const_sub 1) (by norm_num)
  rw [zero_div] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (heatSum_nonneg l)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simpa [neg_mul] using heatSum_tail hl ht 0

theorem convTerm_limit (hl : 0 < l) (hg : 0 < g) (n : ℕ) :
    Tendsto (fun t => convTerm l g t (n+1)) atTop (𝓝 0) := by
  unfold convTerm
  split
  · simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 g hg
  have e := heatDecay (show 0 < l*((↑(n+1):ℝ))^2 by positivity)
  simpa only [heatTerm,neg_mul,sub_zero,zero_div] using
    (e.sub (heatDecay hg)).div_const (g-l*((↑(n+1):ℝ))^2)

/-- A fixed cutoff above resonance separates finitely many decaying
modes from a remainder bounded by one decaying exponential. -/
theorem convSum_limit (hl : 0 < l) (hg : 0 < g) :
    Tendsto (convSum l g) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (g/l)
  have mp : 0 < m := by exact_mod_cast (div_pos hg hl).trans hm
  have gap : g < l*((m:ℝ)+1)^2 := by
    rw [mul_comm,← div_lt_iff₀ hl]
    exact hm.trans_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have finite := tendsto_finsetSum (Finset.range m) fun n _ => convTerm_limit hl hg n
  have lim := finite.add ((heatDecay hg).div_const (m*(l-g/((m:ℝ)+1)^2)))
  rw [Finset.sum_const_zero,zero_div,add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using convSum_nonneg l g ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using convSum_tail hl hg ht mp gap

end SpatialRDAttractor.Cycle
