module

public import SpatialRelaxation.PresenceLog
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A diagonal logarithmic approximation for a sequence of growing cutoff boxes. -/

@[expose] public section

open Real Filter Topology

namespace SpatialRDAttractor.Entry

/-- At each index, bracket every observation on the compact interval [1/r,r]
by tests at its two endpoints. The logarithmic level can simultaneously
absorb an arbitrary cost and leave the product of level and shift small. -/
private theorem presence_pick {K C r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/r ∧ r*C ≤ logLevel K δ ∧ r*log K ≤ logLevel K δ ∧
      δ * logLevel K δ ≤ 1/r ∧ 1-1/r ≤ logPresence K δ (1/r) ∧
      logPresence K δ r ≤ 1+1/r := by
  have hi : 0 < 1/r := by positivity
  have hlo := logPresence_limit hK hi.le
  have hhi := logPresence_limit hK hr.le
  rw [ite_eq_left hi] at hlo
  rw [ite_eq_left hr] at hhi
  have pick : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/r ∧ r*C ≤ logLevel K δ ∧
      r*log K ≤ logLevel K δ ∧ δ * logLevel K δ ≤ 1/r ∧
      1-1/r ≤ logPresence K δ (1/r) ∧ logPresence K δ r ≤ 1+1/r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi),
      (logLevel_limit hK).eventually (eventually_ge_atTop (r*C)),
      (logLevel_limit hK).eventually (eventually_ge_atTop (r*log K)),
      (logLevel_mul_limit hK).eventually (gt_mem_nhds hi),
      hlo.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) hi)),
      hhi.eventually (gt_mem_nhds (lt_add_of_pos_right (1:ℝ) hi))] with d hd hb hc hk hm hl hu
    exact ⟨hd,le_of_lt hb,hc,hk,le_of_lt hm,le_of_lt hl,le_of_lt hu⟩
  exact pick.exists

private theorem presence_mono {K δ x y : ℝ} (hk : 0 < K) (hd : 0 < δ)
    (hx : 0 ≤ x) (h : x ≤ y) : logPresence K δ x ≤ logPresence K δ y := by
  exact div_le_div_of_nonneg_right
    (log_le_log (by positivity : 0 < 1 + x/δ)
      (add_le_add_right (div_le_div_of_nonneg_right h hd.le) _)) (logLevel_pos hk hd).le

/-- The same shifts control consumption errors, positivity detection and
convergence at all nonnegative concentrations. Neither the box sizes nor
the costs are required to grow monotonically. -/
theorem presenceDiagonal {K C : ℕ → ℝ} (hK : ∀ j, 1 ≤ K j) (hC : ∀ j, 1 ≤ C j) :
    ∃ δ : ℕ → ℝ, (∀ j : ℕ, 0 < δ j) ∧ (∀ j : ℕ, δ j ≤ 1 / ((j:ℝ)+1)) ∧
      (∀ j : ℕ, ((j:ℝ)+1)*C j ≤ logLevel (K j) (δ j)) ∧
      (∀ j : ℕ, ((j:ℝ)+1)*log (K j) ≤ logLevel (K j) (δ j)) ∧
      (∀ j : ℕ, δ j * logLevel (K j) (δ j) ≤ 1 / ((j:ℝ)+1)) ∧
      ∀ y : ℝ, 0 ≤ y → Tendsto (fun j => logPresence (K j) (δ j) y) atTop
        (𝓝 (if 0 < y then 1 else 0)) := by
  let r := fun j : ℕ => (j:ℝ) + 1
  have hr (j) : 0 < r j := by unfold r; positivity
  have hk (j) := zero_lt_one.trans_le (hK j)
  choose δ hd hb hc hlog hm hl hu using fun j =>
    presence_pick (C := max 1 (C j)) (hk j) (hr j)
  refine ⟨δ,hd,hb,fun j => by simpa only [max_eq_right (hC j)] using hc j,hlog,hm,fun y hy => ?_⟩
  rcases hy.eq_or_lt with h | h
  · subst y
    simp [logPresence]
  rw [ite_eq_left h]
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun j => 1 / r j) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hlow : Tendsto (fun j => 1 - 1 / r j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hi
  have hupp : Tendsto (fun j => 1 + 1 / r j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hi.eventually (gt_mem_nhds h)] with j hj
    exact (hl j).trans (presence_mono (hk j) (hd j) (by have := hr j; positivity) (le_of_lt hj))
  · filter_upwards [ht.eventually (eventually_ge_atTop y)] with j hj
    exact (presence_mono (hk j) (hd j) h.le hj).trans (hu j)

end SpatialRDAttractor.Entry

