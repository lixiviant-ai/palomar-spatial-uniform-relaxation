module

public import SpatialRelaxation.HeatSeries
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open Real Set

namespace SpatialRDAttractor.Cycle

/-- A degree-seven Taylor enclosure on a small interval, followed by
an exact power. Only four different arguments are needed. -/
private theorem enclosure (x a b L U : ℝ)
    (hx : |x/256| ≤ 1) (ha : 0 ≤ a)
    (lo : a ≤ (∑ i ∈ Finset.range 8, (x/256)^i / (i.factorial : ℝ)) -
      |x/256|^8 * (9 / (40320 * 8)))
    (hi : (∑ i ∈ Finset.range 8, (x/256)^i / (i.factorial : ℝ)) +
      |x/256|^8 * (9 / (40320 * 8)) ≤ b)
    (pl : L ≤ a^256) (pu : b^256 ≤ U) :
    exp x ∈ Icc L U := by
  have h := Real.exp_bound hx (n := 8) (by decide)
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul] at h
  obtain ⟨l,r⟩ := abs_le.mp h
  have left : a ≤ exp (x/256) := by linarith only [lo,l]
  have right : exp (x/256) ≤ b := by linarith only [hi,r]
  have eq : exp x = exp (x/256)^256 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [eq]
  exact ⟨pl.trans (pow_le_pow_left₀ ha left _),
    (pow_le_pow_left₀ (exp_pos _).le right _).trans pu⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem exp_heat_3450 :
    exp (-1.8906) ∈ Icc (0.15098119293:ℝ) 0.15098119295 := by
  apply enclosure _ 0.9926420470084 0.9926420470085
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem exp_growth_3450 :
    exp (-17.25) ∈ Icc (0.00000003224186737:ℝ) 0.00000003224186738 := by
  apply enclosure _ 0.9348372654392 0.9348372654394
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem exp_rate_3090 :
    exp (-6.18) ∈ Icc (0.00207042785:ℝ) 0.00207042786 := by
  apply enclosure _ 0.9761484292327 0.9761484292328
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem exp_growth_3090 :
    exp (-15.45) ∈ Icc (0.00000019505193:ℝ) 0.00000019505194 := by
  apply enclosure _ 0.9414335026828 0.9414335026829
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

end SpatialRDAttractor.Cycle

