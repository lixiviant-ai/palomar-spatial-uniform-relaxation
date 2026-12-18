module

public import SpatialRelaxation.NeumannFormEnergy
public import Mathlib.MeasureTheory.Function.LpOrder

@[expose] public section
open MeasureTheory Filter
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {v : X → ℝ}

noncomputable def excessSq (ν : Measure X) (v : X → ℝ) (k : ℝ) :=
  ∫ x, max (v x-k) 0 ^ 2 ∂ν

theorem excess_mem (hv : MemLp v 2 ν) (k : ℝ) :
    MemLp (fun x => max (v x-k) 0) 2 ν :=
  (hv.sub (memLp_const k)).sup (memLp_const 0)

theorem excess_anti (hv : MemLp v 2 ν) : Antitone (excessSq ν v) := by
  intro j k h
  refine integral_mono (excess_mem hv k).integrable_sq (excess_mem hv j).integrable_sq ?_
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left h _) le_rfl) 2

theorem excess_le (hv : MemLp v 2 ν) (k : ℝ) (hk : 0 ≤ k) :
    excessSq ν v k ≤ ∫ x, v x^2 ∂ν := by
  refine integral_mono (excess_mem hv k).integrable_sq hv.integrable_sq ?_
  intro x
  change max (v x-k) 0 ^ 2 ≤ v x^2
  rw [← sq_abs (v x)]
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)) 2

theorem excess_zero (hv : MemLp v 2 ν) {k : ℝ} (h : excessSq ν v k = 0) :
    ∀ᵐ x ∂ν, v x ≤ k := by
  have z := (integral_eq_zero_iff_of_nonneg (f := fun x => max (v x-k) 0 ^ 2)
    (fun _ => sq_nonneg _) (excess_mem hv k).integrable_sq).mp h
  filter_upwards [z] with x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (sq_eq_zero_iff.mp hx).le)

theorem excess_step (hv : MemLp v 2 ν) {j k : ℝ} (hj : 0 ≤ j) (h : j < k) :
    (∫ x, |max (v x-k) 0| ∂ν) ≤ excessSq ν v j / (k-j) ∧
    (∫ x, v x * max (v x-k) 0 ∂ν) ≤ (1+k/(k-j))*excessSq ν v j := by
  have d := sub_pos.mpr h
  have a (x) : max (v x-k) 0 * (k-j) ≤ max (v x-j) 0 ^ 2 := by
    by_cases p : k ≤ v x
    · rw [max_eq_left (sub_nonneg.mpr p), max_eq_left (sub_nonneg.mpr (h.le.trans p))]
      nlinarith [sq_nonneg (v x-k),mul_nonneg (sub_nonneg.mpr p) d.le]
    rw [max_eq_right (sub_nonpos.mpr (not_le.mp p).le),zero_mul]
    exact sq_nonneg _
  have m := excess_mem hv k
  constructor
  · rw [le_div_iff₀ d,← integral_mul_const]
    refine integral_mono (((m.integrable (by norm_num)).abs).mul_const _) (excess_mem hv j).integrable_sq ?_
    intro x
    change |max (v x-k) 0| * (k-j) ≤ _
    rw [abs_of_nonneg (le_max_right _ _)]
    exact a x
  unfold excessSq
  rw [← integral_const_mul]
  refine integral_mono (hv.integrable_mul m) ((excess_mem hv j).integrable_sq.const_mul _) ?_
  intro x
  change v x * max (v x-k) 0 ≤ (1+k/(k-j)) * max (v x-j) 0 ^ 2
  have kp := hj.trans h.le
  have aux := mul_le_mul_of_nonneg_left ((le_div_iff₀ d).mpr (a x)) kp
  have e := pow_le_pow_left₀ (le_max_right (v x-k) 0)
    (max_le_max (sub_le_sub_left h.le (v x)) le_rfl) 2
  have r : v x * max (v x-k) 0 = max (v x-k) 0 ^ 2 + k * max (v x-k) 0 := by
    rcases le_total k (v x) with p|p
    · rw [max_eq_left (sub_nonneg.mpr p)];ring
    rw [max_eq_right (sub_nonpos.mpr p)];ring
  rw [r,add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
  exact add_le_add e aux

end SpatialRDAttractor.Entry

