module

public import SpatialRelaxation.NeumannFormInner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry.Truncation

noncomputable section

def slope (r k x : ℝ) := min (max (r*(x-k)) 0) 1
def primitive (r k x : ℝ) := ∫ y in k..x, slope r k y

theorem cs (r k : ℝ) : Continuous (slope r k) := by unfold slope; fun_prop

theorem dp (r k x : ℝ) : HasDerivAt (primitive r k) (slope r k x) x :=
  intervalIntegral.integral_hasDerivAt_right ((cs r k).intervalIntegrable _ _)
    (cs r k).aestronglyMeasurable.stronglyMeasurableAtFilter (cs r k).continuousAt

theorem smooth (r k : ℝ) : ContDiff ℝ 1 (primitive r k) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (dp r k x).differentiableAt,?_⟩
  rw [show deriv (primitive r k) = slope r k from funext fun x => (dp r k x).deriv]
  exact cs r k

theorem slope_bounds (r k x : ℝ) : slope r k x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem approx {r : ℝ} (hr : 0 < r) (k x : ℝ) :
    |primitive r k x - max (x-k) 0| ≤ 1/r := by
  unfold primitive
  rcases le_total x k with lt|lt
  · have e : EqOn (slope r k) (fun _ => 0) (uIcc k x) := by
      rw [uIcc_comm,uIcc_of_le lt]
      intro y hy
      simp only [slope,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le
        (sub_nonpos.mpr hy.2)),min_eq_left zero_le_one]
    rw [intervalIntegral.integral_congr e,max_eq_right (sub_nonpos.mpr lt)]
    simpa using (one_div_pos.mpr hr).le
  rw [max_eq_left (sub_nonneg.mpr lt)]
  have hi : (∫ y in k..x, slope r k y) ≤ ∫ _ in k..x, (1:ℝ) :=
    intervalIntegral.integral_mono_on lt ((cs r k).intervalIntegrable _ _)
      intervalIntegrable_const (fun y _ => (slope_bounds r k y).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hi
  rw [abs_of_nonpos (sub_nonpos.mpr hi)]
  have nn (y) (hy : k ≤ y) : 0 ≤ ∫ z in k..y, slope r k z :=
    intervalIntegral.integral_nonneg hy (fun z _ => (slope_bounds r k z).1)
  rcases le_total x (k+1/r) with h|h
  · linarith [nn x lt]
  have e : EqOn (slope r k) (fun _ => 1) (uIcc (k+1/r) x) := by
    rw [uIcc_of_le h]
    intro y hy
    apply min_eq_right
    apply le_max_of_le_left
    rw [mul_comm,← div_le_iff₀ hr]
    linarith [hy.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cs r k).intervalIntegrable k (k+1/r)) ((cs r k).intervalIntegrable _ x),
    intervalIntegral.integral_congr e,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  linarith [nn (k+1/r) (le_add_of_nonneg_right (one_div_pos.mpr hr).le)]

theorem slope_limit {r f : ℕ → ℝ} {v : ℝ} (k : ℝ)
    (rt : Tendsto r atTop atTop) (lim : Tendsto (fun j => r j * (f j-v)) atTop (𝓝 0)) :
    Tendsto (fun j => slope (r j) k (f j)) atTop (𝓝 (if k < v then 1 else 0)) := by
  rcases lt_trichotomy k v with h|h|h
  · rw [ite_eq_left h]
    have t := rt.atTop_mul_const (sub_pos.mpr h)
    apply tendsto_const_nhds.congr'
    filter_upwards [t.eventually (eventually_ge_atTop 2),lim.eventually (lt_mem_nhds
      (by norm_num : (-1:ℝ) < 0))] with j hj hj'
    symm
    apply min_eq_right
    apply le_max_of_le_left
    linarith
  · subst v
    simpa only [slope,lt_self_iff_false,ite_false,max_self,min_eq_left zero_le_one] using
      ((lim.max (tendsto_const_nhds (x := (0:ℝ)))).min (tendsto_const_nhds (x := (1:ℝ))))
  · rw [ite_eq_right h.not_gt]
    have t := rt.atTop_mul_const (sub_pos.mpr h)
    apply tendsto_const_nhds.congr'
    filter_upwards [t.eventually (eventually_ge_atTop 2),lim.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1))] with j hj hj'
    have a : r j * (f j - k) ≤ 0 := by linarith
    simp [slope,max_eq_right a]

end

end SpatialRDAttractor.Entry.Truncation
