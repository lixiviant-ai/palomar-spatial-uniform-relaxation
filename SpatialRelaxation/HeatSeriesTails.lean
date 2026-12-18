module

public import SpatialRelaxation.HeatSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Real

namespace SpatialRDAttractor.Cycle

variable {l g t : ℝ}

theorem heatTerm_summable (hl : 0 < l) (ht : 0 < t) :
    Summable (fun n : ℕ => heatTerm l t (n+1)) := by
  have small : exp (-l*t) < 1 := exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_neg_of_pos (by positivity))
  refine Summable.of_nonneg_of_le (fun _ => (heatTerm_pos _ _ _).le) ?_
    (summable_geometric_of_lt_one (exp_pos _).le small)
  intro n
  unfold heatTerm
  rw [← Real.exp_nat_mul,exp_le_exp]
  push_cast
  have h : (n:ℝ) ≤ (n+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hl ht).le]

/-- After mode m, each square gap is at least 2m+3. -/
theorem heatSum_tail (hl : 0 < l) (ht : 0 < t) (m : ℕ) :
    heatSum l t ≤ (∑ n ∈ Finset.range m, heatTerm l t (n+1)) +
      exp (-l*((m:ℝ)+1)^2*t) / (1-exp (-l*(2*(m:ℝ)+3)*t)) := by
  let a := exp (-l*((m:ℝ)+1)^2*t)
  let r := exp (-l*(2*(m:ℝ)+3)*t)
  have rp : 0 ≤ r := (exp_pos _).le
  have ru : r < 1 := by
    apply exp_lt_one_iff.mpr
    rw [neg_mul,neg_mul]
    exact neg_neg_of_pos (by positivity)
  have major (n : ℕ) : heatTerm l t (n+m+1) ≤ a*r^n := by
    unfold heatTerm a r
    rw [← Real.exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    have gap : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by cases n <;> nlinarith)
    linarith only [mul_le_mul_of_nonneg_left gap (mul_pos hl ht).le]
  unfold heatSum
  rw [← (heatTerm_summable hl ht).sum_add_tsum_nat_add m]
  refine add_le_add le_rfl ((Summable.tsum_le_tsum major
    ((summable_nat_add_iff m).mpr (heatTerm_summable hl ht))
    ((summable_geometric_of_lt_one rp ru).mul_left a)).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one rp ru,div_eq_mul_inv]

private theorem conv_partial (hg : 0 < g) {m : ℕ} (hm : 0 < m)
    (gap : g < l*((m:ℝ)+1)^2) (k : ℕ) :
    (∑ n ∈ Finset.range k, convTerm l g t (n+m+1)) ≤
      exp (-g*t) / (m*(l-g/((m:ℝ)+1)^2)) := by
  let d := l-g/((m:ℝ)+1)^2
  have dp : 0 < d := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr gap)
  let B := exp (-g*t) / d
  have bp : 0 < B := div_pos (exp_pos _) dp
  let F := fun n : ℕ => B / (n+m:ℝ)
  have term (n : ℕ) : convTerm l g t (n+m+1) ≤ F n - F (n+1) := by
    let x := (n+m:ℝ)
    have xp : 0 < x := by unfold x; positivity
    have x1 : 0 < x+1 := by positivity
    have large : ((m:ℝ)+1)^2 ≤ (x+1)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by unfold x; simp) _
    have cmp := div_le_div_of_nonneg_left hg.le (by positivity) large
    have le : d*(x+1)^2 ≤ l*(x+1)^2-g := by
      have h := (div_le_iff₀ (sq_pos_of_pos x1)).mp cmp
      unfold d
      linarith only [h]
    have lg := (mul_pos dp (sq_pos_of_pos x1)).trans_le le
    have ne : g ≠ l*((↑(n+m+1):ℝ))^2 := by push_cast; exact (sub_pos.mp lg).ne
    rw [convTerm,ite_eq_right ne,← neg_div_neg_eq,neg_sub,neg_sub]
    push_cast
    refine (div_le_div_of_nonneg_right
      (sub_le_self _ (heatTerm_pos _ _ _).le) lg.le).trans ?_
    refine (div_le_div_of_nonneg_left (exp_pos _).le (mul_pos dp (sq_pos_of_pos x1)) le).trans ?_
    rw [← div_div]
    change B / (x+1)^2 ≤ F n - F (n+1)
    have e : F (n+1) = B / (x+1) := by unfold F x; push_cast; ring
    rw [e]
    change B / (x+1)^2 ≤ B / x - B / (x+1)
    field_simp
    linarith
  refine (Finset.sum_le_sum (fun n _ => term n)).trans ?_
  rw [Finset.sum_range_sub']
  refine (sub_le_self _ (show 0 ≤ F k by unfold F; positivity)).trans_eq ?_
  unfold F B d
  rw [Nat.cast_zero,zero_add,div_div,mul_comm _ (m:ℝ)]

theorem convTerm_summable (hl : 0 < l) (hg : 0 < g) (ht : 0 ≤ t) :
    Summable (fun n : ℕ => convTerm l g t (n+1)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (g/l)
  have mp : 0 < m := by exact_mod_cast (div_pos hg hl).trans hm
  have gap : g < l*((m:ℝ)+1)^2 := by
    rw [mul_comm,← div_lt_iff₀ hl]
    exact hm.trans_le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  exact (summable_nat_add_iff m).mp (summable_of_sum_range_le
    (fun _ => convTerm_nonneg _ _ ht _) (conv_partial hg mp gap))

/-- Compare the nonresonant high-frequency tail to the telescoping
series with terms 1/k - 1/(k+1). -/
theorem convSum_tail (hl : 0 < l) (hg : 0 < g) (ht : 0 ≤ t)
    {m : ℕ} (hm : 0 < m) (gap : g < l*((m:ℝ)+1)^2) :
    convSum l g t ≤ (∑ n ∈ Finset.range m, convTerm l g t (n+1)) +
      exp (-g*t) / (m*(l-g/((m:ℝ)+1)^2)) := by
  unfold convSum
  rw [← (convTerm_summable hl hg ht).sum_add_tsum_nat_add m]
  exact add_le_add le_rfl (Real.tsum_le_of_sum_range_le (fun _ => convTerm_nonneg _ _ ht _)
    (conv_partial hg hm gap))

end SpatialRDAttractor.Cycle
