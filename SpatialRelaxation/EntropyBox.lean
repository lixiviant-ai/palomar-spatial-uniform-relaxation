module

public import SpatialRelaxation.Entropy
public import Mathlib.Tactic.FieldSimp

/-! Uniform entropy sublevel bounds for the shifted cutoff of Section 2.2. -/

@[expose] public section

open Real

namespace SpatialRDAttractor

/-- The small-concentration branch is bounded uniformly down to zero.
Exponentiating half the negative logarithm pays for two powers of it. -/
theorem small_log_square {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (h : log (x/r) ≤ 0) :
    x * log (x/r)^2 ≤ 4*r := by
  let a := -log (x/r) / 2
  have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr h) (by norm_num)
  have he : a ≤ exp a := by linarith [Real.add_one_le_exp a]
  have hd : exp a ^ 2 = r / x := by
    rw [sq, ← exp_add, show a + a = -log (x/r) by unfold a; ring,
      exp_neg, exp_log (div_pos hx hr), inv_div]
  have hs := pow_le_pow_left₀ ha he 2
  rw [hd, le_div_iff₀ hx] at hs
  calc
    _ = 4 * (a^2*x) := by unfold a; ring
    _ ≤ 4*r := by gcongr

/-- A common coefficient for the mass and squared-log estimates of one species. -/
noncomputable def boxCoeff (r : ℝ) :=
  (2+r) + 4*r + (2+r) * (1+(2+r)/r)^2

theorem boxCoeff_pos {r : ℝ} (hr : 0 < r) : 0 < boxCoeff r := by
  unfold boxCoeff
  positivity

/-- Taking the dual variable equal to log H yields the correct scale for
the entire shifted mass without a split at the square root of H. -/
theorem rel_box {r x H : ℝ} (hr : 0 < r) (hx : 0 < x) (hh : exp 1 ≤ H)
    (he : rel r x ≤ 2*H) :
    x ≤ (2+r)*H / log H ∧ x * log (x/r)^2 ≤ boxCoeff r * H * log H := by
  have hH : 0 < H := lt_of_lt_of_le (exp_pos _) hh
  have hl : 1 ≤ log H := by simpa using log_le_log (exp_pos _) hh
  have hp : 0 < log H := lt_of_lt_of_le zero_lt_one hl
  have hm : x ≤ (2+r)*H / log H := by
    rw [le_div_iff₀ hp]
    have hd := rel_dual hx.le hr (log H)
    rw [exp_log hH] at hd
    linarith
  refine ⟨hm,?_⟩
  rcases le_total (log (x/r)) 0 with hn | hn
  · have hb : 4*r ≤ boxCoeff r := by
      unfold boxCoeff
      linarith [show 0 ≤ (2+r) * (1+(2+r)/r)^2 by positivity]
    have hc := boxCoeff_pos hr
    have h1 : 1 ≤ H := le_trans (one_le_exp_iff.mpr zero_le_one) hh
    calc
      _ ≤ 4*r := small_log_square hx hr hn
      _ = 4*r*1*1 := by ring
      _ ≤ boxCoeff r*H*log H := by gcongr
  · have hxH : x ≤ (2+r)*H := hm.trans (div_le_self (by positivity) hl)
    have hlx : log (x/r) ≤ (1+(2+r)/r) * log H := by
      calc
        _ ≤ log (((2+r)/r)*H) := log_le_log (by positivity)
          (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hxH hr.le)
        _ = log ((2+r)/r) + log H := log_mul (by positivity) hH.ne'
        _ ≤ (2+r)/r * log H + log H := by
          have ha := log_le_sub_one_of_pos (show 0 < (2+r)/r by positivity)
          have hb := mul_le_mul_of_nonneg_left hl (show 0 ≤ (2+r)/r by positivity)
          linarith
        _ = _ := by ring
    have hb : (2+r) * (1+(2+r)/r)^2 ≤ boxCoeff r := by unfold boxCoeff; linarith
    calc
      _ ≤ (2+r)*H / log H * ((1+(2+r)/r)*log H)^2 := by gcongr
      _ = (2+r) * (1+(2+r)/r)^2 * H * log H := by field_simp
      _ ≤ boxCoeff r * H * log H := by gcongr

/-- Both inequalities in (2.4) with a single constant depending only on the
reference vector. They hold for every positive shift and H at least exp(1). -/
theorem shifted_entropy_box {S : Type*} [Fintype S] {r u : S → ℝ} {ε H : ℝ}
    (hr : ∀ i, 0 < r i) (hu : ∀ i, 0 ≤ u i) (hε : 0 < ε) (hh : exp 1 ≤ H)
    (he : entropy r (fun i => u i + ε) ≤ 2*H) :
    let C := 1 + ∑ i, boxCoeff (r i)
    (∑ i, u i) ≤ C * H / log H ∧
    (∑ i, u i * log ((u i + ε)/r i)^2) ≤ C * H * log H := by
  have hH : 0 < H := lt_of_lt_of_le (exp_pos _) hh
  have hl : 1 ≤ log H := by simpa using log_le_log (exp_pos _) hh
  have hp : 0 < log H := lt_of_lt_of_le zero_lt_one hl
  have hx (i) := add_pos_of_nonneg_of_pos (hu i) hε
  have hbox (i) := rel_box (hr i) (hx i) hh (le_trans
    (Finset.single_le_sum (f := fun j => rel (r j) (u j + ε))
      (fun j _ => rel_nonneg (hx j).le (hr j)) (Finset.mem_univ i)) he)
  have hC : (∑ i, boxCoeff (r i)) ≤ 1 + ∑ i, boxCoeff (r i) := le_add_of_nonneg_left zero_le_one
  constructor
  · calc
      _ ≤ ∑ i, boxCoeff (r i) * H / log H := by
        apply Finset.sum_le_sum
        intro i _
        have hb : 2+r i ≤ boxCoeff (r i) := by
          unfold boxCoeff
          have hi := hr i
          linarith [show 0 ≤ (2+r i)*(1+(2+r i)/r i)^2 by positivity]
        exact (le_add_of_nonneg_right hε.le).trans ((hbox i).1.trans (by gcongr))
      _ = (∑ i, boxCoeff (r i)) * H / log H := by simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ∑ i, boxCoeff (r i) * H * log H := by
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le)
          (sq_nonneg _)).trans (hbox i).2
      _ = (∑ i, boxCoeff (r i)) * H * log H := by rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ _ := by gcongr

end SpatialRDAttractor

