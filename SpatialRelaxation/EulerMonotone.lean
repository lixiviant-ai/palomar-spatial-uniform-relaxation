module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace SpatialRDAttractor.Entry

/-- Discrete Jordan decomposition for the forward Euler interpolation.
The natural floor also fixes a bounded extension to negative times. -/
theorem euler_monotone (x : ℕ → ℝ) {τ B K H : ℝ}
    (tp : 0 < τ) (tu : τ ≤ 1) (kp : 0 ≤ K) (bx : ∀ j, |x j| ≤ B)
    (var : ∀ k : ℕ, (∑ j ∈ Finset.range k, |x j-x (j+1)|) ≤ K*((k:ℝ)*τ + H)) :
    ∃ a b : ℝ → ℝ, Monotone a ∧ Monotone b ∧
      (∀ t, x (⌊t/τ⌋₊+1) = a t - b t) ∧
      (∀ t, |a t| ≤ B + K*(|t|+1+H)) ∧ ∀ t, |b t| ≤ B + K*(|t|+1+H) := by
  let V := fun k => ∑ j ∈ Finset.range k, |x j-x (j+1)|
  let k := fun t : ℝ => ⌊t/τ⌋₊+1
  have mk : Monotone k := fun _ _ h =>
    Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right h tp.le))
  have mv : Monotone V := by
    refine monotone_nat_of_le_succ fun j => ?_
    unfold V
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have ma : Monotone (fun j => x j + V j) := by
    refine monotone_nat_of_le_succ fun j => ?_
    unfold V
    rw [Finset.sum_range_succ]
    linarith only [le_abs_self (x j - x (j+1))]
  have vb (t : ℝ) : |V (k t)| ≤ K*(|t|+1+H) := by
    have vn : 0 ≤ V (k t) := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [abs_of_nonneg vn]
    refine (var _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) kp)
    have h : (⌊t/τ⌋₊ : ℝ) ≤ |t|/τ :=
      le_trans (Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right
        (le_abs_self t) tp.le))) (Nat.floor_le (div_nonneg (abs_nonneg _) tp.le))
    unfold k
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ tp).mp h) tu
  refine ⟨fun t => x (k t)+V (k t),fun t => V (k t),ma.comp mk,mv.comp mk,
    fun _ => (add_sub_cancel_right _ _).symm,?_,?_⟩
  · exact fun t => (abs_add_le _ _).trans (add_le_add (bx _) (vb t))
  exact fun t => (vb t).trans (le_add_of_nonneg_left ((abs_nonneg _).trans (bx 0)))

end SpatialRDAttractor.Entry

