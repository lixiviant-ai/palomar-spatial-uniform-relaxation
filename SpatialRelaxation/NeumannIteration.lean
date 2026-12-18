module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Finite-level extinction in the spatial small-set iteration. -/

@[expose] public section

open Filter Topology

namespace SpatialRDAttractor.Entry

private theorem iteration_step (n : ℕ) {C μ δ K a j k X : ℝ}
    (hc : 0 < C) (hm : 0 ≤ μ) (hp : 0 < δ) (kp : 0 < K) (ha : 1 ≤ a)
    (gap : k-j = K/(4*a)) (cap : k ≤ K)
    (xp : 0 ≤ X) (small : X ≤ 1 / (a^n*a)^2)
    (first : 10*C*μ*δ^2*(2^n*2)^2 ≤ 1)
    (second : 32*C*(2^n*2)^2 ≤ (δ^n)^2*K^2) :
    C * ((δ/a)^2 * (μ*((1+k/(k-j))*X)) + (((δ/a)^n)⁻¹)^2 * (X/(k-j))^2) ≤
      1 / (((2*a)^n*(2*a))^2) := by
  have ap : 0 < a := lt_of_lt_of_le one_pos ha
  let R := (a^n*a)^2
  let Q : ℝ := (2^n*2)^2
  have rp : 0 < R := by unfold R; positivity
  have qp : 0 < Q := by unfold Q; positivity
  have gp : 0 < k-j := gap.symm ▸ div_pos kp (by positivity)
  have ratio : 1 + k/(k-j) ≤ 5*a := by
    have e : k/(k-j) ≤ 4*a := by
      rw [div_le_iff₀ gp,gap,mul_div_cancel₀ _ (by positivity : 4*a ≠ 0)]
      exact cap
    linarith
  have f : (δ/a)^2 * (μ*((1+k/(k-j))*X)) ≤ 5*μ*δ^2/R := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul ratio small xp (by positivity)) hm) (sq_nonneg _)).trans ?_
    change (δ/a)^2 * (μ*(5*a*(1/R))) ≤ _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ μ * δ^2 by positivity)]
  have s : (((δ/a)^n)⁻¹)^2 * (X/(k-j))^2 ≤ 16/((δ^n)^2*K^2*R) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg xp gp.le)
      (div_le_div_of_nonneg_right small gp.le) 2) (sq_nonneg _)).trans ?_
    rw [gap]
    unfold R
    rw [div_pow]
    apply le_of_eq
    field_simp
    ring
  have one : C * (5*μ*δ^2/R) ≤ 1/(Q*R)/2 := by
    change 10*C*μ*δ^2*Q ≤ 1 at first
    field_simp
    linarith only [first]
  have two : C * (16/((δ^n)^2*K^2*R)) ≤ 1/(Q*R)/2 := by
    change 32*C*Q ≤ _ at second
    field_simp
    linarith only [second]
  rw [mul_add,show ((2*a)^n*(2*a))^2 = Q*R by unfold Q R; rw [mul_pow]; ring]
  linarith only [one,two,mul_le_mul_of_nonneg_left f hc.le,mul_le_mul_of_nonneg_left s hc.le]

/-- At step i, take a = 2^i and j = K − K/(2a). The loss from the
shrinking level gap is balanced by the target 1/(a^n a)^2. -/
theorem neumann_iteration (n : ℕ) {C μ : ℝ} (hc : 0 < C) (hm : 0 ≤ μ) (A : ℝ → ℝ)
    (nn : ∀ k, 0 ≤ A k) (ub : ∀ k, 0 ≤ k → A k ≤ 1) (anti : Antitone A)
    (step : ∀ j k : ℝ, 0 ≤ j → j < k → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      A k ≤ C * (t^2 * (μ * ((1+k/(k-j))*A j)) + ((t^n)⁻¹)^2 * (A j / (k-j))^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ A K = 0 := by
  let Q : ℝ := (2^n*2)^2
  have qp : 0 < Q := by unfold Q; positivity
  let δ := min (1/2) (1/(10*C*(μ+1)*Q))
  have dp : 0 < δ := by unfold δ; positivity
  have db : δ ≤ 1/2 := min_le_left _ _
  have first : 10*C*μ*δ^2*Q ≤ 1 := by
    have e := (le_div_iff₀ (by positivity : 0 < 10*C*(μ+1)*Q)).mp
      (show δ ≤ 1/(10*C*(μ+1)*Q) from min_le_right _ _)
    have m := mul_le_mul_of_nonneg_left (show δ^2 ≤ δ by nlinarith)
      (show 0 ≤ 10*C*μ*Q by positivity)
    linarith only [m,e,show 0 ≤ C*Q*δ by positivity]
  let K := max 1 (32*C*Q/(δ^n)^2)
  have kp : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have second : 32*C*Q ≤ (δ^n)^2*K^2 := by
    have e := (div_le_iff₀ (by positivity : 0 < (δ^n)^2)).mp
      (show 32*C*Q/(δ^n)^2 ≤ K from le_max_right _ _)
    rw [mul_comm ((δ^n)^2)]
    exact e.trans (mul_le_mul_of_nonneg_right
      (show K ≤ K^2 by nlinarith [show 1 ≤ K from le_max_left _ _]) (sq_nonneg _))
  let j := fun a : ℝ => K-K/(2*a)
  have small (i : ℕ) : A (j (2^i)) ≤ 1 / (((2:ℝ)^i)^n*2^i)^2 := by
    induction i with
    | zero =>
      simpa [j] using ub (K-K/2) (by linarith)
    | succ i ih =>
      rw [pow_succ']
      let a := (2:ℝ)^i
      have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
      have ap : 0 < a := lt_of_lt_of_le one_pos ha
      have jp : 0 ≤ j a := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*a)).mpr
        (by nlinarith))
      have gap : j (2*a) - j a = K/(4*a) := by
        unfold j
        field_simp
        ring
      have gt : j a < j (2*a) := sub_pos.mp (by rw [gap]; positivity)
      have cap : j (2*a) ≤ K := sub_le_self _ (by positivity)
      exact (step _ _ jp gt (δ/a) (by positivity) ((div_le_self dp.le ha).trans db)).trans
        (iteration_step n hc hm dp kp ha gap cap (nn _) ih first second)
  refine ⟨K,kp.le,le_antisymm ?_ (nn _)⟩
  have lim : Tendsto (fun i : ℕ => 1 / (((2:ℝ)^i)^n*2^i)^2) atTop (𝓝 0) := by
    have b : Tendsto (fun i : ℕ => (2:ℝ)^i) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    refine tendsto_inv_atTop_zero.comp ?_ |>.congr (fun i => (one_div _).symm)
    refine tendsto_atTop_mono (f := fun i : ℕ => (2:ℝ)^i) ?_ b
    intro i
    have h : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
    have g := one_le_pow₀ (n := n) h
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℝ)^i) g).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le g h) (by decide : 2 ≠ 0))
  exact ge_of_tendsto lim (Eventually.of_forall fun i =>
    (anti (show j (2^i) ≤ K from sub_le_self _ (by positivity))).trans (small i))

end SpatialRDAttractor.Entry

