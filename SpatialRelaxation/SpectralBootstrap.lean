module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SpatialRDAttractor.Bootstrap

open Real Finset

/-- A uniform exponential bound on unit intervals, allowing a polynomial prefactor. -/
def Decays (f : ℕ → ℝ) (a : ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C * (1 + n : ℝ)^k * exp (-a * n)

/-- Unit-interval estimates. E measures initial entropy on a block, Y bounds
the retained projection throughout it. The convolution includes the current
block, so its final term has no exponential discount. -/
structure Blocks (E Y : ℕ → ℝ) (ρ r C : ℝ) (k : ℕ) : Prop where
  entropy : ∀ n, 0 ≤ E n
  mode : ∀ n, 0 ≤ Y n
  constant : 0 ≤ C
  gap : ρ < r
  dissipation : ∀ n, E (n+1) ≤ exp (-2*r) * E n + C * Y n ^ 2
  variation : ∀ n, Y n ≤ C * (1 + n : ℝ)^k *
    (exp (-ρ * n) + ∑ i ∈ range (n+1), exp (-ρ * ((n : ℝ) - i)) * E i)

variable {E Y : ℕ → ℝ} {ρ r C b a : ℝ} {k : ℕ}

private theorem geometric (δ : ℝ) (hδ : δ < 0) (n : ℕ) :
    ∑ i ∈ range n, exp (δ * i) ≤ 1 / (1 - exp δ) := by
  have hd : 0 < 1 - exp δ := sub_pos.mpr (exp_lt_one_iff.mpr hδ)
  apply (le_div_iff₀ hd).mpr
  have he : (∑ i ∈ range n, exp (δ * i)) * (1 - exp δ) = 1 - exp (δ * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih, Nat.cast_succ, mul_add, mul_one, exp_add]
      ring
  rw [he]
  exact sub_le_self _ (exp_pos _).le

/-- Weighted forcing has bounded partial sums once the entropy exponent
strictly exceeds the weight. -/
theorem weighted_sum (h : Decays E b 0) (hab : a < b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∑ i ∈ range n, exp (a * i) * E i ≤ D := by
  obtain ⟨M, hM, hm⟩ := h
  have hd := sub_neg.mpr hab
  refine ⟨M * (1 / (1 - exp (a - b))),
    mul_nonneg hM (one_div_nonneg.mpr (sub_nonneg.mpr (exp_lt_one_iff.mpr hd).le)), ?_⟩
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric _ hd n) hM)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (hm i) (exp_pos _).le).trans ?_
  rw [show (a-b) * (i : ℝ) = a*i + -b*i by ring, exp_add, pow_zero]
  exact le_of_eq (by ring)

theorem Blocks.projection (B : Blocks E Y ρ r C k) (h : Decays E b 0)
    (hab : a < b) (ha : a ≤ ρ) : Decays Y a k := by
  obtain ⟨D, hD, hd⟩ := weighted_sum h hab
  have hC := B.constant
  refine ⟨C * (1 + D), by positivity, fun n => (B.variation n).trans ?_⟩
  have hsum : ∑ i ∈ range (n+1), exp (-ρ * ((n : ℝ) - i)) * E i ≤ exp (-a*n) * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd (n+1)) (exp_pos _).le)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_assoc, ← exp_add]
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    apply mul_le_mul_of_nonneg_right _ (B.entropy i)
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hi')]
  have he : exp (-ρ*n) ≤ exp (-a*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg n))
  refine (mul_le_mul_of_nonneg_left (add_le_add he hsum)
    (show 0 ≤ C * (1 + n : ℝ)^k by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem lower_exponent (h : Decays Y b k) (hab : a < b) : Decays Y a 0 := by
  obtain ⟨M, hM, hm⟩ := h
  have hd := sub_pos.mpr hab
  refine ⟨M * ((k.factorial : ℝ) / (b-a)^k) * exp (b-a), by positivity,
    fun n => (hm n).trans ?_⟩
  have hp := Real.pow_div_factorial_le_exp _
    (show 0 ≤ (b-a) * (1 + n : ℝ) by positivity) k
  rw [mul_pow] at hp
  have hh : (1 + n : ℝ)^k ≤ ((k.factorial : ℝ) / (b-a)^k) *
      exp ((b-a) * (1 + n : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hp
    simpa only [mul_comm] using hp
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hM) (exp_pos _).le).trans ?_
  rw [pow_zero, mul_one, mul_assoc M _ (exp (-b * n)), mul_assoc _ _ (exp (-b * n)),
    ← exp_add, ← mul_assoc M, mul_assoc _ (exp (b-a)) (exp (-a * n)), ← exp_add,
    show (b-a)*(1+(n:ℝ)) + -b*n = b-a + -a*n by ring]

theorem Blocks.transfer (B : Blocks E Y ρ r C k) {l : ℕ}
    (h : Decays Y a l) (ha : a < r) : Decays E (2*a) (2*l) := by
  obtain ⟨M, hM, hm⟩ := h
  have hC := B.constant
  have hg : 0 < exp (-2*a) - exp (-2*r) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  let L := max (E 0) (C * M^2 / (exp (-2*a) - exp (-2*r)))
  have hL : 0 ≤ L := le_trans (B.entropy 0) (le_max_left _ _)
  have hcost : C * M^2 ≤ L * (exp (-2*a) - exp (-2*r)) :=
    (div_le_iff₀ hg).mp (le_max_right _ _)
  refine ⟨L, hL, ?_⟩
  intro n
  induction n with
  | zero => simpa using (show E 0 ≤ L from le_max_left _ _)
  | succ n ih =>
    have hy : Y n ^ 2 ≤ (M * (1+n : ℝ)^l * exp (-a*n))^2 :=
      pow_le_pow_left₀ (B.mode n) (hm n) _
    refine (B.dissipation n).trans ((add_le_add (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
      (mul_le_mul_of_nonneg_left hy hC)).trans ?_)
    rw [Nat.cast_succ]
    have hp : (1+n : ℝ)^(2*l) ≤ (1+((n : ℝ)+1))^(2*l) := by gcongr; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hL)
      (exp_pos _).le)
    rw [show -(2*a)*((n : ℝ)+1) = -2*a + -(2*a)*n by ring, exp_add,
      show -(2*a)*(n : ℝ) = -a*n + -a*n by ring, exp_add, mul_comm 2 l, pow_mul]
    linarith only [mul_le_mul_of_nonneg_right hcost
      (show 0 ≤ ((1+n : ℝ)^l)^2 * exp (-a*n)^2 by positivity)]

theorem Blocks.step (B : Blocks E Y ρ r C k) (h : Decays E b 0)
    (hb : 0 < b) (hle : b ≤ ρ) : Decays E (3/2*b) 0 := by
  have h₁ := B.projection h (show (7/8)*b < b by linarith) (by linarith)
  have h₂ := lower_exponent h₁ (show 3/4*b < 7/8*b by linarith)
  have h₃ := B.transfer h₂ (by linarith [B.gap])
  rw [show (3/2:ℝ)*b = 2*(3/4*b) by ring]
  exact h₃

/-- Finite bootstrap past the slow spectrum followed by the exact polynomial bounds. -/
theorem Blocks.envelope (B : Blocks E Y ρ r C k) (h : Decays E b 0) (hb : 0 < b) :
    (∃ t > ρ, Decays E t 0) ∧ Decays Y ρ k ∧ Decays E (2*ρ) (2*k) := by
  have hs : ∃ t > ρ, Decays E t 0 := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (ρ/b) (show (1:ℝ) < 3/2 by norm_num)
    by_contra hn
    have ht : ∀ n : ℕ, Decays E ((3/2)^n*b) 0 := by
      intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact B.step ih (by positivity) (le_of_not_gt fun hgt => hn ⟨_, hgt, ih⟩)
    exact hn ⟨_, (div_lt_iff₀ hb).mp hN, ht N⟩
  obtain ⟨t, ht, hE⟩ := hs
  have hY := B.projection hE ht le_rfl
  exact ⟨⟨t, ht, hE⟩, hY, B.transfer hY B.gap⟩

end SpatialRDAttractor.Bootstrap

