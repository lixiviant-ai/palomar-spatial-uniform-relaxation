module

public import SpatialRelaxation.Seed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-! Quantitative obstruction to uniform attraction from a poorly seeded siphon. -/

@[expose] public section

open Real Set
namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

/-- A source containing species j yields a factor of its concentration.
The remaining factors are bounded using the same box at every state. -/
theorem monomial_factor_bound (a : S → ℕ) (j : S) (ha : 0 < a j)
    {B : ℝ} (hb : 1 ≤ B) {u : S → ℝ} (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i ≤ B) :
    monomial u a ≤ u j * monomial (fun _ => B) a := by
  classical
  unfold monomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => B ^ a i) (Finset.mem_univ j),
    ← mul_assoc]
  have h : u j ^ a j ≤ u j * B ^ a j := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [hn, pow_succ, mul_comm (u j ^ n)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (hu j) (hub j) n).trans
        (pow_le_pow_right₀ hb (Nat.le_succ n))) (hu j)
  exact mul_le_mul h (Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hu i) _)
    (fun i _ => pow_le_pow_left₀ (hu i) (hub i) _))
    (Finset.prod_nonneg fun i _ => pow_nonneg (hu i) _)
    ((pow_nonneg (hu j) _).trans h)

/-- Sum of maximal production coefficients in the box of side B. -/
noncomputable def gain (Z : Finset S) (B : ℝ) : ℝ :=
  ∑ i ∈ Z, ∑ e, N.flux (fun _ => B) e * (N.dst e i : ℝ)

/-- Each positive contribution to the derivative of the siphon mass consumes
at least one species of the siphon. No positive conservation law is needed. -/
theorem siphon_slope {Z : Finset S} (hz : N.Siphon Z)
    {B : ℝ} (hb : 1 ≤ B) {u : S → ℝ} (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i ≤ B) :
    ∑ i ∈ Z, N.field u i ≤ N.gain Z B * ∑ j ∈ Z, u j := by
  unfold field gain
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun e _ => ?_
  have hf : 0 ≤ N.flux u e := mul_nonneg (N.positive e).le
    (Finset.prod_nonneg fun j _ => pow_nonneg (hu j) _)
  refine (mul_le_mul_of_nonneg_left
    (sub_le_self (N.dst e i : ℝ) (Nat.cast_nonneg (N.src e i))) hf).trans ?_
  by_cases hd : N.dst e i = 0
  · simp [hd]
  obtain ⟨j,hj,hj'⟩ := hz.2 e ⟨i,hi,Nat.pos_of_ne_zero hd⟩
  have h := mul_le_mul_of_nonneg_left
    (monomial_factor_bound _ j hj' hb hu hub) (N.positive e).le
  rw [mul_left_comm] at h
  have hp : 0 ≤ N.flux (fun _ => B) e := mul_nonneg (N.positive e).le
    (Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hb) _)
  have h' : N.flux u e ≤ (∑ j ∈ Z, u j) * N.flux (fun _ => B) e :=
    h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun j _ => hu j) hj) hp)
  rw [mul_comm (N.flux (fun _ => B) e * _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _)

/-- The integrating factor gives a bound valid also for zero initial mass. -/
theorem siphon_growth {Z : Finset S} (hz : N.Siphon Z) {B : ℝ} (hb : 1 ≤ B)
    (u : ℝ → S → ℝ) {T : ℝ} (ht : 0 ≤ T)
    (box : ∀ t ∈ Icc 0 T, ∀ i, u t i ∈ Icc 0 B)
    (ode : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => u s i) (N.field (u t) i) t) :
    ∑ j ∈ Z, u T j ≤ (∑ j ∈ Z, u 0 j) * exp (N.gain Z B * T) := by
  let C := N.gain Z B
  let x := fun t => ∑ j ∈ Z, u t j
  let f := fun t => x t * exp (-(C*t))
  have der (t) (h : t ∈ Icc 0 T) :
      HasDerivAt f ((∑ j ∈ Z, N.field (u t) j) * exp (-(C*t)) +
        x t * (exp (-(C*t)) * (-C))) t := by
    have dx : HasDerivAt x (∑ j ∈ Z, N.field (u t) j) t :=
      HasDerivAt.fun_sum fun j _ => ode t h j
    have de : HasDerivAt (fun s => exp (-(C*s))) (exp (-(C*t)) * (-C)) t := by
      simpa using (((hasDerivAt_id' t).const_mul C).neg.exp)
    exact dx.mul de
  have mono : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t h => (der t h).continuousAt.continuousWithinAt)
      (fun t h => (der t (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro t h
    have ht' := interior_subset h
    rw [(der t ht').deriv]
    have slope : ∑ j ∈ Z, N.field (u t) j ≤ C * x t :=
      N.siphon_slope hz hb (fun i => (box t ht' i).1) (fun i => (box t ht' i).2)
    linarith only [mul_le_mul_of_nonneg_right slope (exp_pos (-(C*t))).le]
  have he := mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  change x T ≤ x 0 * exp (C*T)
  rw [← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg]
  simpa only [f, mul_zero, neg_zero, exp_zero, mul_one] using he

end SpatialRDAttractor.Network
