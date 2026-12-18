module

public import SpatialRelaxation.Equilibrium
public import SpatialRelaxation.Necessity

/-! Coercivity of the relative entropy on the closed nonnegative cone. -/

@[expose] public section

open Real Set

namespace SpatialRDAttractor

/-- Scalar entropy against a positive reference. At zero it equals the reference. -/
noncomputable def rel (q x : ℝ) := x * log (x/q) - x + q

theorem root_rel {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    (√x - √q)^2 ≤ rel q x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [rel, sq_sqrt hq.le]
  exact rootEntropy h hq

theorem rel_nonneg {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) : 0 ≤ rel q x :=
  (sq_nonneg _).trans (root_rel hx hq)

/-- The dual inequality (2.6) with no positivity requirement on the argument
of the exponential. It gives uniform tail control by choosing a large multiplier. -/
theorem rel_dual {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (a : ℝ) :
    a*x ≤ rel q x + q * (exp a - 1) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    unfold rel
    linarith [mul_pos hq (exp_pos a)]
  have k := rel_nonneg hx (mul_pos hq (exp_pos a))
  unfold rel at *
  rw [log_div h.ne' (mul_pos hq (exp_pos a)).ne',
    log_mul hq.ne' (exp_pos a).ne', log_exp] at k
  rw [log_div h.ne' hq.ne']
  linarith only [k]

variable {S I : Type*} [Fintype S]

/-- Entropy of a spatially homogeneous concentration vector. -/
noncomputable def entropy (q u : S → ℝ) := ∑ i, rel (q i) (u i)

theorem entropy_box {q : S → ℝ} (hq : ∀ i, 0 < q i) (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u, (∀ i, 0 ≤ u i) → entropy q u ≤ M → ∀ i, u i ≤ B := by
  let f := fun i => q i * (exp 1 - 1)
  have nn (i) : 0 ≤ f i := mul_nonneg (hq i).le (sub_nonneg.mpr
    (one_le_exp_iff.mpr zero_le_one))
  refine ⟨max 1 (M + ∑ i, f i), le_max_left _ _, ?_⟩
  intro u hu hm i
  have hi : rel (q i) (u i) ≤ M := le_trans (Finset.single_le_sum
    (f := fun j => rel (q j) (u j))
    (fun j _ => rel_nonneg (hu j) (hq j)) (Finset.mem_univ i)) hm
  have h := rel_dual (hu i) (hq i) 1
  rw [one_mul] at h
  exact h.trans ((add_le_add hi (Finset.single_le_sum
    (fun j _ => nn j) (Finset.mem_univ i))).trans (le_max_right _ _))

namespace Network
variable [Fintype I] (N : Network S I)

/-- Necessity of a uniform seed for families containing homogeneous trajectories.
This step assumes their existence and entropy bound, and needs convergence only
along one chosen path per initial mean. -/
theorem seed_of_uniform_homogeneous {q : S → ℝ} (hq : ∀ i, 0 < q i)
    (M : Set (S → ℝ)) (H : ℝ) (u : (S → ℝ) → ℝ → S → ℝ)
    (initial : ∀ m ∈ M, u m 0 = m)
    (nn : ∀ m ∈ M, ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ u m t i)
    (energy : ∀ m ∈ M, ∀ t : ℝ, 0 ≤ t → entropy q (u m t) ≤ H)
    (ode : ∀ m ∈ M, ∀ t : ℝ, 0 ≤ t → ∀ i,
      HasDerivAt (fun s => u m s i) (N.field (u m t) i) t)
    (conv : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
      ∀ t ≥ T, ∀ m ∈ M, (∑ i, |u m t i - q i|) < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ m ∈ M, ∀ Z : Finset S, N.Siphon Z → γ ≤ ∑ i ∈ Z, m i := by
  obtain ⟨B,hb,hbox⟩ := entropy_box hq H
  apply N.uniform_margin hq M hb
  intro Z hz
  obtain ⟨T,ht,c⟩ := conv _ (half_pos (Finset.sum_pos (fun i (_ : i ∈ Z) => hq i) hz.1))
  refine ⟨T,ht,fun m hm => ⟨u m, initial m hm, ?_,
    fun t h => ode m hm t h.1, c T le_rfl m hm⟩⟩
  exact fun t h i => ⟨nn m hm t h.1 i, hbox _ (nn m hm t h.1) (energy m hm t h.1) i⟩

end Network
end SpatialRDAttractor
