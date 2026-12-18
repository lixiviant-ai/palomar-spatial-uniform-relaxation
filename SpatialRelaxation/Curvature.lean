module

public import SpatialRelaxation.RankBound

/-! Uniform, vanishing-tail control of the adverse Hessian term. -/

@[expose] public section

open Real SpatialRDAttractor.EntropyCutoff
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {q : S → ℝ}

/-- The scale in the logarithmic weight estimate can be chosen pointwise.
It cancels the denominator of the truncation curvature, uniformly in ε and M. -/
theorem curvature_weight (hq : ∀ i, 0 < q i) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
      ∀ ε : ℝ, 0 < ε →
        |deriv (deriv (phi M)) (shiftedH q z ε)| * logWeight q z ε ≤ C := by
  obtain ⟨D,hd,hD⟩ := phi_curvature
  let K := 1 + ∑ i, boxCoeff (q i)
  have hk : 0 < K := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (boxCoeff_pos (hq i)).le)
  refine ⟨D*K,mul_pos hd hk,?_⟩
  intro M hm z hz ε he
  let s := shiftedH q z ε
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ =>
    rel_nonneg (add_nonneg (hz i) he.le) (hq i)
  let H := exp 1+s
  have hh : exp 1 ≤ H := le_add_of_nonneg_right hs
  have hp := (exp_pos 1).trans_le hh
  have hl : 0 < log H := log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans_le hh)
  have hb : logWeight q z ε ≤ K*H*log H :=
    (shifted_entropy_box hq hz he hh (show s ≤ 2*H by
      unfold H; linarith [exp_pos 1])).2
  have h := mul_le_mul (hD M hm s hs).1 hb (logWeight_nonneg hz)
    (div_nonneg hd.le (mul_pos hp hl).le)
  refine h.trans_eq ?_
  change D / (H * log H) * (K * H * log H) = D * K
  field_simp

/-- Only the escaping entropy shell contributes. The dominating constant
is chosen before the truncation, shift, field and pointwise tensor. -/
theorem curvature_rank (hq : ∀ i, 0 < q i) (n : ℕ) {lo hi : ℝ} (hh : 0 < hi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 < M → ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
      ∀ ε : ℝ, 0 < ε → ∀ A : S → Fin n → Fin n → ℝ, Elliptic lo hi A →
        ∀ p : Fin n → S → ℝ,
          |deriv (deriv (phi M)) (shiftedH q z ε) * shiftedRank A q z ε p| ≤
            if M ≤ shiftedH q z ε then C * ‖p‖^2 else 0 := by
  obtain ⟨D,hd,hD⟩ := curvature_weight hq
  let L := 4 * (n:ℝ)^2 * (Fintype.card S : ℝ)^2 * hi
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L*D, mul_nonneg hl hd.le, ?_⟩
  intro M hm z hz ε he A ha p
  split
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (rank_bound ha hz p) (abs_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hD M hm z hz ε he) hl) (sq_nonneg ‖p‖)
    unfold L at *
    linarith only [h]
  · rename_i h
    obtain ⟨_,_,b⟩ := phi_curvature
    have hs : 0 ≤ shiftedH q z ε := Finset.sum_nonneg fun i _ =>
      rel_nonneg (add_nonneg (hz i) he.le) (hq i)
    rw [(b M hm _ hs).2 (lt_of_not_ge h), zero_mul, abs_zero]

end SpatialRDAttractor.Entry
