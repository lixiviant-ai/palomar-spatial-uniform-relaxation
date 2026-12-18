module

public import SpatialRelaxation.Spectral
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S]

theorem jump_bound (N : Network S E) (q : S → ℝ) (e : E) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, |-2*N.jumpPair q x e| ≤ K*‖x‖ := by
  refine ⟨1 + ∑ i, |-2*N.scaledChange q e i|, by positivity, ?_⟩
  intro x
  rw [N.jumpPair_sum, Finset.mul_sum, add_mul, Finset.sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x i)) (abs_nonneg _)

theorem gram_bound [Fintype E] {N : Network S E} {q : S → ℝ} (hq : N.Balanced q) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, 2*(∑ i, x i*N.gramOp q x i) ≤ A*‖x‖^2 := by
  choose K _ bound using jump_bound N q
  have flux (e) : 0 < N.flux q e :=
    mul_pos (N.positive e) (Finset.prod_pos fun i _ => pow_pos (hq.1 i) _)
  refine ⟨1 + ∑ e, N.flux q e * K e^2 / 2, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun e _ => div_nonneg (mul_nonneg (flux e).le (sq_nonneg _))
      (by norm_num)), ?_⟩
  intro x
  rw [N.gramOp_energy, Finset.mul_sum, add_mul, Finset.sum_mul]
  refine le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun e _ => ?_)
  have le := pow_le_pow_left₀ (abs_nonneg _) (bound e x) 2
  rw [sq_abs,mul_pow,mul_pow] at le
  linarith only [mul_le_mul_of_nonneg_left le (flux e).le]

end SpatialRDAttractor.Entry

