module

public import SpatialRelaxation.TensorRate
public import SpatialRelaxation.TensorBound
public import SpatialRelaxation.EntropyBox
public import SpatialRelaxation.EntropyPhi

/-! Control of the indefinite part of the Hessian in Proposition 2.1. -/

@[expose] public section

open Real
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {n : ℕ} {q z : S → ℝ} {ε lo hi : ℝ}
    {A : S → Fin n → Fin n → ℝ}

/-- Squared length of the vector of logarithmic weights. -/
noncomputable def logWeight (q z : S → ℝ) (ε : ℝ) :=
  ∑ i, z i * log ((z i + ε) / q i)^2

theorem logWeight_nonneg (hz : ∀ i, 0 ≤ z i) : 0 ≤ logWeight q z ε :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _)

private theorem pair_bound (hz : ∀ i, 0 ≤ z i) (v : S → ℝ) :
    |logPair q z ε (fun i => 2 * √(z i) * v i)| ≤
      (Fintype.card S : ℝ) * (2 * √(logWeight q z ε)) * ‖v‖ := by
  unfold logPair
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : S, 2 * √(logWeight q z ε) * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      let l := log ((z i + ε) / q i)
      have b : |√(z i) * l| ≤ √(logWeight q z ε) := by
        apply le_sqrt_of_sq_le
        rw [sq_abs, mul_pow, sq_sqrt (hz i)]
        exact Finset.single_le_sum (f := fun j => z j * log ((z j + ε) / q j)^2)
          (fun j _ => mul_nonneg (hz j) (sq_nonneg _)) (Finset.mem_univ i)
      change |l * (2 * √(z i) * v i)| ≤ _
      rw [show l * (2 * √(z i) * v i) = 2 * (√(z i)*l) * v i by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul (by gcongr) ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v i))
        (abs_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem rank_bound (h : Elliptic lo hi A) (hz : ∀ i, 0 ≤ z i) (p : Fin n → S → ℝ) :
    |shiftedRank A q z ε p| ≤
      4 * (n:ℝ)^2 * (Fintype.card S : ℝ)^2 * hi * logWeight q z ε * ‖p‖^2 := by
  let K := (Fintype.card S : ℝ) * (2 * √(logWeight q z ε))
  have hk : 0 ≤ K := by unfold K; positivity
  unfold shiftedRank
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin n, (K * ‖p‖) * (K * ((n:ℝ)*hi*‖p‖)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      apply mul_le_mul _ _ (abs_nonneg _) (mul_nonneg hk (norm_nonneg _))
      · exact (pair_bound (q := q) (ε := ε) hz (p k)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm p k) hk)
      · rw [show diffusion A (gradient z p) k =
            (fun i => 2 * √(z i) * diffusion A p k i) from funext (diffusion_gradient A p z k)]
        exact (pair_bound (q := q) (ε := ε) hz _).trans
          (mul_le_mul_of_nonneg_left (h.norm_diffusion p k) hk)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e := sq_sqrt (logWeight_nonneg (q := q) (ε := ε) hz)
      unfold K
      calc
        _ = 4 * (n:ℝ)^2 * (Fintype.card S : ℝ)^2 * hi * (√(logWeight q z ε))^2 * ‖p‖^2 := by ring
        _ = _ := by rw [e]

end SpatialRDAttractor.Entry
