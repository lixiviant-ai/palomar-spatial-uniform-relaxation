module

public import SpatialRelaxation.RankBound

@[expose] public section

open Real
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {n : ℕ} {q z : S → ℝ} {ε lo hi H : ℝ}
    {A : S → Fin n → Fin n → ℝ}

/-- Common shell coefficient for the raw and tensor-weighted first derivatives. -/
noncomputable def shellCoeff (q : S → ℝ) (n : ℕ) (hi : ℝ) :=
  (Fintype.card S : ℝ) * (2 * √(1 + ∑ i, boxCoeff (q i))) * max 1 ((n : ℝ) * hi)

theorem shellCoeff_nonneg : 0 ≤ shellCoeff q n hi := by
  unfold shellCoeff
  positivity

private theorem shell_pair (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i)
    (he : 0 < ε) (hh : exp 1 ≤ H) (hs : shiftedH q z ε ≤ 2 * H)
    (p : Fin n → S → ℝ) (v : S → ℝ) (hv : ‖v‖ ≤ max 1 ((n : ℝ) * hi) * ‖p‖) :
    |logPair q z ε (fun i => 2 * √(z i) * v i)| ≤
      shellCoeff q n hi * √(H * log H) * ‖p‖ := by
  let C := 1 + ∑ i, boxCoeff (q i)
  have hp : 0 ≤ C := add_nonneg zero_le_one
    (Finset.sum_nonneg (fun i _ => (boxCoeff_pos (hq i)).le))
  have hw : logWeight q z ε ≤ C * (H * log H) := by
    rw [← mul_assoc]
    exact (shifted_entropy_box hq hz he hh hs).2
  unfold logPair
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : S, 2 * (√C * √(H * log H)) * (max 1 ((n : ℝ) * hi) * ‖p‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let l := log ((z i + ε) / q i)
      have b : |√(z i) * l| ≤ √C * √(H * log H) := by
        rw [← sqrt_mul hp]
        apply le_sqrt_of_sq_le
        rw [sq_abs, mul_pow, sq_sqrt (hz i)]
        exact (Finset.single_le_sum (f := fun j => z j * log ((z j + ε) / q j)^2)
          (fun j _ => mul_nonneg (hz j) (sq_nonneg _)) (Finset.mem_univ i)).trans hw
      change |l * (2 * √(z i) * v i)| ≤ _
      rw [show l * (2 * √(z i) * v i) = 2 * (√(z i)*l) * v i by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul (by gcongr)
        ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm v i).trans hv))
        (abs_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, shellCoeff, C]
      ring

/-- On the shifted sublevel, both logarithmic pairings grow at most as
the square root of H log H times the square-root gradient norm. -/
theorem shell_logPair (h : Elliptic lo hi A) (hq : ∀ i, 0 < q i)
    (hz : ∀ i, 0 ≤ z i) (he : 0 < ε) (hh : exp 1 ≤ H) (hs : shiftedH q z ε ≤ 2 * H)
    (p : Fin n → S → ℝ) (k : Fin n) :
    |logPair q z ε (gradient z p k)| ≤ shellCoeff q n hi * √(H * log H) * ‖p‖ ∧
    |logPair q z ε (diffusion A (gradient z p) k)| ≤ shellCoeff q n hi * √(H * log H) * ‖p‖ := by
  constructor
  · exact shell_pair hq hz he hh hs p (p k) ((norm_le_pi_norm p k).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
  · rw [show diffusion A (gradient z p) k =
          (fun i => 2 * √(z i) * diffusion A p k i) from funext (diffusion_gradient A p z k)]
    exact shell_pair hq hz he hh hs p _ ((h.norm_diffusion p k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- Upper ellipticity bounds the shifted gradient uniformly in the shift,
including the case of zero species concentrations. -/
theorem Elliptic.shiftedGradient_upper (h : Elliptic lo hi A)
    (hz : ∀ i, 0 ≤ z i) (he : 0 < ε) (p : Fin n → S → ℝ) :
    shiftedGradient A z ε p ≤ 4 * Fintype.card S * n * hi * ‖p‖ ^ 2 := by
  have hhi := h.positive.trans_le h.ordered
  unfold shiftedGradient
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : S, 4 * (hi * ((n : ℝ) * ‖p‖ ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      have hp := hz i
      have weight : z i / (z i + ε) ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_right he.le)
      have b : ∑ k, p k i ^ 2 ≤ (n : ℝ) * ‖p‖ ^ 2 := by
        calc
          _ ≤ ∑ _k : Fin n, ‖p‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← sq_abs, ← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_le_pi_norm (p k) i).trans (norm_le_pi_norm p k)) 2
          _ = _ := by simp [nsmul_eq_mul]
      calc
        _ = 4 * (z i / (z i + ε)) * (∑ k, p k i * diffusion A p k i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
        _ ≤ 4 * (z i / (z i + ε)) * (hi * (∑ k, p k i ^ 2)) :=
          mul_le_mul_of_nonneg_left (h.upper i (fun k => p k i)) (by positivity)
        _ ≤ 4 * 1 * (hi * ((n : ℝ) * ‖p‖ ^ 2)) := by gcongr
        _ = _ := by rw [mul_one]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end SpatialRDAttractor.Entry
