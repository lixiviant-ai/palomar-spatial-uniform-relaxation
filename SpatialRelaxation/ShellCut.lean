module

public import SpatialRelaxation.ShellCutCore

@[expose] public section

open Real Filter Topology Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry

open EntropyCutoff

variable {S : Type*} [Fintype S] {n : ℕ} {q z : S → ℝ} {φ : (S → ℝ) → ℝ}
    {ε H lo hi : ℝ} {A : S → Fin n → Fin n → ℝ}

private theorem first_bound (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i)
    (he : 0 < ε) (hH : 0 < H) (hl : 0 < log H)
    (sm : ContDiff ℝ ∞ φ) (eq : φ =ᶠ[𝓝 z] fun u => chi (shiftedH q u ε / H))
    (v : Fin n → S → ℝ) {D K P : ℝ} (d : ∀ s, |deriv chi s| ≤ D)
    (bound : ∀ k, |logPair q z ε (v k)| ≤ K * √(H * log H) * P) :
    shellFirst φ z v ≤ (n : ℝ) * D^2 * K^2 * (log H / H) * P^2 := by
  rw [shellFirst_formula hq hz he sm eq v]
  calc
    _ ≤ ∑ _ : Fin n, (D / H * (K * √(H * log H) * P))^2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_mul, abs_div, abs_of_pos hH]
      exact mul_le_mul (div_le_div_of_nonneg_right (d _) hH.le) (bound k) (abs_nonneg _)
        (div_nonneg ((abs_nonneg _).trans (d 0)) hH.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow, div_pow, mul_pow, mul_pow, sq_sqrt (mul_pos hH hl).le]
      field_simp

private theorem second_bound (h : Elliptic lo hi A) (hq : ∀ i, 0 < q i)
    (hz : ∀ i, 0 ≤ z i) (he : 0 < ε) (hH : 0 < H) (hl : 1 ≤ log H)
    (hs : shiftedH q z ε ≤ 2 * H)
    (sm : ContDiff ℝ ∞ φ) (eq : φ =ᶠ[𝓝 z] fun u => chi (shiftedH q u ε / H))
    (p : Fin n → S → ℝ) {D E : ℝ}
    (d : ∀ s, |deriv chi s| ≤ D) (e : ∀ s, |deriv (deriv chi) s| ≤ E) :
    |shellSecond φ z p A| ≤
      (n * E * (shellCoeff q n hi)^2 + D * (4 * Fintype.card S * n * hi)) *
        (log H / H) * ‖p‖^2 := by
  let K := shellCoeff q n hi
  have hD := (abs_nonneg _).trans (d 0)
  have hE := (abs_nonneg _).trans (e 0)
  have hp := h.positive.trans_le h.ordered
  have hL := zero_lt_one.trans_le hl
  have rank : |shiftedRank A q z ε p| ≤ n * (K * √(H * log H) * ‖p‖)^2 := by
    unfold shiftedRank
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, (K * √(H * log H) * ‖p‖)^2 := by
        apply Finset.sum_le_sum
        intro k _
        obtain ⟨ha, hb⟩ := shell_logPair h hq hz he (by
          rw [← log_le_log_iff (exp_pos _) hH, log_exp]; exact hl) hs p k
        rw [abs_mul, sq]
        exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
      _ = _ := by simp [nsmul_eq_mul]
  rw [shellSecond_formula hq hz he sm eq p A, add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hH)]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (e _) (sq_nonneg _)) rank
      (abs_nonneg _) (by positivity)) ?_
    apply le_of_eq
    rw [mul_pow, mul_pow, sq_sqrt (mul_pos hH hL).le]
    unfold K
    field_simp
  · rw [abs_mul, abs_div, abs_of_pos hH, abs_of_nonneg (h.shiftedGradient_nonneg hz he p)]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (d _) hH.le)
      (h.shiftedGradient_upper hz he p) (h.shiftedGradient_nonneg hz he p) (by positivity)) ?_
    calc
      _ = D * (4 * Fintype.card S * n * hi) * (1 / H) * ‖p‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- Inequality (2.5). The constant is chosen before the tensor, cutoff,
shift and profile. Off the closed transition shell all three terms vanish. -/
theorem shell_estimate (q : S → ℝ) (hq : ∀ i, 0 < q i) (n : ℕ) (hi : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lo H ε : ℝ} {z : S → ℝ} {A : S → Fin n → Fin n → ℝ}
      {φ : (S → ℝ) → ℝ}, Elliptic lo hi A → (∀ i, 0 ≤ z i) → 0 < ε → exp 1 ≤ H →
      ContDiff ℝ ∞ φ → (φ =ᶠ[𝓝 z] fun u => chi (shiftedH q u ε / H)) →
      ∀ p : Fin n → S → ℝ,
      shellFirst φ z (gradient z p) + shellFirst φ z (diffusion A (gradient z p)) +
        |shellSecond φ z p A| ≤
        if shiftedH q z ε ∈ Icc H (2*H) then C * (log H / H) * ‖p‖ ^ 2 else 0 := by
  obtain ⟨D, _, d⟩ := chi_deriv_bound
  obtain ⟨E, _, e⟩ := chi_second_bound
  let a := (n : ℝ) * D^2 * (shellCoeff q n hi)^2
  let b := (n : ℝ) * E * (shellCoeff q n hi)^2 + D * (4 * Fintype.card S * n * hi)
  refine ⟨max 0 (a+a+b), le_max_left _ _, ?_⟩
  intro lo H ε z A φ h hz he hh sm eq p
  have hH := (exp_pos _).trans_le hh
  have hl : 1 ≤ log H := by simpa using log_le_log (exp_pos _) hh
  split
  next hs =>
    have hb := shell_logPair h hq hz he hh hs.2 p
    have first := first_bound hq hz he hH (zero_lt_one.trans_le hl) sm eq (gradient z p) d
      (fun k => (hb k).1)
    have flux := first_bound hq hz he hH (zero_lt_one.trans_le hl) sm eq
      (diffusion A (gradient z p)) d (fun k => (hb k).2)
    have second := second_bound h hq hz he hH hl hs.2 sm eq p d e
    refine (add_le_add (add_le_add first flux) second).trans ?_
    calc
      _ = (a+a+b) * (log H / H) * ‖p‖ ^ 2 := by simp only [a, b, add_mul]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (div_nonneg (zero_le_one.trans hl) hH.le)) (sq_nonneg _)
  next hs =>
    have off : shiftedH q z ε / H ∉ Icc (1:ℝ) 2 := by
      intro bad
      exact hs ⟨by simpa using (le_div_iff₀ hH).mp bad.1, (div_le_iff₀ hH).mp bad.2⟩
    obtain ⟨hd, he'⟩ := chi_off off
    rw [shellFirst_formula hq hz he sm eq, shellFirst_formula hq hz he sm eq,
      shellSecond_formula hq hz he sm eq]
    simp [hd, he']

end SpatialRDAttractor.Entry
