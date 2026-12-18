module

public import SpatialRelaxation.ShellBound
public import SpatialRelaxation.TensorRateBounds

@[expose] public section

open Real Filter Topology Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry
open EntropyCutoff

theorem chi_off {s : ℝ} (h : s ∉ Icc (1:ℝ) 2) :
    deriv chi s = 0 ∧ deriv (deriv chi) s = 0 := by
  have hc : ∃ c, chi =ᶠ[𝓝 s] fun _ => c := by
    by_cases hs : s < 1
    · exact ⟨1, (gt_mem_nhds hs).mono fun _ hy => chi_one hy.le⟩
    · have h2 : 2 < s := lt_of_not_ge fun h2 => h ⟨le_of_not_gt hs, h2⟩
      exact ⟨0, (lt_mem_nhds h2).mono fun _ hy => chi_zero hy.le⟩
  obtain ⟨c, he⟩ := hc
  have z : deriv chi =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    exact ((hasDerivAt_const y c).congr_of_eventuallyEq hy).deriv
  exact ⟨z.eq_of_nhds, ((hasDerivAt_const s 0).congr_of_eventuallyEq z).deriv⟩

theorem chi_second_bound : ∃ C : ℝ, 0 < C ∧ ∀ s, |deriv (deriv chi) s| ≤ C := by
  have hc := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp chi_smooth).2).2.continuous.abs
  obtain ⟨t,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (1:ℝ) 2).Nonempty from ⟨1, le_rfl, by norm_num⟩) hc.continuousOn
  refine ⟨1 + |deriv (deriv chi) t|, by positivity, fun s => ?_⟩
  by_cases h : s ∈ Icc (1:ℝ) 2
  · exact (hmax h).trans (le_add_of_nonneg_left zero_le_one)
  rw [(chi_off h).2, abs_zero]
  positivity

theorem chi_scaled (H s : ℝ) :
    HasDerivAt (fun t => chi (t / H)) (deriv chi (s / H) / H) s := by
  have d := (contDiff_infty_iff_deriv.mp chi_smooth).1 (s / H)
  simpa only [Function.comp_def, mul_one_div] using
    d.hasDerivAt.comp s ((hasDerivAt_id' s).div_const H)

theorem chi_scaled_second (H s : ℝ) :
    HasDerivAt (fun t => deriv chi (t / H) / H) (deriv (deriv chi) (s / H) / H ^ 2) s := by
  have d := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp chi_smooth).2).1 (s / H)
  simpa only [Function.comp_def, mul_one_div, div_div, sq] using (d.hasDerivAt.comp s ((hasDerivAt_id' s).div_const H)).div_const H

variable {S : Type*} [Fintype S] {n : ℕ} {q z : S → ℝ} {φ : (S → ℝ) → ℝ} {ε H : ℝ}

/-- Sum of squares of directional derivatives along a matrix of directions. -/
noncomputable def shellFirst (φ : (S → ℝ) → ℝ) (z : S → ℝ) (v : Fin n → S → ℝ) :=
  ∑ k, (fderiv ℝ φ z (v k)) ^ 2

/-- The contraction of the concentration Hessian with the two gradient arrays. -/
noncomputable def shellSecond (φ : (S → ℝ) → ℝ) (z : S → ℝ)
    (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) :=
  ∑ k, fderiv ℝ (fderiv ℝ φ) z (gradient z p k) (diffusion A (gradient z p) k)

theorem shellFirst_formula (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i) (he : 0 < ε)
    (sm : ContDiff ℝ ∞ φ) (eq : φ =ᶠ[𝓝 z] fun u => chi (shiftedH q u ε / H))
    (v : Fin n → S → ℝ) :
    shellFirst φ z v = ∑ k, (deriv chi (shiftedH q z ε / H) / H * logPair q z ε (v k)) ^ 2 := by
  unfold shellFirst
  simp_rw [shifted_fderiv hq (fun i => add_pos_of_nonneg_of_pos (hz i) he)
    sm eq (chi_scaled H)]

theorem shellSecond_formula (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i) (he : 0 < ε)
    (sm : ContDiff ℝ ∞ φ) (eq : φ =ᶠ[𝓝 z] fun u => chi (shiftedH q u ε / H))
    (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) :
    shellSecond φ z p A = deriv (deriv chi) (shiftedH q z ε / H) / H ^ 2 *
      shiftedRank A q z ε p +
      deriv chi (shiftedH q z ε / H) / H * shiftedGradient A z ε p := by
  unfold shellSecond
  simp_rw [shifted_hessian hq (fun i => add_pos_of_nonneg_of_pos (hz i) he)
    sm eq (chi_scaled H) (chi_scaled_second H)]
  have diag (k : Fin n) (i : S) :
      gradient z p k i * diffusion A (gradient z p) k i / (z i + ε) =
      4 * (z i / (z i + ε)) * p k i * diffusion A p k i := by
    rw [diffusion_gradient, gradient]
    calc
      _ = 4 * (√(z i) ^ 2 / (z i + ε)) * p k i * diffusion A p k i := by ring
      _ = _ := by rw [sq_sqrt (hz i)]
  simp_rw [diag]
  rw [Finset.sum_add_distrib]
  unfold shiftedGradient shiftedRank
  simp only [Finset.mul_sum, mul_assoc]

end SpatialRDAttractor.Entry
