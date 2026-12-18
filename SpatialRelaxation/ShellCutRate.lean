module

public import SpatialRelaxation.ShellCut
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

open Real Filter Topology Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry

open EntropyCutoff

/-- Choose the shift uniformly over the whole cone. The cutoff reaction
cost is at most D/H and the diffusion error is supported in the shell. -/
theorem shell_rate {S I : Type*} [Fintype S] [Fintype I] {q : S → ℝ}
    {N : Network S I} (hq : N.Balanced q) (n : ℕ) (hi : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 < D ∧ ∀ H : ℝ, exp 1 ≤ H →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ H⁻¹ ∧
      ∀ {lo : ℝ} {z : S → ℝ} {A : S → Fin n → Fin n → ℝ} {φ : (S → ℝ) → ℝ},
        Elliptic lo hi A → (∀ i, 0 ≤ z i) → ContDiff ℝ ∞ φ →
        (φ =ᶠ[𝓝 z] fun u => chi (shiftedH q u ε / H)) →
        ∀ p : Fin n → S → ℝ,
        -D / H ≤ fderiv ℝ φ z (N.field z) ∧
        shellFirst φ z (gradient z p) + shellFirst φ z (diffusion A (gradient z p)) +
          |shellSecond φ z p A| ≤
          (if shiftedH q z ε ∈ Icc H (2*H) then C * (log H / H) * ‖p‖ ^ 2 else 0) ∧
        -D / H - (if shiftedH q z ε ∈ Icc H (2*H) then C * (log H / H) * ‖p‖ ^ 2 else 0)
          ≤ rate N φ z p A := by
  obtain ⟨C, hC, shell⟩ := shell_estimate q hq.1 n hi
  obtain ⟨D, hD, bound⟩ := chi_deriv_bound
  refine ⟨C, D, hC, hD, fun H hh => ?_⟩
  have hH := (exp_pos _).trans_le hh
  obtain ⟨B, _, box⟩ := entropy_box hq.1 (2*H)
  obtain ⟨ε, he, he1, heH, cut⟩ := N.shiftedReaction_cutoff B hq hH
  refine ⟨ε, he, he1, heH, ?_⟩
  intro lo z A φ hA hz sm eq p
  have reaction : -D / H ≤ fderiv ℝ φ z (N.field z) := by
    rw [shifted_fderiv hq.1 (fun i => add_pos_of_nonneg_of_pos (hz i) he)
      sm eq (chi_scaled H), div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hH.le
    by_cases hs : shiftedH q z ε ≤ 2 * H
    · have upper := box (fun i => z i + ε) (fun i => add_nonneg (hz i) he.le) hs
      exact cut z hz (fun i => (le_add_of_nonneg_right he.le).trans (upper i)) D _
        (abs_le.mp (bound _)).1 chi_anti.deriv_nonpos
    · have h2 : shiftedH q z ε / H ∉ Icc (1:ℝ) 2 :=
        fun hb => hs ((div_le_iff₀ hH).mp hb.2)
      rw [(chi_off h2).1, zero_mul]
      exact neg_nonpos.mpr hD.le
  have s := shell hA hz he hh sm eq p
  have nonneg (v : Fin n → S → ℝ) : 0 ≤ shellFirst φ z v :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  exact ⟨reaction, s, sub_le_sub reaction ((le_abs_self _).trans
    ((le_add_of_nonneg_left (add_nonneg (nonneg _) (nonneg _))).trans s))⟩

end SpatialRDAttractor.Entry
