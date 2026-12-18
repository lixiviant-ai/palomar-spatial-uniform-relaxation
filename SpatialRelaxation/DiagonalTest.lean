module

public import SpatialRelaxation.ConePhi
public import SpatialRelaxation.EntropyRate
public import SpatialRelaxation.Restart
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A single sequence of compact tests for the full entropy inequality. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry
open EntropyCutoff

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {q : S → ℝ}
    {N : Network S E} {lo hi : ℝ}

/-- The error tolerance doubles as an upper bound on the shift. -/
noncomputable def scale (j : ℕ) : ℝ := j + 1

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1))
    tendsto_natCast_atTop_atTop

/-- The cutoff, shift and curvature constant are independent of the solution. -/
structure TestSequence (N : Network S E) (q : S → ℝ) (n : ℕ) (lo hi : ℝ) where
  ε : ℕ → ℝ
  C : ℝ
  g : ℕ → (S → ℝ) → ℝ
  positive : ∀ j, 0 < ε j
  small : ∀ j, ε j ≤ (scale j)⁻¹
  cost : 0 ≤ C
  smooth : ∀ j, ContDiff ℝ ∞ (g j)
  compact : ∀ j, HasCompactSupport (g j)
  value : ∀ j z, (∀ i, 0 ≤ z i) → g j z = phi (scale j) (shiftedH q z (ε j)) - plateau (scale j)
  bound : ∀ j z, (∀ i, 0 ≤ z i) → ∀ A : S → Fin n → Fin n → ℝ, Elliptic lo hi A →
    ∀ p : Fin n → S → ℝ,
      rate N (g j) z p A + shiftedLoss N q (scale j) (ε j) z p A ≤
        (scale j)⁻¹ + if scale j ≤ shiftedH q z (ε j) then C * ‖p‖^2 else 0

theorem testSequence_exists (hq : N.Balanced q) (hh : 0 < hi) :
    Nonempty (TestSequence N q n lo hi) := by
  obtain ⟨C,hc,h⟩ := entropy_rate_bound hq n (lo := lo) hh
  have pick (j : ℕ) := ((h (scale j) (scale_pos j) _ (inv_pos.mpr (scale_pos j))).and
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (show ∀ᶠ x : ℝ in 𝓝[>] 0, x < (scale j)⁻¹ from mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (inv_pos.mpr (scale_pos j)))))).exists
  choose ε b he hu using pick
  have hp (j) : 0 < ε j := he j
  choose g s k a using fun j => compact_phi_test hq.1 (scale_pos j) (hp j)
  exact ⟨⟨ε,C,g,hp,fun j => le_of_lt (hu j),hc,s,k,
    fun j z hz => (a j z hz).self_of_nhds,
    fun j z hz A ha p => b j z hz A ha p (g j) (s j) _ (a j z hz)⟩⟩

theorem TestSequence.tendsto_zero (f : TestSequence N q n lo hi) :
    Tendsto f.ε atTop (𝓝 0) :=
  squeeze_zero (fun j => (f.positive j).le) f.small (tendsto_inv_atTop_zero.comp scale_top)

theorem TestSequence.le_one (f : TestSequence N q n lo hi) (j : ℕ) : f.ε j ≤ 1 :=
  (f.small j).trans (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)))

end SpatialRDAttractor.Entry
