module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open Metric Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- A bounded subsequence forces one cutoff to have nonzero limit.
Dividing the corresponding localized coordinates by that cutoff recovers
the full sequence on a tail. -/
theorem euler_separate (S : Type*) [Fintype S] :
    ∃ φ : (ℕ × Option S) → (S → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i, HasCompactSupport (φ i)) ∧
      ∀ z : ℕ → S → ℝ, (∃ B : ℝ, ∃ᶠ j in atTop, ‖z j‖ ≤ B) →
        (∀ i, ∃ y : ℝ, Tendsto (fun j => φ i (z j)) atTop (𝓝 y)) →
        ∃ w, Tendsto z atTop (𝓝 w) := by
  let χ : ℕ → ContDiffBump (0 : S → ℝ) := fun m =>
    ⟨(m : ℝ) + 1, (m : ℝ) + 1 + 1, by positivity, lt_add_one _⟩
  let coord : Option S → (S → ℝ) → ℝ
    | none => fun _ => 1
    | some i => fun x => x i
  let φ := fun (i : ℕ × Option S) (x : S → ℝ) => χ i.1 x * coord i.2 x
  have hs (i) : ContDiff ℝ ∞ (coord i) := by
    cases i with
    | none => exact contDiff_const
    | some i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).contDiff
  refine ⟨φ, fun i => (χ i.1).contDiff.mul (hs i.2),
    fun i => (χ i.1).hasCompactSupport.mul_right, ?_⟩
  rintro z ⟨B,hB⟩ h
  choose y hy using h
  obtain ⟨m,hm⟩ := exists_nat_gt B
  have cut : Tendsto (fun j => χ m (z j)) atTop (𝓝 (y (m,none))) := by
    simpa only [φ,coord,mul_one] using hy (m,none)
  have yn : y (m,none) ≠ 0 := by
    intro he
    rw [he] at cut
    obtain ⟨j,hj,hlt⟩ := (hB.and_eventually (cut.eventually (gt_mem_nhds zero_lt_one))).exists
    exact hlt.ne ((χ m).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
      (hj.trans (hm.trans (lt_add_one _)).le)))
  refine ⟨fun i => y (m,some i) / y (m,none), tendsto_pi_nhds.mpr fun i => ?_⟩
  refine ((hy (m,some i)).div cut yn).congr' ?_
  filter_upwards [cut.eventually_ne yn] with j hj
  change χ m (z j) * z j i / χ m (z j) = z j i
  exact mul_div_cancel_left₀ _ hj

end SpatialRDAttractor.Entry
