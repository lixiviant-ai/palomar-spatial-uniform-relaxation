module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {lo hi : ℝ}

/-- A linear objective is smallest at the corner that takes the lower
endpoint for nonnegative coefficients and the upper endpoint otherwise. -/
theorem corner_sum_lower (c : S → ℝ) (b : ℝ)
    (hc : ∀ d : S → ℝ, (∀ i, d i = lo ∨ d i = hi) → b ≤ ∑ i, c i * d i)
    (d : S → ℝ) (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi) : b ≤ ∑ i, c i * d i := by
  let a : S → ℝ := fun i => if 0 ≤ c i then lo else hi
  have ha : ∀ i, a i = lo ∨ a i = hi := by
    intro i
    unfold a
    split <;> simp
  refine (hc a ha).trans (Finset.sum_le_sum ?_)
  intro i _
  unfold a
  split
  · exact mul_le_mul_of_nonneg_left (hd i).1 ‹0 ≤ c i›
  · exact mul_le_mul_of_nonpos_left (hd i).2 (le_of_not_ge ‹¬ 0 ≤ c i›)

/-- Testing the diffusion form at all corners controls every diagonal
diffusivity in the box. Symmetry of the bilinear form is unnecessary. -/
theorem corner_lower {H : (S → ℝ) →L[ℝ] (S → ℝ) →L[ℝ] ℝ} {x : S → ℝ} (b : ℝ)
    (hc : ∀ d : S → ℝ, (∀ i, d i = lo ∨ d i = hi) → b ≤ H x (fun i => d i * x i))
    (d : S → ℝ) (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi) : b ≤ H x (fun i => d i * x i) := by
  classical
  let c : S → ℝ := fun i => H x (Pi.single i 1) * x i
  have decomp (v : S → ℝ) : H x (fun i => v i * x i) = ∑ i, c i * v i := by
    have hv : (fun i => v i * x i) = ∑ i, (v i * x i) • (Pi.single i (1:ℝ) : S → ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    unfold c
    ring
  rw [decomp]
  refine corner_sum_lower c b ?_ d hd
  intro v hv
  rw [← decomp]
  exact hc v hv

end SpatialRDAttractor.Entry
