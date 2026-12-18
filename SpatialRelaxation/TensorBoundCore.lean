module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*}

/-- Each species tensor is symmetric, with fixed positive lower and upper
bounds on the quadratic form relative to the Euclidean squared length. -/
structure Elliptic (lo hi : ℝ) (A : S → Fin n → Fin n → ℝ) : Prop where
  positive : 0 < lo
  ordered : lo ≤ hi
  symm : ∀ i k l, A i k l = A i l k
  lower : ∀ i (v : Fin n → ℝ), lo * (∑ k, v k ^ 2) ≤
    ∑ k, v k * (∑ l, A i k l * v l)
  upper : ∀ i (v : Fin n → ℝ), (∑ k, v k * (∑ l, A i k l * v l)) ≤
    hi * (∑ k, v k ^ 2)

variable {lo hi : ℝ} {A : S → Fin n → Fin n → ℝ}

/-- Test the upper form on a coordinate vector. -/
theorem Elliptic.diag_le (h : Elliptic lo hi A) (i : S) (k : Fin n) :
    A i k k ≤ hi := by
  have e := h.upper i (fun j => if j = k then 1 else 0)
  simpa [ite_mul, mul_ite, ite_pow] using e

/-- The lower form estimate implies positivity on every two-coordinate test.
The formula also holds when the two coordinates coincide. -/
theorem Elliptic.two_coordinates (h : Elliptic lo hi A) (i : S) (k l : Fin n) (t : ℝ) :
    0 ≤ (A i k k + A i k l * t) + t * (A i l k + A i l l * t) := by
  let v (j : Fin n) : ℝ := (if j = k then 1 else 0) + (if j = l then t else 0)
  have pos : 0 ≤ ∑ j, v j * (∑ r, A i j r * v r) :=
    (mul_nonneg h.positive.le (Finset.sum_nonneg fun j _ => sq_nonneg (v j))).trans (h.lower i v)
  have row (j : Fin n) : (∑ r, A i j r * v r) = A i j k + A i j l * t := by
    simp [v, mul_add, mul_ite, Finset.sum_add_distrib]
  simp_rw [row] at pos
  simpa [v, add_mul, ite_mul, Finset.sum_add_distrib] using pos

/-- The two signs of the two-coordinate test give the absolute bound. -/
theorem Elliptic.coeff_le (h : Elliptic lo hi A) (i : S) (k l : Fin n) :
    |A i k l| ≤ hi := by
  have hp := h.two_coordinates i k l 1
  have hm := h.two_coordinates i k l (-1)
  rw [h.symm i l k] at hp hm
  exact abs_le.mpr ⟨by linarith [h.diag_le i k, h.diag_le i l],
    by linarith [h.diag_le i k, h.diag_le i l]⟩

/-- The tensor lies in the radius-hi closed ball for the product sup norm. -/
theorem Elliptic.norm_le [Fintype S] (h : Elliptic lo hi A) : ‖A‖ ≤ hi := by
  have hp := h.positive.le.trans h.ordered
  refine (pi_norm_le_iff_of_nonneg hp).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hp).mpr fun k => (pi_norm_le_iff_of_nonneg hp).mpr fun l => ?_
  rw [Real.norm_eq_abs]
  exact h.coeff_le i k l

end SpatialRDAttractor.Entry
