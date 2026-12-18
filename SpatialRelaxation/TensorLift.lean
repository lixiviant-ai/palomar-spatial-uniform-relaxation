module

public import SpatialRelaxation.TensorFrame
public import SpatialRelaxation.TensorEigen
public import SpatialRelaxation.TensorCorners
public import SpatialRelaxation.TensorContract

@[expose] public section

open Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    {lo hi : ℝ} {A : S → Fin n → Fin n → ℝ}

/-- A lower bound at the scalar corners transfers to the full tensor
contraction with a factor of the species count. The scalar estimate uses
root gradients, so no division by zero occurs on the physical boundary.
No measurable choice of eigenvectors enters this pointwise proof. -/
theorem Elliptic.lift_corners (h : Elliptic lo hi A)
    (H : (S → ℝ) →L[ℝ] (S → ℝ) →L[ℝ] ℝ) (z : S → ℝ) (K : ℝ)
    (scalar : ∀ d : S → ℝ, (∀ i, d i = lo / (2 * (Fintype.card S : ℝ)) ∨ d i = hi) →
      ∀ w : S → ℝ, -K * (∑ i, w i ^ 2) ≤
        H (fun i => 2 * √(z i) * w i) (fun i => d i * (2 * √(z i) * w i)))
    (p : Fin n → S → ℝ) :
    -K * (Fintype.card S : ℝ) * (∑ j, ∑ i, p j i ^ 2) ≤
      ∑ j, H (gradient z p j) (diffusion A (gradient z p) j) := by
  choose e v bounds orth spec using h.eigen
  obtain ⟨u,d,box,tight,rep⟩ := h.frame_of_eigen e v bounds orth spec
  let w (l : S × Fin n) (i : S) := ∑ j, u l j * p j i
  have shift (l : S × Fin n) (i : S) :
      (∑ j, u l j * gradient z p j i) = 2 * √(z i) * w l i := by
    unfold w gradient
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [tensor_contract H A u d _ rep, mul_assoc, ← tensor_frame_sq u p tight, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [shift]
  exact corner_lower (H := H) (x := fun i => 2 * √(z i) * w l i) _
    (fun a ha => scalar a ha (w l)) (d l) (box l)

end SpatialRDAttractor.Entry
