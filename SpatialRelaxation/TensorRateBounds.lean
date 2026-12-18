module

public import SpatialRelaxation.TensorRate
public import SpatialRelaxation.TensorBound

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*} [Fintype S] {lo hi ε : ℝ}
    {A : S → Fin n → Fin n → ℝ} {z : S → ℝ}

/-- Lower ellipticity controls the shifted diagonal term by a weighted
sum of squares of gradients of square roots. -/
theorem Elliptic.shiftedGradient_lower (h : Elliptic lo hi A)
    (hz : ∀ i, 0 ≤ z i) (he : 0 < ε) (p : Fin n → S → ℝ) :
    (∑ i, 4 * (z i / (z i + ε)) * (lo * ∑ k, p k i ^ 2)) ≤ shiftedGradient A z ε p := by
  unfold shiftedGradient
  rw [Finset.sum_comm (f := fun k i =>
    4 * (z i / (z i + ε)) * p k i * diffusion A p k i)]
  apply Finset.sum_le_sum
  intro i _
  have hp := hz i
  refine le_trans (mul_le_mul_of_nonneg_left (h.lower i (fun k => p k i))
    (show 0 ≤ 4 * (z i / (z i + ε)) by positivity)) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => le_of_eq (mul_assoc _ _ _).symm

theorem Elliptic.shiftedGradient_nonneg (h : Elliptic lo hi A)
    (hz : ∀ i, 0 ≤ z i) (he : 0 < ε) (p : Fin n → S → ℝ) :
    0 ≤ shiftedGradient A z ε p := by
  refine le_trans (Finset.sum_nonneg ?_) (h.shiftedGradient_lower hz he p)
  intro i _
  have hp := hz i
  have hlo := h.positive
  positivity

end SpatialRDAttractor.Entry
