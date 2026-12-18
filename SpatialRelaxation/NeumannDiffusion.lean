module

public import SpatialRelaxation.NeumannProjection

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]

/-- Species-wise projection at the thresholds r/dᵢ yields a single
lower bound r for all omitted modes. -/
theorem diffusion_projection (b : NeumannBasis U) (r : ℝ) (s : Finset b.ι)
    {d : S → ℝ} (hd : ∀ i, 0 < d i) (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    {z : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    (h : ∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i)) :
    let c := fun j i => ∫ x, b.e j x * z x i ∂domainMeasure U
    (∑ j ∈ s, ∑ i, b.μ j * d i * (c j i)^2) +
      r * ((∫ x, ∑ i, (z x i)^2 ∂domainMeasure U) - ∑ j ∈ s, ∑ i, (c j i)^2) ≤
      ∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂domainMeasure U) := by
  intro c
  have e : (∑ j ∈ s, ∑ i, (c j i)^2) = ∑ i, ∑ j ∈ s, (c j i)^2 := Finset.sum_comm
  rw [e,Finset.sum_comm,integral_finsetSum _ (fun i _ => (h i).1.integrable_sq),
    ← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi := hd i
  have q := b.projection (r/d i) s (fun j hj => (div_le_iff₀ hi).mpr (high j hj i)) (h i)
  have m := mul_le_mul_of_nonneg_left q hi.le
  rw [mul_add,Finset.mul_sum,← mul_assoc (d i) (r/d i),mul_div_cancel₀ _ hi.ne'] at m
  refine le_trans (le_of_eq ?_) m
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro j _
  unfold c
  ring

end SpatialRDAttractor.Entry.NeumannBasis
