module

public import SpatialRelaxation.NeumannFlux
public import SpatialRelaxation.NeumannProduct

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    (b : NeumannBasis U) (i : b.ι)
    {z : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} {K L : ℝ}

/-- Testing the Neumann equation with the product ζ²φ gives weighted
gradient control even for domains with no pointwise gradient bound. -/
theorem weighted (h : SobolevGradient (domainMeasure U) z p)
    (hz : ∀ᵐ x ∂domainMeasure U, |z x| ≤ K)
    (he : ∀ᵐ x ∂domainMeasure U, |b.e i x| ≤ L) :
    Integrable (fun x => z x^2 * ∑ k, ((b.w i).val.snd k x)^2) (domainMeasure U) ∧
    (∫ x, z x^2 * ∑ k, ((b.w i).val.snd k x)^2 ∂domainMeasure U) ≤
      2*b.μ i*L^2*(∫ x, z x^2 ∂domainMeasure U) +
      4*L^2*(∫ x, ∑ k, p x k^2 ∂domainMeasure U) := by
  have hh : ∀ᵐ x ∂domainMeasure U, |z x*z x| ≤ K*K := by
    filter_upwards [hz] with x hx
    rw [abs_mul]
    exact mul_self_le_mul_self (abs_nonneg _) hx
  have test := (h.product h hz hz).product (b.gradient i) hh he
  exact weighted_test (b.nonneg i) he (b.gradient i) h test (b.eigen i test)

/-- The shell discrepancy enters quadratically through the flux norm.
No uncut reaction appears in this estimate. -/
theorem shell_error (h : SobolevGradient (domainMeasure U) z p)
    (hz : ∀ᵐ x ∂domainMeasure U, |z x| ≤ K)
    (he : ∀ᵐ x ∂domainMeasure U, |b.e i x| ≤ L)
    {r : (Fin n → ℝ) → Fin n → ℝ}
    (mr : ∀ k, MemLp (fun x => r x k) 2 (domainMeasure U))
    (shell : ∀ᵐ x ∂domainMeasure U, z x ≠ 1 → ∀ k, r x k = 0) :
    (∫ x, ∑ k, r x k * (b.w i).val.snd k x ∂domainMeasure U)^2 ≤
      (∫ x, ∑ k, r x k^2 ∂domainMeasure U) *
        (2*b.μ i*L^2*(∫ x, z x^2 ∂domainMeasure U) +
          4*L^2*(∫ x, ∑ k, p x k^2 ∂domainMeasure U)) := by
  obtain ⟨iw,w⟩ := b.weighted i h hz he
  exact (shell_pairing mr (b.gradient i).2.1 shell iw).trans
    (mul_le_mul_of_nonneg_left w (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

end SpatialRDAttractor.Entry.NeumannBasis

