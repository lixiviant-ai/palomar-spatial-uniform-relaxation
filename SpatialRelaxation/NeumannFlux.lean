module

public import SpatialRelaxation.NeumannWeighted

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

private theorem quadratic_test {A B I : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ t : ℝ, 2*t*I ≤ t^2*A+B) : I^2 ≤ A*B := by
  rcases ha.eq_or_lt with z|p
  · by_cases hi : I = 0
    · rw [hi,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact mul_nonneg ha hb
    have q := h ((B+1)/(2*I))
    rw [← z,mul_zero,zero_add,mul_comm 2, mul_assoc, div_mul_cancel₀ _ (by positivity)] at q
    linarith
  have q := h (I/A)
  field_simp at q
  nlinarith

/-- A flux error supported where the auxiliary cutoff equals one can be
paired with an L² gradient using just its weighted energy. -/
theorem shell_pairing {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {n : ℕ} {r g : X → Fin n → ℝ} {z : X → ℝ}
    (mr : ∀ k, MemLp (fun x => r x k) 2 ν)
    (mg : ∀ k, MemLp (fun x => g x k) 2 ν)
    (shell : ∀ᵐ x ∂ν, z x ≠ 1 → ∀ k, r x k = 0)
    (iw : Integrable (fun x => z x^2 * ∑ k, g x k^2) ν) :
    (∫ x, ∑ k, r x k * g x k ∂ν)^2 ≤
      (∫ x, ∑ k, r x k^2 ∂ν) * (∫ x, z x^2 * ∑ k, g x k^2 ∂ν) := by
  have ir : Integrable (fun x => ∑ k, r x k^2) ν :=
    integrable_finsetSum _ fun k _ => (mr k).integrable_sq
  have ig : Integrable (fun x => ∑ k, r x k * g x k) ν :=
    integrable_finsetSum _ fun k _ => (mr k).integrable_mul (mg k)
  refine quadratic_test (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
  intro t
  rw [← integral_const_mul,← integral_const_mul,← integral_add (ir.const_mul _) iw]
  refine integral_mono_ae (ig.const_mul _) ((ir.const_mul _).add iw) ?_
  filter_upwards [shell] with x hx
  change 2*t*(∑ k, r x k * g x k) ≤ t^2*(∑ k, r x k^2) + z x^2*(∑ k, g x k^2)
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : z x = 1
  · rw [h]
    nlinarith only [sq_nonneg (t*r x k - g x k)]
  rw [hx h k]
  simp only [zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  positivity

end SpatialRDAttractor.Entry

