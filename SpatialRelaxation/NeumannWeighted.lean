module

public import SpatialRelaxation.NeumannBasis

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

private theorem cross_bound {L f : ℝ} (hf : |f| ≤ L) (z p g : ℝ) :
    z^2 * g^2 ≤ 2 * (g * ((z*z)*g + f*(z*p+z*p))) + (4*L^2)*p^2 := by
  have h : f^2 ≤ L^2 := by simpa using pow_le_pow_left₀ (abs_nonneg f) hf 2
  nlinarith only [sq_nonneg (z*g+2*f*p),mul_le_mul_of_nonneg_right h (sq_nonneg p)]

/-- Young's inequality applied before integration. The only eigenfunction
bound used here is on its values. -/
theorem weighted_test {f z : (Fin n → ℝ) → ℝ} {g p : (Fin n → ℝ) → Fin n → ℝ}
    {L μ : ℝ} (hm : 0 ≤ μ) (hf : ∀ᵐ x ∂domainMeasure U, |f x| ≤ L)
    (fg : SobolevGradient (domainMeasure U) f g)
    (zp : SobolevGradient (domainMeasure U) z p)
    (test : SobolevGradient (domainMeasure U) (fun x => z x*z x*f x)
      (fun x k => (z x*z x)*g x k + f x*(z x*p x k + z x*p x k)))
    (eq : (∫ x, ∑ k, g x k * ((z x*z x)*g x k + f x*(z x*p x k + z x*p x k))
      ∂domainMeasure U) = μ * (∫ x, f x * (z x*z x*f x) ∂domainMeasure U)) :
    Integrable (fun x => z x^2 * ∑ k, g x k^2) (domainMeasure U) ∧
    (∫ x, z x^2 * ∑ k, g x k^2 ∂domainMeasure U) ≤
      2*μ*L^2*(∫ x, z x^2 ∂domainMeasure U) +
      4*L^2*(∫ x, ∑ k, p x k^2 ∂domainMeasure U) := by
  let D := domainMeasure U
  let X := fun x => z x^2 * ∑ k, g x k^2
  let A := fun x => ∑ k, g x k * ((z x*z x)*g x k + f x*(z x*p x k + z x*p x k))
  let P := fun x => ∑ k, p x k^2
  have ia : Integrable A D := integrable_finsetSum _ fun k _ =>
    (fg.2.1 k).integrable_mul (test.2.1 k)
  have ip : Integrable P D := integrable_finsetSum _ fun k _ => (zp.2.1 k).integrable_sq
  have im : Integrable (fun x => 2*A x + (4*L^2)*P x) D :=
    (ia.const_mul 2).add (ip.const_mul _)
  have hx : ∀ᵐ x ∂D, X x ≤ 2*A x + (4*L^2)*P x := by
    filter_upwards [hf] with x h
    unfold X A P
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => cross_bound h _ _ _
  have nn (x) : 0 ≤ X x := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have mx : AEStronglyMeasurable X D :=
    (zp.1.aestronglyMeasurable.pow 2).mul (integrable_finsetSum Finset.univ
      (fun k _ => (fg.2.1 k).integrable_sq)).aestronglyMeasurable
  refine ⟨im.mono' mx (hx.mono fun x h => by rw [Real.norm_of_nonneg (nn x)];exact h),?_⟩
  have value : (∫ x, f x * (z x*z x*f x) ∂D) ≤ L^2 * (∫ x, z x^2 ∂D) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (fg.1.integrable_mul test.1) (zp.1.integrable_sq.const_mul _) ?_
    filter_upwards [hf] with x h
    have t : f x^2 ≤ L^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    change f x * (z x*z x*f x) ≤ L^2*z x^2
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right t (sq_nonneg (z x)))
  refine (integral_mono_of_nonneg (ae_of_all _ nn) im hx).trans ?_
  rw [integral_add (ia.const_mul 2) (ip.const_mul _),integral_const_mul,integral_const_mul]
  change (∫ x, A x ∂D) = _ at eq
  rw [eq]
  change 2*(μ*_) + (4*L^2)*(∫ x, P x ∂D) ≤ 2*μ*L^2*(∫ x, z x^2 ∂D) + (4*L^2)*(∫ x, P x ∂D)
  exact add_le_add (by rw [← mul_assoc,mul_assoc (2*μ)]; exact
    mul_le_mul_of_nonneg_left value (by positivity)) le_rfl

end SpatialRDAttractor.Entry

