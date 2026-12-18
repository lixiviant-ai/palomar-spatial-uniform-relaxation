module

public import SpatialRelaxation.EulerScalarAlgebra

@[expose] public section
namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]

private theorem tensor_expand (L : (S → ℝ) →L[ℝ] ℝ) (v : S → ℝ) (c : ℝ) :
    (∑ i, c * L (Pi.single i 1) * v i) = c * L v := by
  have e : v = ∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [e,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  ring

/-- Reassemble the species equations, isolating the drift applied to
the shifted derivative test from the transport of the outer test. -/
theorem tensor_weak_algebra {n : ℕ} (N : Network S E) (φ : (S → ℝ) → ℝ)
    (z : S → ℝ) (p : Fin n → S → ℝ) (W : S → Fin n → Fin n → ℝ)
    (d : Fin n → ℝ) (A η : ℝ) (a : Fin n → ℝ) :
    let r := gradient z p
    (∑ i, ((η*fderiv ℝ φ z (Pi.single i 1))*N.field z i -
      ∑ k, (η*fderiv ℝ (fderiv ℝ φ) z (r k) (Pi.single i 1) +
        fderiv ℝ φ z (Pi.single i 1)*a k)*((∑ l, W i k l * r l i) - d k * (z i-A)))) =
      (η * rate N φ z p W - ∑ k, a k * fderiv ℝ φ z (diffusion W r k)) +
      (∑ k, d k * a k) * φ z +
      ∑ k, d k * (η * fderiv ℝ (fderiv ℝ φ) z (r k) (fun i => z i-A) +
        (fderiv ℝ φ z (fun i => z i-A) - φ z) * a k) := by
  intro r
  let y := fun i => z i-A
  let D := diffusion W r
  have row (k : Fin n) :
      (∑ i, (η*fderiv ℝ (fderiv ℝ φ) z (r k) (Pi.single i 1) +
        fderiv ℝ φ z (Pi.single i 1)*a k)*((∑ l, W i k l * r l i) - d k * (z i-A))) =
      η * fderiv ℝ (fderiv ℝ φ) z (r k) (D k) + a k * fderiv ℝ φ z (D k) -
      d k * a k * φ z - d k * (η * fderiv ℝ (fderiv ℝ φ) z (r k) y +
        (fderiv ℝ φ z y - φ z) * a k) := by
    let q := D k - d k • y
    calc
      _ = η * fderiv ℝ (fderiv ℝ φ) z (r k) q + a k * fderiv ℝ φ z q := by
        rw [← tensor_expand _ q η,← tensor_expand _ q (a k),← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (_ + _) * q i = _
        ring
      _ = _ := by
        simp only [q,map_sub,map_smul,smul_eq_mul]
        ring
  rw [Finset.sum_sub_distrib,tensor_expand,Finset.sum_comm]
  simp_rw [row]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,rate]
  unfold D y r
  ring

end SpatialRDAttractor.Entry
