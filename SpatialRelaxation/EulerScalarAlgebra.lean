module

public import SpatialRelaxation.NeumannEvolution

@[expose] public section
namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]

private theorem scalar_sum (L : (S → ℝ) →L[ℝ] ℝ) (v : S → ℝ) (c : ℝ) :
    (∑ i, c * L (Pi.single i 1) * v i) = c * L v := by
  have e : v = ∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [e,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  ring

/-- Reassemble the scalar weak equations. Each row combines the
derivative of the concentration test and the spatial test gradient. -/
theorem euler_scalar_algebra {n : ℕ} (N : Network S E) (φ : (S → ℝ) → ℝ)
    (z : S → ℝ) (p : Fin n → S → ℝ) (d : S → ℝ) (η : ℝ) (a : Fin n → ℝ) :
    let r := gradient z p
    (∑ i, ((η*fderiv ℝ φ z (Pi.single i 1))*N.field z i -
      ∑ k, (η*fderiv ℝ (fderiv ℝ φ) z (r k) (Pi.single i 1) +
        fderiv ℝ φ z (Pi.single i 1)*a k)*(d i*r k i))) =
      η * rate N φ z p (spatialDiagonal n d) -
        ∑ k, a k * fderiv ℝ φ z (diffusion (spatialDiagonal n d) r k) := by
  intro r
  let D := diffusion (spatialDiagonal n d) r
  have eq (k i) : D k i = d i*r k i := by
    simp [D,diffusion,spatialDiagonal,ite_mul]
  have row (k : Fin n) :
      (∑ i, (η*fderiv ℝ (fderiv ℝ φ) z (r k) (Pi.single i 1) +
        fderiv ℝ φ z (Pi.single i 1)*a k)*(d i*r k i)) =
      η * fderiv ℝ (fderiv ℝ φ) z (r k) (D k) + a k * fderiv ℝ φ z (D k) := by
    rw [← scalar_sum _ (D k) η,← scalar_sum _ (D k) (a k),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq]
    ring
  rw [Finset.sum_sub_distrib,scalar_sum,Finset.sum_comm]
  simp_rw [row]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,rate,mul_sub,sub_add_eq_sub_sub]

end SpatialRDAttractor.Entry
