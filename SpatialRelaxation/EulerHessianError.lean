module

public import SpatialRelaxation.EulerFlux

@[expose] public section
namespace SpatialRDAttractor.Entry

/-- Combine the species directions into one diffusion-weighted vector
before estimating the Hessian, so the bound is independent of species count. -/
theorem euler_hessian_error {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {B D : ℝ} {d : S → ℝ}
    (bp : 0 ≤ B) (bound : ∀ z p r : S → ℝ, (∀ i, 0 ≤ z i) →
      |fderiv ℝ (fderiv ℝ φ) z p r| ≤ B*(floorSum z p + floorSum z r))
    (dn : ∀ i, 0 ≤ d i) (db : ∀ i, d i ≤ D)
    (z : S → ℝ) (p : Fin n → S → ℝ) (nn : ∀ i, 0 ≤ z i) :
    |∑ k, ∑ i, d i * p k i * fderiv ℝ (fderiv ℝ φ) z (p k) (Pi.single i 1)| ≤
      B*(1+D^2)*∑ k, floorSum z (p k) := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  let r := fun i => d i * p k i
  have hr : r = ∑ i, r i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have e (L : (S → ℝ) →L[ℝ] ℝ) : (∑ i, d i * p k i * L (Pi.single i 1)) = L r := by
    conv_rhs => rw [hr,map_sum]
    exact Finset.sum_congr rfl fun i _ => (L.map_smul (r i) (Pi.single i 1)).symm
  have cost : floorSum z r ≤ D^2 * floorSum z (p k) := by
    unfold floorSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold r
    rw [mul_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dn i) (db i) 2) (sq_nonneg _))
      (add_nonneg (nn i) one_pos.le)
  rw [e,mul_assoc B,add_mul,one_mul]
  exact (bound z (p k) r nn).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right cost _) bp)

end SpatialRDAttractor.Entry
