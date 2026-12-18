module

public import SpatialRelaxation.EulerHessianError
public import SpatialRelaxation.TensorBoundCore

@[expose] public section
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*} {lo hi : ℝ} {A : S → Fin n → Fin n → ℝ}

private theorem tensor_rows_square (ha : Elliptic lo hi A) (i : S) (v : Fin n → ℝ) :
    (∑ k, (∑ l, A i k l * v l)^2) ≤ (n:ℝ)^2*hi^2 * ∑ l, v l ^ 2 := by
  calc
    _ ≤ ∑ _k : Fin n, ((n:ℝ)*hi^2 * ∑ l, v l ^ 2) := by
      refine Finset.sum_le_sum fun k _ => (Finset.sum_mul_sq_le_sq_mul_sq _ (A i k) v).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have e (l) (_ : l ∈ Finset.univ) : (A i k l)^2 ≤ hi^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha.coeff_le i k l) 2
      simpa using Finset.sum_le_sum e
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

/-- Group the species before estimating the Hessian. The weight of each
species is constant across spatial coordinates, so the row estimate
applies before summing the weighted costs. -/
theorem tensor_hessian_error [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ} {B : ℝ}
    (bp : 0 ≤ B) (bound : ∀ z p r : S → ℝ, (∀ i, 0 ≤ z i) →
      |fderiv ℝ (fderiv ℝ φ) z p r| ≤ B * (floorSum z p + floorSum z r))
    (ha : Elliptic lo hi A) (z : S → ℝ) (p : Fin n → S → ℝ) (nn : ∀ i, 0 ≤ z i) :
    |∑ k, ∑ i, (∑ l, A i k l * p l i) * fderiv ℝ (fderiv ℝ φ) z (p k) (Pi.single i 1)| ≤
      B*(1+(n:ℝ)^2*hi^2)*∑ k, floorSum z (p k) := by
  let r := fun k i => ∑ l, A i k l * p l i
  have cost : (∑ k, floorSum z (r k)) ≤ (n:ℝ)^2*hi^2 * ∑ k, floorSum z (p k) := by
    unfold floorSum
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_div,← Finset.sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (tensor_rows_square ha i (fun l => p l i))
      (add_nonneg (nn i) one_pos.le)
  have row (k) (L : (S → ℝ) →L[ℝ] ℝ) :
      (∑ i, (∑ l, A i k l * p l i) * L (Pi.single i 1)) = L (r k) := by
    have e : r k = ∑ i, r k i • (Pi.single i (1:ℝ) : S → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [e,map_sum]
    exact Finset.sum_congr rfl fun i _ => (L.map_smul (r k i) (Pi.single i 1)).symm
  simp_rw [row]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => bound z (p k) (r k) nn)).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_assoc B,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right cost _) bp

end SpatialRDAttractor.Entry
