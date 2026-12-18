module

public import SpatialRelaxation.NeumannMap

@[expose] public section

open Real

namespace SpatialRDAttractor.Entry

/-- A uniform linear bound for the modal deficit, usable when the
diffusion budget is large compared with the entropy. -/
theorem neumann_large {J S : Type*} [Fintype S]
    (B : J → (S → ℝ) →ₗ[ℝ] (S → ℝ)) (s : Finset J) (r : ℝ) {M : ℝ} (mp : 0 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (H : ℝ) (Y : J → S → ℝ), 0 ≤ H →
      (∀ j ∈ s, ∀ i, |Y j i| ≤ M*√H) →
      2*r*H - (∑ j ∈ s, (r*(∑ i, (Y j i)^2) + ∑ i, Y j i*B j (Y j) i)) ≤ 4*A*H := by
  choose D dp bound using fun j => linear_cost (B j) (fun _ => M) (fun _ => mp)
  let C := fun j i => |r| * M^2 + M*D j i
  let K := ∑ j ∈ s, ∑ i, C j i
  refine ⟨(2*|r|+|K|+1)/4,by positivity,?_⟩
  intro H Y hp hy
  have cost (j) (hj : j ∈ s) (i) :
      -(r*(Y j i)^2 + Y j i*B j (Y j) i) ≤ C j i * H := by
    have a := pow_le_pow_left₀ (abs_nonneg _) (hy j hj i) 2
    rw [sq_abs,mul_pow,sq_sqrt hp] at a
    have d := mul_le_mul (hy j hj i) (bound j (Y j) _ (hy j hj) i)
      (abs_nonneg _) (by positivity)
    rw [mul_mul_mul_comm M _ (D j i),← sq,sq_sqrt hp] at d
    refine (neg_le_abs _).trans ((abs_add_le _ _).trans ?_)
    unfold C
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Y j i)),add_mul,mul_assoc |r|]
    exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _)) d
  have total : -(∑ j ∈ s, (r*(∑ i, (Y j i)^2) + ∑ i, Y j i*B j (Y j) i)) ≤ K*H := by
    unfold K
    rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_neg_distrib,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => cost j hj i
  rw [sub_eq_add_neg]
  refine (add_le_add le_rfl total).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [le_abs_self r,le_abs_self K]) hp

end SpatialRDAttractor.Entry
