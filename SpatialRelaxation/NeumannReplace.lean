module

public import SpatialRelaxation.NeumannStatic
public import SpatialRelaxation.NeumannMap

/-! Stability of the retained quadratic terms under a perturbation of order H. -/

@[expose] public section

open Real

namespace SpatialRDAttractor.Entry

theorem rootOrder_cubic {n : ℕ} {H : ℝ} (hp : 0 ≤ H) (hu : H ≤ 1) :
    H*√H ≤ H^rootOrder n := by
  rcases hp.eq_or_lt with h|hp
  · rw [← h,zero_mul]
    exact Real.rpow_nonneg le_rfl _
  rw [sqrt_eq_rpow, show H*H^((1:ℝ)/2) = H^((1:ℝ)+1/2) by
    rw [Real.rpow_add hp,Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_ge hp hu (by linarith [(rootOrder_bounds n).2])

private theorem product_replace {n : ℕ} {H M D y w v d : ℝ}
    (hp : 0 ≤ H) (hu : H ≤ 1) (mp : 0 < M) (dp : 0 < D)
    (hy : |y| ≤ M*√H) (hw : |w| ≤ M*H) (hv : |v| ≤ D*√H) (hd : |d| ≤ D*H) :
    (y-w)*(v-d) - 3*M*D*H^rootOrder n ≤ y*v := by
  have a : -(w*v) ≤ M*D*H^rootOrder n := calc
    _ ≤ |w*v| := neg_le_abs _
    _ ≤ (M*H)*(D*√H) := by rw [abs_mul]; exact mul_le_mul hw hv (abs_nonneg _) (by positivity)
    _ = M*D*(H*√H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rootOrder_cubic hp hu) (by positivity)
  have b : -(y*d) ≤ M*D*H^rootOrder n := calc
    _ ≤ |y*d| := neg_le_abs _
    _ ≤ (M*√H)*(D*H) := by rw [abs_mul]; exact mul_le_mul hy hd (abs_nonneg _) (by positivity)
    _ = M*D*(H*√H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rootOrder_cubic hp hu) (by positivity)
  have c : w*d ≤ M*D*H^rootOrder n := calc
    _ ≤ |w*d| := le_abs_self _
    _ ≤ (M*H)*(D*H) := by rw [abs_mul]; exact mul_le_mul hw hd (abs_nonneg _) (by positivity)
    _ = M*D*H^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rootOrder_square hp hu) (by positivity)
  linarith only [a,b,c]

variable {J S : Type*} [Fintype S]

theorem quadratic_replace (B : J → (S → ℝ) →ₗ[ℝ] (S → ℝ)) (s : Finset J)
    (r : ℝ) {M : ℝ} (mp : 0 < M) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℝ, 0 ≤ H → H ≤ 1 → ∀ Y m : J → S → ℝ,
      (∀ j ∈ s, ∀ i, |Y j i| ≤ M*√H) → (∀ j ∈ s, ∀ i, |Y j i - 2*m j i| ≤ M*H) →
      4*(∑ j ∈ s, (r*(∑ i, m j i^2) + ∑ i, m j i*B j (m j) i)) - K*H^rootOrder n ≤
        ∑ j ∈ s, (r*(∑ i, Y j i^2) + ∑ i, Y j i*B j (Y j) i) := by
  let P (j) : (S → ℝ) →ₗ[ℝ] (S → ℝ) := r • LinearMap.id + B j
  choose D dp cost using fun j => linear_cost (P j) (fun _ => M) (fun _ => mp)
  let K := ∑ j ∈ s, ∑ i, 3*M*D j i
  have kp : 0 ≤ K := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (dp j i).le
  refine ⟨K+1,by positivity,?_⟩
  intro H hp hu Y m y err
  have q (j : J) (x : S → ℝ) :
      r*(∑ i, x i^2) + (∑ i, x i*B j x i) = ∑ i, x i * P j x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hp (rootOrder n))) _) ?_
  unfold K
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [q,q,Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  let w := Y j - (2:ℝ) • m j
  have ew : ∀ i, |w i| ≤ M*H := err j hj
  refine Finset.sum_le_sum fun i _ => ?_
  have e := product_replace (n := n) hp hu mp (dp j i) (y j hj i) (ew i)
    (cost j _ _ (y j hj) i) (cost j _ _ ew i)
  simp only [w,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_sub_cancel] at e
  linarith only [e]

end SpatialRDAttractor.Entry

