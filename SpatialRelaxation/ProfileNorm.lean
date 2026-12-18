module

public import SpatialRelaxation.ProfileLeading

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

theorem profile_norm {S J : Type*} [Fintype S] (s : Finset J)
    (M : J → ℝ) (mp : ∀ j, 0 < M j) {A C : ℝ} (ap : 0 < A) (cp : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (Y Z : J → S → ℝ) (x y : ℝ), 0 ≤ y → y ≤ x →
      (∀ j ∈ s, ∀ i, |Y j i| ≤ M j*(A*x)) →
      (∀ j ∈ s, ∀ i, |Y j i-Z j i| ≤ C*y) →
      |(∑ j ∈ s, ∑ i, Y j i^2) - (∑ j ∈ s, ∑ i, Z j i^2)| ≤ D*(x*y) := by
  let L := fun j => (2*M j*A+C)*C
  have lp (j) : 0 ≤ L j := by have := mp j; unfold L; positivity
  let K := ∑ j ∈ s, ∑ _i : S, L j
  have kn : 0 ≤ K := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => lp j
  refine ⟨K+1,by positivity,?_⟩
  intro Y Z x y yp yx size diff
  have xp := yp.trans yx
  refine le_trans (b := K*(x*y)) ?_
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg xp yp))
  unfold K
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : |Y j i+Z j i| ≤ (2*M j*A+C)*x := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp (size j hj i)).1,(abs_le.mp (size j hj i)).2,
      (abs_le.mp (diff j hj i)).1,(abs_le.mp (diff j hj i)).2,
      mul_le_mul_of_nonneg_left yx cp.le]
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul h (diff j hj i) (abs_nonneg _) (le_trans (abs_nonneg _) h)).trans_eq
    (by unfold L; ring)

end SpatialRDAttractor.Entry

