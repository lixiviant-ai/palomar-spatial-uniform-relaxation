module

public import SpatialRelaxation.ProfileShape
public import SpatialRelaxation.NeumannBound

@[expose] public section

open MeasureTheory Real

namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S] {q : S → ℝ}
    (b : NeumannBasis U)

theorem synthesis_bound (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i)
    (s : Finset b.ι) (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : b.ι → S → ℝ) (H : ℝ), 0 ≤ H →
      (∀ j ∈ s, ∀ i, |Y j i| ≤ M j * H) →
      ∀ᵐ x ∂domainMeasure U, ∀ i, |b.synthesis s Y x i / √(q i)| ≤ C*H := by
  choose L lp bound using b.bounded op bd ne lip
  let P := ∑ j ∈ s, L j * M j
  have pn : 0 ≤ P := Finset.sum_nonneg fun j _ => (mul_pos (lp j) (mp j)).le
  let Q := ∑ i, (√(q i))⁻¹
  have qn : 0 ≤ Q := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (sqrt_nonneg _)
  refine ⟨P*Q + 1,by positivity,?_⟩
  intro Y H hp size
  filter_upwards [ae_all_iff.mpr (fun j : s => bound j.val)] with x hx
  intro i
  have h : |b.synthesis s Y x i| ≤ P*H := by
    unfold synthesis P
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have sign : |b.shapeSign j| = 1 := by
      rw [← sqrt_sq_eq_abs,b.shapeSign_sq,sqrt_one]
    rw [abs_mul,abs_mul,sign,one_mul,mul_assoc]
    exact mul_le_mul (hx ⟨j,hj⟩) (size j hj i) (abs_nonneg _) (lp j).le
  have qi : (√(q i))⁻¹ ≤ Q := Finset.single_le_sum
    (f := fun i => (√(q i))⁻¹) (fun _ _ => inv_nonneg.mpr (sqrt_nonneg _)) (Finset.mem_univ i)
  rw [abs_div,abs_of_pos (sqrt_pos.mpr (hq i)),div_eq_mul_inv,add_mul]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [mul_right_comm P Q H]
  exact mul_le_mul h qi (inv_nonneg.mpr (sqrt_nonneg _)) (mul_nonneg pn hp)

end SpatialRDAttractor.Entry.NeumannBasis

