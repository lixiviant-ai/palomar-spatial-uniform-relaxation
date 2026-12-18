module

public import SpatialRelaxation.EulerCapPlateau
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
open Set Metric
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- A large coordinate stays large during the plateau interpolation.
The test is constant on that half-space, even if its values on other
components of the complement of the derivative support differ. -/
theorem euler_plateau_outer {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ (z : S → ℝ) (i : S), A ≤ z i →
        fderiv ℝ φ z = 0 ∧ fderiv ℝ (fderiv ℝ φ) z = 0) ∧
      ∀ R > max 0 (Real.log (1+(Fintype.card S : ℝ)*A)), ∀ z : S → ℝ,
        (∀ i, 0 ≤ z i) → φ (eulerPlateau A R z) = φ z := by
  obtain ⟨B,hB⟩ := kg.isBounded.subset_closedBall 0
  let A := |B|+1
  have outer (z : S → ℝ) (i : S) (hi : A ≤ z i) :
      fderiv ℝ φ z = 0 ∧ fderiv ℝ (fderiv ℝ φ) z = 0 := by
    have out : z ∉ tsupport (fderiv ℝ φ) := by
      intro hz
      have le : ‖z‖ ≤ B := mem_closedBall_zero_iff.mp (hB hz)
      have zi : z i ≤ ‖z‖ := (le_abs_self _).trans (norm_le_pi_norm z i)
      exact ((le_abs_self B).trans_lt (lt_add_one _)).not_ge (hi.trans (zi.trans le))
    exact ⟨image_eq_zero_of_notMem_tsupport out,fderiv_of_notMem_tsupport ℝ out⟩
  refine ⟨A,le_add_of_nonneg_left (abs_nonneg _),outer,?_⟩
  intro R hr z nn
  by_cases ub : ∀ i, z i ≤ A
  · rw [(eulerPlateau_eq hr nn ub).eq_of_nhds]
    rfl
  obtain ⟨i,hi⟩ := not_forall.mp ub
  have zi := le_of_not_ge hi
  have cs : Convex ℝ {x : S → ℝ | A ≤ x i} := by
    intro x hx y hy a b ha hb hab
    change A ≤ a*x i + b*y i
    calc
      A = a*A + b*A := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have bd (x : S → ℝ) (hx : A ≤ x i) : ‖fderiv ℝ φ x‖ ≤ 0 := by
    rw [(outer x i hx).1,norm_zero]
  have d := cs.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => sm.differentiable (by simp) x) bd (x := z) (y := eulerPlateau A R z)
    zi (eulerPlateau_ge R zi)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at d
  exact d

end SpatialRDAttractor.Entry
