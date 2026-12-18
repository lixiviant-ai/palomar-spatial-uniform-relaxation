module

public import SpatialRelaxation.NeumannEvolution

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [Fintype E] (N : Network S E)
    {φ : (S → ℝ) → ℝ}

theorem rate_zero (n : ℕ) (z : S → ℝ) (A : S → Fin n → Fin n → ℝ) :
    rate N φ z 0 A = fderiv ℝ φ z (N.field z) := by
  have h : gradient z (0 : Fin n → S → ℝ) = 0 := by ext; simp [gradient]
  simp [rate,h]

/-- Rescaling the weak root gradient removes the additive constant
in the compact-test rate estimate for its Hessian part. -/
theorem rate_hessian_bound (n : ℕ) (M : ℝ) (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : S → ℝ) (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ),
      ‖A‖ ≤ M → |rate N φ z p A - fderiv ℝ φ z (N.field z)| ≤ C * ‖p‖^2 := by
  obtain ⟨C,cp,bd⟩ := rate_bound (n := n) N φ sm (kg.fderiv ℝ) M
  refine ⟨3*C,by positivity,?_⟩
  intro z p A ha
  rw [← rate_zero N n z A]
  by_cases hp : p = 0
  · subst p; simp
  let v := ‖p‖⁻¹ • p
  have nv : ‖v‖ = 1 := by
    rw [show v = ‖p‖⁻¹ • p from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
  have r := rate_scale N φ z A v ‖p‖
  have eq : ‖p‖ • v = p := smul_inv_smul₀ (norm_ne_zero_iff.mpr hp) p
  rw [eq] at r
  have e : |rate N φ z v A - rate N φ z 0 A| ≤ 3*C := by
    refine (abs_sub _ _).trans ((add_le_add (bd z v A ha) (bd z 0 A ha)).trans ?_)
    rw [nv,norm_zero]
    linarith
  rw [r,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (3*C)]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg _)

end SpatialRDAttractor.Entry

