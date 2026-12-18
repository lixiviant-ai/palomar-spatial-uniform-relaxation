module

public import SpatialRelaxation.EulerDensity
public import SpatialRelaxation.NeumannChainBase
public import SpatialRelaxation.NeumannFormEnergy

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}

/-- The gradient of a compact renormalization costs only the weighted
diffusion budget. The support radius controls the denominator on every
point where the derivative may be nonzero. -/
theorem euler_spatial (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : S → neumannForm U,
      (∀ᵐ x ∂domainMeasure U, ∀ j, 0 ≤ formInclusion U (g j) x) →
      ∃ p, SobolevGradient (domainMeasure U)
          (fun x => φ (fun j => formInclusion U (g j) x)) p ∧
        (∫ x, ∑ k, (p x k)^2 ∂domainMeasure U) ≤ C*(∑ j, eulerCost (g j) 1) := by
  have sf : ContDiff ℝ 1 φ := sm.of_le (by simp)
  obtain ⟨R,hr⟩ := kg.isBounded.subset_closedBall 0
  obtain ⟨B,hb⟩ := (kg.fderiv ℝ).exists_bound_of_continuous (sf.continuous_fderiv one_ne_zero)
  let C := (B^2+1)*(|R|+1)
  have cp : 0 < C := by unfold C; positivity
  have bound (z v : S → ℝ) (nn : ∀ j, 0 ≤ z j) :
      (fderiv ℝ φ z v)^2 ≤ C*floorSum z v := by
    have pos := floorSum_nonneg nn v
    by_cases hz : z ∈ tsupport φ
    · have zr : ‖z‖ ≤ |R| :=
        (mem_closedBall_zero_iff.mp (hr hz)).trans (le_abs_self _)
      have v2 := (floorSum_bound nn v).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left zr 1) pos)
      have d : |fderiv ℝ φ z v| ≤ B*‖v‖ :=
        ((fderiv ℝ φ z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
      have d2 := pow_le_pow_left₀ (abs_nonneg _) d 2
      rw [sq_abs,mul_pow] at d2
      unfold C
      rw [mul_assoc]
      exact d2.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) v2 (sq_nonneg _)
        (by positivity))
    have eq := notMem_tsupport_iff_eventuallyEq.mp hz
    have der : fderiv ℝ φ z = 0 := by rw [eq.fderiv_eq]; simp
    rw [der]
    simpa only [zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0)] using mul_nonneg cp.le pos
  refine ⟨C,cp,?_⟩
  intro g nn
  let w := fun x j => formInclusion U (g j) x
  let v := fun x k j => (g j).val.snd k x
  let p := fun x k => fderiv ℝ φ (w x) (v x k)
  have grad := form_vector_chain (v := w) (p := v) (fun j => form_gradient (g j)) sf kg
  refine ⟨p,grad,?_⟩
  obtain ⟨ig,eq⟩ := euler_density g nn
  rw [← eq,← integral_const_mul]
  have ip : Integrable (fun x => ∑ k, (p x k)^2) (domainMeasure U) :=
    integrable_finsetSum _ fun k _ => (grad.2.1 k).integrable_sq
  refine integral_mono_ae ip (ig.const_mul C) ?_
  filter_upwards [nn] with x hx
  unfold eulerDensity
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => bound (w x) (v x k) hx

end SpatialRDAttractor.Entry

