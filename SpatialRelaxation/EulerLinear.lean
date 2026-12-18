module

public import SpatialRelaxation.EulerDensity
public import SpatialRelaxation.EulerChain

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ} {M : ℝ}

theorem euler_linear (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mp : 0 ≤ M) (i : S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : S → neumannForm U) (f : DomainL2 U) (t : ℝ),
    0 < t → EulerStep t f (g i) →
    (∀ᵐ x ∂domainMeasure U, ∀ j, 0 ≤ formInclusion U (g j) x) →
    ∀ (v : (Fin n → ℝ) → ℝ) (a : (Fin n → ℝ) → Fin n → ℝ),
    SobolevGradient (domainMeasure U) v a →
    (∀ᵐ x ∂domainMeasure U, |v x| ≤ M) →
    let w := fun x j => formInclusion U (g j) x
    |∫ x, (f x - w x i)*(v x * fderiv ℝ φ (w x) (Pi.single i 1)) ∂domainMeasure U| ≤
      t*(C*((∫ x, ∑ k, (a x k)^2 ∂domainMeasure U) + ∑ j, eulerCost (g j) 1)) := by
  let F := fun z => fderiv ℝ φ z (Pi.single i 1)
  have sf : ContDiff ℝ 1 F :=
    (sm.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  obtain ⟨C,cp,b⟩ := euler_flux sf (kg.fderiv_apply ℝ (Pi.single i 1)) mp
  refine ⟨C,cp,?_⟩
  intro g f t tp e nn v a hv vb w
  let p := fun x k j => (g j).val.snd k x
  let H := fun x k => p x k i * (a x k * F (w x) + v x * fderiv ℝ F (w x) (p x k))
  have upper : |∫ x, ∑ k, H x k ∂domainMeasure U| ≤
      C*((∫ x, ∑ k, (a x k)^2 ∂domainMeasure U) + ∑ j, eulerCost (g j) 1) := by
    refine euler_integrate g nn hv ?_
    filter_upwards [nn,vb] with x hx hy k
    exact b (w x) (p x k) i (a x k) (v x) hx hy
  have test := euler_chain sm kg g hv vb i
  have ef := e.test test
  have fi : Integrable (fun x => f x * (v x * F (w x))) (domainMeasure U) :=
    (Lp.memLp f).integrable_mul test.1
  have wi : Integrable (fun x => w x i * (v x * F (w x))) (domainMeasure U) :=
    (Lp.memLp (formInclusion U (g i))).integrable_mul test.1
  change (∫ x, w x i * (v x * F (w x)) ∂domainMeasure U) +
    t*(∫ x, ∑ k, H x k ∂domainMeasure U) = ∫ x, f x * (v x * F (w x)) ∂domainMeasure U at ef
  change |∫ x, (f x-w x i)*(v x * F (w x)) ∂domainMeasure U| ≤ _
  simp_rw [sub_mul]
  rw [integral_sub fi wi,← ef,add_sub_cancel_left,abs_mul,abs_of_pos tp]
  exact mul_le_mul_of_nonneg_left upper tp.le

end SpatialRDAttractor.Entry
