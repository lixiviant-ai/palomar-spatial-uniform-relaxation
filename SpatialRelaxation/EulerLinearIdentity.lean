module

public import SpatialRelaxation.EulerLinear

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The signed diffusion identity, with the derivative of the spatial test
and the Hessian of the concentration test both explicit. -/
theorem euler_linear_identity {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (i : S)
    (g : S → neumannForm U) {f : DomainL2 U} {t : ℝ} (e : EulerStep t f (g i))
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    {M : ℝ} (vb : ∀ᵐ x ∂domainMeasure U, |v x| ≤ M) :
    let w := fun x j => formInclusion U (g j) x
    let p := fun x k j => (g j).val.snd k x
    let H := fun x k => p x k i * (a x k * fderiv ℝ φ (w x) (Pi.single i 1) +
      v x * fderiv ℝ (fderiv ℝ φ) (w x) (p x k) (Pi.single i 1))
    Integrable (fun x => (f x - w x i)*(v x * fderiv ℝ φ (w x) (Pi.single i 1))) (domainMeasure U) ∧
    Integrable (fun x => ∑ k, H x k) (domainMeasure U) ∧
    (∫ x, (f x - w x i)*(v x * fderiv ℝ φ (w x) (Pi.single i 1)) ∂domainMeasure U) =
      t*(∫ x, ∑ k, H x k ∂domainMeasure U) := by
  intro w p H
  let F := fun z => fderiv ℝ φ z (Pi.single i 1)
  have dF (z r : S → ℝ) : fderiv ℝ F z r =
      fderiv ℝ (fderiv ℝ φ) z r (Pi.single i 1) := by
    have sd : ContDiff ℝ 1 (fderiv ℝ φ) := sm.fderiv_right (by simp)
    unfold F
    rw [fderiv_clm_apply (sd.differentiable one_ne_zero z)
      (differentiableAt_const (Pi.single i 1))]
    simp
  have test := euler_chain sm kg g hv vb i
  change SobolevGradient (domainMeasure U) (fun x => v x * F (w x))
    (fun x k => a x k * F (w x) + v x * fderiv ℝ F (w x) (p x k)) at test
  simp only [dF] at test
  have fi : Integrable (fun x => f x * (v x * F (w x))) (domainMeasure U) :=
    (Lp.memLp f).integrable_mul test.1
  have wi : Integrable (fun x => w x i * (v x * F (w x))) (domainMeasure U) :=
    (Lp.memLp (formInclusion U (g i))).integrable_mul test.1
  refine ⟨?_,?_,?_⟩
  · simp_rw [sub_mul]
    exact fi.sub wi
  · exact integrable_finsetSum Finset.univ fun k _ =>
      (Lp.memLp ((g i).val.snd k)).integrable_mul (test.2.1 k)
  have ef := e.test test
  change (∫ x, w x i * (v x * F (w x)) ∂domainMeasure U) +
    t*(∫ x, ∑ k, H x k ∂domainMeasure U) = ∫ x, f x * (v x * F (w x)) ∂domainMeasure U at ef
  change (∫ x, (f x-w x i)*(v x * F (w x)) ∂domainMeasure U) = _
  simp_rw [sub_mul]
  rw [integral_sub fi wi,← ef,add_sub_cancel_left]

end SpatialRDAttractor.Entry
