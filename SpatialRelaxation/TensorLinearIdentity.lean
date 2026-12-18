module

public import SpatialRelaxation.EulerLinear
public import SpatialRelaxation.TensorSlab
public import SpatialRelaxation.TensorTest

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The tensor and transport terms can be combined into one flux pairing
for every square-integrable vector field. -/
theorem TensorSlab.pair_flux {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {lo hi B : ℝ}
    (C : TensorSlab U S lo hi B) (i : S) (u : neumannForm U)
    {r : (Fin n → ℝ) → Fin n → ℝ}
    (hr : ∀ k, MemLp (fun x => r x k) 2 (domainMeasure U)) :
    let F := fun x k => ((∑ l, C.A x i k l * u.val.snd l x) -
      C.b x k * formInclusion U u x) * r x k
    Integrable (fun x => ∑ k, F x k) (domainMeasure U) ∧
    (∫ x, ∑ k, F x k ∂domainMeasure U) =
      (∑ k, ∑ l, ∫ x, C.A x i k l * u.val.snd l x * r x k ∂domainMeasure U) -
      ∑ k, ∫ x, C.b x k * formInclusion U u x * r x k ∂domainMeasure U := by
  intro F
  let D := fun k l x => C.A x i k l * u.val.snd l x * r x k
  let G := fun k x => C.b x k * formInclusion U u x * r x k
  have id (k l) (_ : l ∈ Finset.univ) : Integrable (D k l) (domainMeasure U) := by
    have m : Measurable (fun x => C.A x i k l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp C.ma))
    unfold D
    simp_rw [mul_assoc]
    exact ((Lp.memLp (u.val.snd l)).integrable_mul (hr k)).bdd_mul (c := hi)
      m.aestronglyMeasurable (C.ha.mono fun _ h => h.coeff_le i k l)
  have ig (k) : Integrable (G k) (domainMeasure U) := by
    unfold G
    simp_rw [mul_assoc]
    exact ((Lp.memLp (formInclusion U u)).integrable_mul (hr k)).bdd_mul (c := B)
      ((measurable_pi_apply k).comp C.mb).aestronglyMeasurable (C.hb.mono fun _ h => h k)
  have eq (k x) : F x k = (∑ l, D k l x) - G k x := by
    unfold F D G
    rw [sub_mul,Finset.sum_mul]
  have hiF (k) (_ : k ∈ Finset.univ) : Integrable (fun x => F x k) (domainMeasure U) := by
    simp_rw [eq]
    exact (integrable_finsetSum _ (id k)).sub (ig k)
  refine ⟨integrable_finsetSum _ hiF,?_⟩
  rw [integral_finsetSum _ hiF,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [eq]
  rw [integral_sub (integrable_finsetSum _ (id k)) (ig k),integral_finsetSum _ (id k)]

/-- The signed diffusion identity, with the derivative of the spatial test
and the Hessian of the concentration test both explicit. -/
theorem tensor_linear_identity {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ} {lo hi B : ℝ}
    (C : TensorSlab U S lo hi B)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (i : S)
    (g : S → neumannForm U) {f : DomainL2 U} {t : ℝ} (e : TensorStep t C.A C.b i f (g i))
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    {M : ℝ} (vb : ∀ᵐ x ∂domainMeasure U, |v x| ≤ M) :
    let w := fun x j => formInclusion U (g j) x
    let p := fun x k j => (g j).val.snd k x
    let H := fun x k => ((∑ l, C.A x i k l * p x l i) - C.b x k * w x i) * (a x k * fderiv ℝ φ (w x) (Pi.single i 1) +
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
  have pair := C.pair_flux i (g i) test.2.1
  refine ⟨?_,pair.1,?_⟩
  · simp_rw [sub_mul]
    exact fi.sub wi
  have ef := e.test test
  rw [← pair.2] at ef
  change (∫ x, w x i * (v x * F (w x)) ∂domainMeasure U) +
    t*(∫ x, ∑ k, H x k ∂domainMeasure U) = ∫ x, f x * (v x * F (w x)) ∂domainMeasure U at ef
  change (∫ x, (f x-w x i)*(v x * F (w x)) ∂domainMeasure U) = _
  simp_rw [sub_mul]
  rw [integral_sub fi wi,← ef,add_sub_cancel_left]

end SpatialRDAttractor.Entry


