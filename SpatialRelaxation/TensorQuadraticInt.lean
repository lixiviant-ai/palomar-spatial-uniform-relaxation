module

public import SpatialRelaxation.TensorDriftAlgebra
public import SpatialRelaxation.NeumannProductLimit

@[expose] public section
open MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The diffusion row belongs to L² by boundedness of the coefficients.
The other L² factor is the gradient of a partial derivative of the test,
obtained by the Sobolev chain rule. -/
theorem tensor_quadratic_int {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ} {lo hi R : ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (C : TensorSlab U S lo hi R)
    (g : S → neumannForm U) : Integrable (tensorDiffPart C φ g) (domainMeasure U) := by
  let z := fun x i => formInclusion U (g i) x
  let p := fun x k i => (g i).val.snd k x
  refine integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun i _ => ?_
  have row : MemLp (fun x => ∑ l, C.A x i k l * p x l i) 2 (domainMeasure U) := by
    refine memLp_finsetSum Finset.univ fun l _ => ?_
    have m : Measurable (fun x => C.A x i k l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp C.ma))
    exact bounded_mul_L2 m.aestronglyMeasurable (C.ha.mono fun _ h => h.coeff_le i k l)
      (Lp.memLp ((g i).val.snd l))
  let F := fun y => fderiv ℝ φ y (Pi.single i 1)
  have sd : ContDiff ℝ 1 (fderiv ℝ φ) := sm.fderiv_right (by simp)
  have sf : ContDiff ℝ 1 F := sd.clm_apply contDiff_const
  have chain := form_vector_chain (v := z) (p := p) (fun j => form_gradient (g j)) sf
    (kg.fderiv_apply ℝ (Pi.single i 1))
  have dF (y r : S → ℝ) : fderiv ℝ F y r =
      fderiv ℝ (fderiv ℝ φ) y r (Pi.single i 1) := by
    unfold F
    rw [fderiv_clm_apply (sd.differentiable one_ne_zero y)
      (differentiableAt_const (Pi.single i 1))]
    simp
  have col : MemLp (fun x => fderiv ℝ (fderiv ℝ φ) (z x) (p x k) (Pi.single i 1)) 2
      (domainMeasure U) := by
    simpa only [dF] using chain.2.1 k
  exact row.integrable_mul col

end SpatialRDAttractor.Entry
