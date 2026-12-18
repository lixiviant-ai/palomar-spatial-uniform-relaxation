module

public import SpatialRelaxation.EulerChain

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- In the derivative of Dφ(z)z − φ(z), the two first-order terms cancel.
The remaining Hessian term is the spatial derivative in the drift test. -/
theorem tensor_drift_chain {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (g : S → neumannForm U)
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    {M : ℝ} (bv : ∀ᵐ x ∂domainMeasure U, |v x| ≤ M) :
    let w := fun x j => formInclusion U (g j) x
    let p := fun x k j => (g j).val.snd k x
    let F := fun z => fderiv ℝ φ z z - φ z
    SobolevGradient (domainMeasure U) (fun x => v x * F (w x))
      (fun x k => a x k * F (w x) + v x * fderiv ℝ (fderiv ℝ φ) (w x) (p x k) (w x)) := by
  intro w p F
  have sd := sm.fderiv_right (m := 1) (by simp)
  have sf : ContDiff ℝ 1 F := (sd.clm_apply contDiff_id).sub (sm.of_le (by simp))
  have kd : HasCompactSupport (fun z => fderiv ℝ φ z z) := by
    apply HasCompactSupport.of_support_subset_isCompact (kg.fderiv ℝ)
    intro z hz
    by_contra h
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
    exact hz (by simp [e])
  have kf : HasCompactSupport F := kd.sub kg
  obtain ⟨L,b⟩ := kf.exists_bound_of_continuous sf.continuous
  have bf : ∀ᵐ x ∂domainMeasure U, |F (w x)| ≤ L := Filter.Eventually.of_forall fun x => b _
  have df (z r : S → ℝ) : fderiv ℝ F z r = fderiv ℝ (fderiv ℝ φ) z r z := by
    have d := ((sd.differentiable one_ne_zero z).hasFDerivAt.clm_apply
      (hasFDerivAt_id (𝕜 := ℝ) z)).sub (sm.differentiable (by simp) z).hasFDerivAt
    simpa [F,add_comm] using! DFunLike.congr_fun d.fderiv r
  have h := form_vector_chain (v := w) (p := p) (fun j => form_gradient (g j)) sf kf
  have eq (x k) : v x * fderiv ℝ F (w x) (p x k) + F (w x) * a x k =
      a x k * F (w x) + v x * fderiv ℝ (fderiv ℝ φ) (w x) (p x k) (w x) := by
    rw [df,add_comm,mul_comm (F (w x))]
  simpa only [eq] using hv.product h bv bf

end SpatialRDAttractor.Entry
