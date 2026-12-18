module

public import SpatialRelaxation.TensorDriftChain
public import SpatialRelaxation.TensorDriftAlgebra

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}
    {lo hi R M τ : ℝ} {C : TensorSlab U S lo hi R}

omit [Fintype S] [DecidableEq S] in
theorem TensorSlab.div_test (Z : TensorSlab U S lo hi R)
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a) :
    Integrable (fun x => ∑ k, Z.b x k * a x k) (domainMeasure U) ∧
    (∫ x, ∑ k, Z.b x k * a x k ∂domainMeasure U) = 0 := by
  obtain ⟨w,_,hw⟩ := hv.exists_form
  have it (k : Fin n) (_ : k ∈ Finset.univ) :
      Integrable (fun x => Z.b x k * a x k) (domainMeasure U) := by
    refine ((hv.2.1 k).integrable one_le_two).bdd_mul (c := R)
      ((measurable_pi_apply k).comp Z.mb).aestronglyMeasurable ?_
    exact Z.hb.mono fun x hx => hx k
  refine ⟨integrable_finsetSum _ it,?_⟩
  rw [integral_finsetSum _ it,← Z.div w]
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
  filter_upwards [hw k] with x hx
  rw [hx]

theorem TensorPair.transport {v w : EulerProfile U S} {Φ : (S → ℝ) → ℝ → S → ℝ}
    {g : S → neumannForm U} (pair : TensorPair C τ Φ v w g)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {η : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) η a)
    (vb : ∀ᵐ x ∂domainMeasure U, |η x| ≤ M) :
    let L := fun x => η x * fderiv ℝ φ (w.val x) (Φ (v.val x) τ-w.val x)
    let T := fun x => tensorFirstPart C φ g a x + η x * tensorDiffPart C φ g x
    Integrable L (domainMeasure U) ∧ Integrable T (domainMeasure U) ∧
    (∫ x, L x ∂domainMeasure U) = τ * ∫ x, T x ∂domainMeasure U := by
  intro L T
  obtain ⟨il,it,eq⟩ := pair.signed sm kg hv vb
  obtain ⟨id,zero⟩ := C.div_test (tensor_drift_chain sm kg g hv vb)
  have h := it.add id
  have e := integral_add' it id
  rw [zero,add_zero] at e
  simp only [Pi.add_def,tensor_drift_algebra] at e h
  exact ⟨il,h,eq.trans (congrArg (τ * ·) e.symm)⟩

end SpatialRDAttractor.Entry
