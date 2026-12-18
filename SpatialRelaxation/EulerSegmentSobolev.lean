module

public import SpatialRelaxation.NeumannChainBase
public import SpatialRelaxation.EulerSegmentDerivative
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]

private theorem bounded_vector_chain {I : Type*} [Fintype I]
    {v : (Fin n → ℝ) → I → ℝ} {p : (Fin n → ℝ) → Fin n → I → ℝ}
    {f : (I → ℝ) → ℝ} {K : ℝ}
    (h : ∀ j, SobolevGradient (domainMeasure U) (fun x => v x j) (fun x k => p x k j))
    (bd : ∀ᵐ x ∂domainMeasure U, ∀ j, |v x j| ≤ K)
    (sm : ContDiff ℝ 1 f) :
    SobolevGradient (domainMeasure U) (fun x => f (v x))
      (fun x k => fderiv ℝ f (v x) (p x k)) := by
  let χ : ContDiffBump (0 : I → ℝ) := ⟨|K|+1,|K|+1+1,by positivity,lt_add_one _⟩
  let F := fun z => χ z * f z
  have sf : ContDiff ℝ 1 F := χ.contDiff.mul sm
  have kf : HasCompactSupport F := χ.hasCompactSupport.mul_right
  have eq : ∀ᵐ x ∂domainMeasure U, F =ᶠ[𝓝 (v x)] f := by
    filter_upwards [bd] with x hx
    have mem : v x ∈ ball 0 χ.rIn := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (abs_nonneg K)).mpr fun j =>
        (hx j).trans (le_abs_self _)) (lt_add_one _)
    filter_upwards [χ.eventuallyEq_one_of_mem_ball mem] with z hz
    exact (congrArg (fun a => a * f z) hz).trans (one_mul _)
  obtain ⟨w,hw,ha⟩ := (form_vector_chain (v := v) (p := p) h sf kf).exists_form
  refine (mem_neumannForm_iff (v := w.val) ?_ ?_).mp w.property
  · exact hw.trans (eq.mono fun _ hx => hx.self_of_nhds)
  intro k
  refine (ha k).trans ?_
  filter_upwards [eq] with x hx
  exact DFunLike.congr_fun (hx.fderiv_eq (𝕜 := ℝ)) (p x k)

/-- Apply the chain rule to both endpoints of the segment at once.
The auxiliary cutoff is constant on a neighborhood of the essential range. -/
theorem euler_segment_sobolev {S : Type*} [Fintype S] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {v w : (Fin n → ℝ) → S → ℝ}
    {p r : (Fin n → ℝ) → Fin n → S → ℝ} {K : ℝ} (sm : ContDiff ℝ ∞ φ)
    (hv : ∀ j, SobolevGradient (domainMeasure U) (fun x => v x j) (fun x k => p x k j))
    (hw : ∀ j, SobolevGradient (domainMeasure U) (fun x => w x j) (fun x k => r x k j))
    (bv : ∀ᵐ x ∂domainMeasure U, ∀ j, |v x j| ≤ K)
    (bw : ∀ᵐ x ∂domainMeasure U, ∀ j, |w x j| ≤ K) (i : S) :
    SobolevGradient (domainMeasure U) (fun x => eulerSeg φ (v x) (w x) i)
      (fun x k => fderiv ℝ (fun z : (S → ℝ) × (S → ℝ) => eulerSeg φ z.1 z.2 i)
        (v x,w x) (p x k,r x k)) := by
  let V := fun x => Sum.elim (v x) (w x)
  let P := fun x k => Sum.elim (p x k) (r x k)
  have h (j : S ⊕ S) : SobolevGradient (domainMeasure U)
      (fun x => V x j) (fun x k => P x k j) := by
    cases j with
    | inl j => exact hv j
    | inr j => exact hw j
  have b : ∀ᵐ x ∂domainMeasure U, ∀ j, |V x j| ≤ K := by
    filter_upwards [bv,bw] with x a d
    exact Sum.rec a d
  let L : ((S ⊕ S) → ℝ) →L[ℝ] ((S → ℝ) × (S → ℝ)) :=
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inl j)).prod
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j))
  let f := fun z : (S → ℝ) × (S → ℝ) => eulerSeg φ z.1 z.2 i
  have sf : ContDiff ℝ 1 f := euler_seg_smooth sm i
  have eq (z) : fderiv ℝ (f ∘ L) z = (fderiv ℝ f (L z)).comp L :=
    ((sf.differentiable one_ne_zero (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have g := bounded_vector_chain (v := V) (p := P) h b (sf.comp L.contDiff)
  simp_rw [eq] at g
  exact g

end SpatialRDAttractor.Entry
