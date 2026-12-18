module

public import SpatialRelaxation.SobolevPass
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff Convolution

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- Smooth a bounded ambient C¹ test on a bounded set, controlling its
coordinate derivatives there. The spatial cutoff precedes mollification,
so the derivative formula requires no bounds at infinity. -/
theorem strongSmooth (bd : Bornology.IsBounded U) {f : (Fin n → ℝ) → ℝ}
    (sm : ContDiff ℝ 1 f) {M : ℝ} (bound : ∀ x, |f x| ≤ M) {ε : ℝ} (ep : 0 < ε) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ x, |g x| ≤ 3*M) ∧ ∀ x ∈ U, |g x - f x| ≤ ε ∧
        ∀ k, |coordGradient g x k - coordGradient f x k| ≤ ε := by
  obtain ⟨R,sub⟩ := bd.subset_closedBall 0
  let r := |R|+1
  have rp : 0 < r := by unfold r; positivity
  let χ : ContDiffBump (0 : Fin n → ℝ) := ⟨r,r+1,rp,lt_add_one _⟩
  let v := fun x => χ x * f x
  have sv : ContDiff ℝ 1 v := χ.contDiff.mul sm
  have kv : HasCompactSupport v := χ.hasCompactSupport.mul_right
  have cv := sv.continuous_fderiv one_ne_zero
  have bv (x) : |v x| ≤ M := by
    rw [show v x = χ x * f x from rfl, abs_mul,abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (bound _)
  have cg (k) : Continuous (fun x => coordGradient v x k) := cv.clm_apply continuous_const
  let F := fun x => (v x, coordGradient v x)
  have cf : Continuous F := sv.continuous.prodMk (continuous_pi cg)
  obtain ⟨δ,dp,close⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Fin n → ℝ) (r+1)).uniformContinuousOn_of_continuous cf.continuousOn) ε ep
  let d := min δ 1
  have pd : 0 < d := lt_min dp one_pos
  let φ : ContDiffBump (0 : Fin n → ℝ) := ⟨d/2,d,half_pos pd,half_lt_self pd⟩
  let μ : Measure (Fin n → ℝ) := volume
  let g := φ.normed μ ⋆[lsmul ℝ ℝ, μ] v
  have ki := φ.hasCompactSupport_normed (μ := μ)
  have li := φ.continuous_normed (μ := μ) |>.locallyIntegrable (μ := μ)
  refine ⟨g,ki.contDiff_convolution_left _ φ.contDiff_normed sv.continuous.locallyIntegrable,
    ki.convolution _ kv,?_,?_⟩
  · intro x
    have e : dist (g x) (v x) ≤ M+M := by
      refine φ.dist_normed_convolution_le sv.continuous.aestronglyMeasurable ?_
      intro y _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (bv y) (bv x))
    rw [Real.dist_eq] at e
    linarith only [e,bv x,abs_sub_abs_le_abs_sub (g x) (v x)]
  intro x hx
  have xr : dist x 0 < r := (mem_closedBall.mp (sub hx)).trans_lt
    ((le_abs_self R).trans_lt (lt_add_one _))
  have ev : v =ᶠ[𝓝 x] f := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball xr] with y hy
    change χ y = 1 at hy
    simp only [v,hy,one_mul]
  have near (y) (hy : y ∈ ball x φ.rOut) : dist (F y) (F x) ≤ ε := by
    have dd : dist y x < min δ 1 := hy
    have yr : dist y 0 ≤ r+1 := by linarith [dist_triangle y x 0, (lt_min_iff.mp dd).2]
    exact (close y yr x (xr.le.trans (le_add_of_nonneg_right zero_le_one))
      (lt_min_iff.mp dd).1).le
  constructor
  · rw [← ev.self_of_nhds,← Real.dist_eq]
    apply φ.dist_normed_convolution_le sv.continuous.aestronglyMeasurable
    intro y hy
    have a := near y hy
    rw [Prod.dist_eq] at a
    exact (le_max_left _ _).trans a
  intro k
  unfold coordGradient
  rw [← ev.fderiv_eq,← Real.dist_eq]
  have gd := (kv.hasFDerivAt_convolution_right (lsmul ℝ ℝ) li sv x).fderiv
  rw [show fderiv ℝ g x = _ from gd,
    convolution_precompR_apply _ li (kv.fderiv ℝ) cv]
  refine φ.dist_normed_convolution_le (cg k).aestronglyMeasurable ?_
  intro y hy
  have a := near y hy
  rw [Prod.dist_eq] at a
  exact (dist_le_pi_dist (coordGradient v y) (coordGradient v x) k).trans
    ((le_max_right _ _).trans a)

end SpatialRDAttractor.Entry
