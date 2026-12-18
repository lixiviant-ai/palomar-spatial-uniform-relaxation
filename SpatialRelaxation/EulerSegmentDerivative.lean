module

public import SpatialRelaxation.EulerSegmentChain
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

private theorem interval_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E × ℝ → ℝ} (sm : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun x => ∫ t in (0:ℝ)..1, F (x,t)) := by
  let D := fun p => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have cd : Continuous D := (sm.continuous_fderiv one_ne_zero).clm_comp continuous_const
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun x => ∫ t in (0:ℝ)..1, D (x,t),?_,?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => D (x,t)) cd 0 1
  intro x
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn cd.continuousOn
  have hc (y : E) : Continuous (fun t => F (y,t)) :=
    sm.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (fun t => D (x,t)) :=
    cd.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y t => F (y,t)) (F' := fun y t => D (y,t)) (bound := fun _ => C)
    (closedBall_mem_nhds x zero_lt_one) (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _) hd.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y,t) ⟨hy,ht.1.le,ht.2⟩
  · exact ae_of_all _ fun t y _ =>
      (sm.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t)

variable {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}

theorem euler_seg_smooth (sm : ContDiff ℝ ∞ φ) (i : S) :
    ContDiff ℝ 1 (fun p : (S → ℝ) × (S → ℝ) => eulerSeg φ p.1 p.2 i) := by
  let q := fun p : ((S → ℝ) × (S → ℝ)) × ℝ => p.1.1 + p.2 • (p.1.2-p.1.1)
  have hq : ContDiff ℝ 1 q := by unfold q; fun_prop
  exact interval_smooth (F := fun p => fderiv ℝ φ (q p) (Pi.single i 1))
    (((sm.fderiv_right (by simp)).comp hq).clm_apply contDiff_const)

/-- Restriction to the diagonal recovers the test derivative, so the
diagonal directional derivative is exactly the ambient Hessian. -/
theorem euler_seg_diagonal (sm : ContDiff ℝ ∞ φ) (i : S) (z r : S → ℝ) :
    fderiv ℝ (fun p : (S → ℝ) × (S → ℝ) => eulerSeg φ p.1 p.2 i) (z,z) (r,r) =
      fderiv ℝ (fderiv ℝ φ) z r (Pi.single i 1) := by
  have h := (((euler_seg_smooth sm i).differentiable one_ne_zero (z,z)).hasFDerivAt.comp (f := fun x => (x,x)) z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)))
  have eq : (fun x : S → ℝ => eulerSeg φ x x i) =
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    simp [eulerSeg]
  simp only [Function.comp_def,eq] at h
  have hh := ((sm.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z).hasFDerivAt
  have h2 := hh.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Pi.single i (1:ℝ)) z)
  simpa using DFunLike.congr_fun (h.unique h2) r

end SpatialRDAttractor.Entry
