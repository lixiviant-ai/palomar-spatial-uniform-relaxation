module

public import SpatialRelaxation.NeumannSmooth
public import SpatialRelaxation.NeumannProductLimit
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
namespace SpatialRDAttractor.Entry

set_option maxHeartbeats 500000 in
/-- The global bound on the approximants depends only on the input bound,
so the same estimate applies simultaneously to all nodes of a time grid. -/
theorem SobolevGradient.bounded_smooth_approx_fixed {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (h : SobolevGradient (domainMeasure U) v a)
    {K : ℝ} (hk : ∀ᵐ x ∂domainMeasure U, |v x| ≤ K) :
    ∃ f : ℕ → (Fin n → ℝ) → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧
      (∀ j, HasCompactSupport (f j)) ∧
      (∀ j x, |f j x| ≤ |K|+3) ∧ (∀ᵐ x ∂domainMeasure U, Tendsto (fun j => f j x) atTop (𝓝 (v x))) ∧
      (∀ j i, MemLp (fun x => coordGradient (f j) x i) 2 (domainMeasure U)) ∧
      (∀ i, Tendsto (fun j => ∫ x, (coordGradient (f j) x i - a x i)^2 ∂domainMeasure U)
        atTop (𝓝 0)) := by
  obtain ⟨L,f,_,sf,kf,bf,lf,mf,tf⟩ := h.bounded_smooth_approx op bd ne hk
  obtain ⟨χ,sm,ran,supp,one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_ball isClosed_closedBall
      (closedBall_subset_ball (x := (0:ℝ)) (by linarith : |K|+1 < |K|+3))
  let P := fun t : ℝ => χ t * t
  have sp : ContDiff ℝ ∞ P := sm.mul contDiff_id
  have bp (t : ℝ) : |P t| ≤ |K|+3 := by
    by_cases ht : χ t = 0
    · simp only [P,ht,zero_mul,abs_zero]
      positivity
    have hm : t ∈ Function.support χ := ht
    rw [supp,mem_ball_zero_iff,Real.norm_eq_abs] at hm
    have r := ran (mem_range_self t)
    rw [show P t = χ t * t from rfl,abs_mul,abs_of_nonneg r.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) r.2).trans hm.le
  have same : ∀ᵐ x ∂domainMeasure U, P (v x) = v x ∧ deriv P (v x) = 1 := by
    filter_upwards [hk] with x hx
    have mem : v x ∈ ball (0:ℝ) (|K|+1) := mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs]
      exact (hx.trans (le_abs_self _)).trans_lt (lt_add_one _))
    have e : P =ᶠ[𝓝 (v x)] fun t => t := by
      filter_upwards [isOpen_ball.mem_nhds mem] with t ht
      simp [P,(one t).mp (ball_subset_closedBall ht)]
    exact ⟨e.eq_of_nhds,e.deriv_eq.trans (hasDerivAt_id' _).deriv⟩
  let g := fun j => P ∘ f j
  let b := fun j x => deriv P (f j x)
  have cd := sp.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn cd.continuousOn
  have mb (j) : AEStronglyMeasurable (b j) (domainMeasure U) :=
    (cd.comp (sf j).continuous).aestronglyMeasurable
  have bb (j x) : |b j x| ≤ B := hB _ (abs_le.mp (bf j x))
  have lb : ∀ᵐ x ∂domainMeasure U, Tendsto (fun j => b j x) atTop (𝓝 (1:ℝ)) := by
    filter_upwards [lf,same] with x hx he
    rw [← he.2]
    exact (cd.tendsto _).comp hx
  have cg (j x i) : coordGradient (g j) x i = b j x * coordGradient (f j) x i := by
    unfold coordGradient g
    rw [((sp.differentiable (by simp) (f j x)).hasDerivAt.comp_hasFDerivAt x
      ((sf j).differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  refine ⟨g,fun j => sp.comp (sf j),fun j => (show HasCompactSupport ((χ ∘ f j) * f j) from (kf j).mul_left),
    fun j x => bp _,?_,?_,?_⟩
  · filter_upwards [lf,same] with x hx he
    exact he.1 ▸ (sp.continuous.tendsto _).comp hx
  · intro j i
    simp only [cg]
    exact bounded_mul_L2 (mb j) (Eventually.of_forall (bb j)) (mf j i)
  intro i
  simpa only [cg,one_mul] using bounded_multiplier_limit (w := fun _ => 1)
    (fun j => mf j i) (h.2.1 i) mb aestronglyMeasurable_const bb (tf i) lb

end SpatialRDAttractor.Entry
