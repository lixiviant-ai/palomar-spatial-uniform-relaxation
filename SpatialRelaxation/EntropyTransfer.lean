module

public import SpatialRelaxation.TensorLimit
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- Near a constant use continuity. On the complement pay a linear cost
in the distance, except for the tail of the entropy itself. -/
private theorem rel_pointwise {q z K ε : ℝ} (hq : 0 < q) (_hk : 1 ≤ K) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      |rel q x - rel q z| ≤ ε + C * |x-z| + (if K < x then rel q x else 0) := by
  obtain ⟨δ,hd,close⟩ := Metric.continuousAt_iff.mp (continuous_rel hq).continuousAt ε he
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := K)).exists_bound_of_continuousOn
    (continuous_rel hq).continuousOn
  let C := (|M| + |rel q z|) / δ
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro x hx
  have hx' := rel_nonneg hx hq
  by_cases small : |x-z| < δ
  · have b := close (show dist x z < δ by rwa [Real.dist_eq])
    rw [Real.dist_eq] at b
    have e := mul_nonneg hc (abs_nonneg (x-z))
    split <;> linarith
  have b : |M| + |rel q z| ≤ C * |x-z| := by
    rw [show |M| + |rel q z| = C * δ from (div_mul_cancel₀ _ hd.ne').symm]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt small) hc
  have ub := abs_sub (rel q x) (rel q z)
  split
  · rw [abs_of_nonneg hx'] at ub
    linarith [abs_nonneg M]
  · rename_i h
    have m := hM x ⟨hx,le_of_not_gt h⟩
    rw [Real.norm_eq_abs] at m
    linarith [le_abs_self M]

/-- L¹ convergence to a constant and uniform entropy tails imply convergence
of the scalar relative entropy integrals, including at the zero state. -/
theorem rel_integral_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q z : ℝ} {v : ℕ → X → ℝ}
    (hq : 0 < q) (mv : ∀ j, Measurable (v j))
    (nn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ v j x) (iv : ∀ j, Integrable (v j) μ)
    (ir : ∀ j, Integrable (fun x => rel q (v j x)) μ)
    (l : Tendsto (fun j => ∫ x, |v j x-z| ∂μ) atTop (𝓝 0))
    (tail : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ j,
      (∫ x in {x | K < v j x}, rel q (v j x) ∂μ) ≤ ε) :
    Tendsto (fun j => ∫ x, rel q (v j x) ∂μ) atTop (𝓝 (rel q z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep : 0 < ε/3 := by positivity
  obtain ⟨K,hK,ht⟩ := tail _ ep
  obtain ⟨C,_,hc⟩ := rel_pointwise (z := z) hq hK ep
  have lt : Tendsto (fun j => C * ∫ x, |v j x-z| ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using l.const_mul C
  filter_upwards [lt.eventually (gt_mem_nhds ep)] with j hj
  let D := {x | K < v j x}
  have md : MeasurableSet D := measurableSet_lt measurable_const (mv j)
  have i₁ : Integrable (fun x => |rel q (v j x) - rel q z|) μ :=
    ((ir j).sub (integrable_const _)).abs
  have i₂ : Integrable (fun x => C * |v j x-z|) μ :=
    ((iv j).sub (integrable_const z)).abs.const_mul C
  have i₃ := (ir j).indicator md
  have i₄ : Integrable (fun x => ε/3 + C * |v j x-z|) μ := (integrable_const _).add i₂
  have b : (∫ x, |rel q (v j x) - rel q z| ∂μ) ≤
      ∫ x, ε/3 + C * |v j x-z| + D.indicator (fun y => rel q (v j y)) x ∂μ := by
    refine integral_mono_ae i₁ (i₄.add i₃) ?_
    filter_upwards [nn j] with x hx
    simpa only [indicator,D,mem_ofPred_eq] using hc (v j x) hx
  rw [integral_add i₄ i₃,integral_indicator md,integral_add (integrable_const _) i₂,
    integral_const_mul,integral_const,probReal_univ,one_smul] at b
  rw [Real.dist_eq]
  have a := abs_integral_le_integral_abs (μ := μ) (f := fun x => rel q (v j x) - rel q z)
  rw [integral_sub (ir j) (integrable_const _),integral_const,probReal_univ,one_smul] at a
  apply lt_of_le_of_lt (a.trans b)
  unfold D
  linarith only [hj,ht j]

end SpatialRDAttractor.Entry

