module

public import SpatialRelaxation.JordanOperator
public import SpatialRelaxation.TimeLaw

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem ac_finset_sum {J : Type*} {a b : ℝ} (s : Finset J) (f : J → ℝ → V)
    (h : ∀ j ∈ s, AbsolutelyContinuousOnInterval (f j) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ j ∈ s, f j t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LipschitzWith.const (0 : V)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem jordan_backward_ac (A : Module.End ℂ V) {y : ℝ → V} {a b : ℝ} (T : ℝ)
    (hy : AbsolutelyContinuousOnInterval y a b) :
    AbsolutelyContinuousOnInterval (fun t => jordanOperator A (T-t) (y t)) a b := by
  simp only [jordanOperator_apply,jordanFlow,jordanPart]
  refine ac_finset_sum _ (fun c t => ∑ m ∈ Finset.range (jordanSize A c),
    jordanCoeff c m (T-t) • (((A-c • 1)^m) (jordanProj A c (y t)))) ?_
  intro c _
  refine ac_finset_sum _ (fun m t =>
    jordanCoeff c m (T-t) • (((A-c • 1)^m) (jordanProj A c (y t)))) ?_
  intro m _
  let L : V →L[ℂ] V := LinearMap.toContinuousLinearMap (((A-c • 1)^m) * jordanProj A c)
  have ac := L.lipschitzWith.comp_absolutelyContinuousOnInterval hy
  have sm : ContDiff ℝ 1 (fun t : ℝ => jordanCoeff c m (T-t)) := by
    unfold jordanCoeff
    have h : ContDiff ℝ 1 (fun t : ℝ => ((T-t:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)
    exact ((h.mul contDiff_const).cexp.mul (h.pow _)).div_const _
  exact sm.contDiffOn.absolutelyContinuousOnInterval.smul ac

end SpatialRDAttractor.Entry

