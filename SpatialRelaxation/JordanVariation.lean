module

public import SpatialRelaxation.JordanAC
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

theorem ac_vector_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {y v : ℝ → F} (ab : a ≤ b)
    (ac : AbsolutelyContinuousOnInterval y a b) (iv : IntegrableOn v (Ioc a b))
    (eq : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt y (v t) t) :
    y b - y a = ∫ t in Ioc a b, v t := by
  obtain ⟨L,_,h⟩ := exists_dual_vector'' ℝ (y b - y a - ∫ t in Ioc a b, v t)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  change L (y b - y a - ∫ t in Ioc a b, v t) = ‖y b - y a - ∫ t in Ioc a b, v t‖ at h
  rw [← h,map_sub,map_sub,← L.integral_comp_comm iv]
  have al := L.lipschitzWith.comp_absolutelyContinuousOnInterval ac
  apply sub_eq_zero.mpr
  change (L ∘ y) b - (L ∘ y) a = _
  rw [← al.integral_deriv_eq_sub,intervalIntegral.integral_of_le ab]
  apply integral_congr_ae
  filter_upwards [eq] with t ht
  exact (L.hasFDerivAt.comp_hasDerivAt t ht).deriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) {a b : ℝ} {y v : ℝ → V}

theorem jordan_integrable (T : ℝ) (iv : IntegrableOn v (Ioc a b)) :
    IntegrableOn (fun t => jordanOperator A (T-t) (v t)) (Ioc a b) := by
  have co : Continuous (fun t => jordanOperator A (T-t)) :=
    (show Differentiable ℝ (jordanOperator A) from jordanOperator_diff A).continuous.comp
      (continuous_const.sub continuous_id)
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc a b) co.continuousOn
  refine (iv.norm.const_mul C).mono' ?_ ?_
  · exact (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).aestronglyMeasurable_comp₂
      co.aestronglyMeasurable iv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ((jordanOperator A (T-t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hc t (Ioc_subset_Icc_self ht)) (norm_nonneg _))

/-- Exact variation of constants for integrable forcing. -/
theorem jordan_variation (ab : a ≤ b)
    (ac : AbsolutelyContinuousOnInterval y a b) (iv : IntegrableOn v (Ioc a b))
    (eq : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt y (A (y t) + v t) t) :
    y b = jordanOperator A (b-a) (y a) + ∫ t in Ioc a b, jordanOperator A (b-t) (v t) := by
  let _ := FiniteDimensional.complete ℂ V
  have e := ac_vector_integral ab (jordan_backward_ac A b ac) (jordan_integrable A b iv)
    (eq.mono fun _ h => jordan_backward A b h)
  rw [sub_self,jordanOperator_apply,jordanFlow_initial] at e
  exact sub_eq_iff_eq_add'.mp e

end SpatialRDAttractor.Entry

