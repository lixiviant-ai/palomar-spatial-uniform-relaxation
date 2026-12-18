module

public import SpatialRelaxation.SobolevPass
public import SpatialRelaxation.TranslationTest
public import SpatialRelaxation.HeatCompareCost

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem classical_positive_int [IsFiniteMeasure (domainMeasure U)]
    (op : IsOpen U) (bd : Bornology.IsBounded U)
    {f : (Fin n → ℝ) → ℝ} (cf : Continuous f) : Integrable f (domainMeasure U) := by
  obtain ⟨B,b⟩ := bd.isCompact_closure.exists_bound_of_continuousOn cf.continuousOn
  refine (integrable_const B).mono' cf.aestronglyMeasurable ?_
  exact (domainSupport op).mono fun x hx => b x (subset_closure hx)

/-- The integral of a nonnegative cost initially zero cannot increase
if its time derivative has nonpositive spatial integral. -/
theorem classical_positive_zero (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) {T : ℝ} (tp : 0 ≤ T)
    (F G : ℝ → (Fin n → ℝ) → ℝ)
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (diff : ∀ t ∈ Ioo 0 T, ∀ x ∈ U, HasDerivAt (fun r => F r x) (G t x) t)
    (neg : ∀ t ∈ Ioo 0 T, (∫ x, G t x ∂domainMeasure U) ≤ 0)
    (ini : ∀ x ∈ U, F 0 x = 0) (nn : ∀ x, 0 ≤ F T x) :
    ∀ x ∈ closure U, F T x = 0 := by
  let _ := domainProbability op bd ne
  let H := fun t => ∫ x, F t x ∂domainMeasure U
  have c (r : ℝ) : Continuous (F r) := cf.comp (continuous_const.prodMk continuous_id')
  have ck := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod bd.isCompact_closure
  obtain ⟨B,b⟩ := ck.exists_bound_of_continuousOn cf.continuousOn
  have ch : ContinuousOn H (Icc 0 T) := by
    intro t _
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ => B)
      (Eventually.of_forall fun r => (c r).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (domainSupport op).mono fun x hx => b (r,x) ⟨hr,subset_closure hx⟩
    exact ae_of_all _ fun x =>
      (cf.comp (continuous_id'.prodMk (continuous_const (y := x)))).continuousWithinAt
  obtain ⟨M,m⟩ := ck.exists_bound_of_continuousOn cg.continuousOn
  have dh (t) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivAt H (∫ x, G t x ∂domainMeasure U) t := by
    rw [interior_Icc] at ht
    have gc : Continuous (G t) := cg.comp (continuous_const.prodMk continuous_id')
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (Ioo_mem_nhds ht.1 ht.2) (Eventually.of_forall fun r => (c r).aestronglyMeasurable)
      (classical_positive_int op bd (c t)) gc.aestronglyMeasurable ?_ (integrable_const M) ?_).2
    · exact (domainSupport op).mono fun x hx r hr =>
        m (r,x) ⟨Ioo_subset_Icc_self hr,subset_closure hx⟩
    exact (domainSupport op).mono fun x hx r hr => diff r hr x hx
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc _ _) ch
    (fun t ht => (dh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (dh t ht).deriv.le.trans (neg t (by rwa [interior_Icc] at ht)))
  have h0 : H 0 = 0 := by
    unfold H
    rw [integral_congr_ae (show F 0 =ᵐ[domainMeasure U] fun _ => (0:ℝ) from
      (domainSupport op).mono ini),integral_zero]
  have he : H T = 0 := le_antisymm
    ((anti (left_mem_Icc.mpr tp) (right_mem_Icc.mpr tp) tp).trans_eq h0) (integral_nonneg nn)
  have ae := (integral_eq_zero_iff_of_nonneg nn (classical_positive_int op bd (c T))).mp he
  have q : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr bd.measure_lt_top.ne
  have eq : EqOn (F T) (fun _ => (0:ℝ)) U := Measure.eqOn_open_of_ae_eq
    ((Measure.ae_ennreal_smul_measure_iff q).mp ae) op (c T).continuousOn continuousOn_const
  exact fun _ hx => eq.closure (c T) continuous_const hx

end SpatialRDAttractor.Entry
