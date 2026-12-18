module

public import SpatialRelaxation.SlowGroup
public import SpatialRelaxation.SlowBackward

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} {c : ℂ} {α C t : ℝ} {v y : ℝ → V}

structure WeightedPath (A : Module.End ℂ V) (α : ℝ) (v y : ℝ → V) : Prop where
  loc : ∀ T : ℝ, 0 < T → IntegrableOn v (Ioc 0 T)
  weight : IntegrableOn (fun s => exp (α*s)*‖v s‖) (Ioi 0)
  variation : ∀ t : ℝ, 0 < t →
    y t = jordanOperator A t (y 0) + ∫ s in Ioc 0 t, jordanOperator A (t-s) (v s)

noncomputable def weightedCost (α : ℝ) (v : ℝ → V) := ∫ s in Ioi (0:ℝ), exp (α*s)*‖v s‖

namespace WeightedPath
theorem measurable (h : WeightedPath A α v y) :
    AEStronglyMeasurable v (volume.restrict (Ioi (0:ℝ))) := by
  have e : Ioi (0:ℝ) = ⋃ i : ℕ, Ioc (0:ℝ) (i+1) := by
    ext x
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := exists_nat_gt x
      exact ⟨i,hx,by linarith⟩
    exact fun ⟨_,hx,_⟩ => hx
  rw [e,aestronglyMeasurable_iUnion_iff]
  exact fun i => (h.loc _ (by positivity)).aestronglyMeasurable

theorem projected (h : WeightedPath A α v y) (c : ℂ) (tp : 0 < t) :
    primary A c (y t) = primary A c (jordanOperator A t (y 0)) +
      ∫ s in Ioc 0 t, primary A c (jordanOperator A (t-s) (v s)) := by
  let _ := FiniteDimensional.complete ℂ V
  rw [h.variation t tp,map_add,← (primary A c).integral_comp_comm (jordan_integrable A t (h.loc t tp))]

theorem estimate (h : WeightedPath A α v y) (hc : c ∈ jordanSpectrum A)
    (cp : 0 < C) {S : Set ℝ} (sub : S ⊆ Ioi 0) (ms : MeasurableSet S)
    (b : ∀ s ∈ S, ∀ x : V, ‖jordanPart A c (t-s) x‖ ≤ C*exp (-α*(t-s))*‖x‖) :
    IntegrableOn (fun s => primary A c (jordanOperator A (t-s) (v s))) S ∧
    ‖∫ s in S, primary A c (jordanOperator A (t-s) (v s))‖ ≤ C*exp (-α*t)*weightedCost α v := by
  have co : Continuous (fun s => jordanOperator A (t-s)) :=
    (show Differentiable ℝ (jordanOperator A) from jordanOperator_diff A).continuous.comp
      (continuous_const.sub continuous_id)
  have me : AEStronglyMeasurable (fun s => primary A c (jordanOperator A (t-s) (v s)))
      (volume.restrict (Ioi 0)) :=
    (primary A c).continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.id ℝ (V →L[ℝ] V)).aestronglyMeasurable_comp₂
        co.aestronglyMeasurable h.measurable)
  have bd : ∀ᵐ s ∂volume.restrict S, ‖primary A c (jordanOperator A (t-s) (v s))‖ ≤
      C*exp (-α*t)*(exp (α*s)*‖v s‖) := by
    filter_upwards [ae_restrict_mem ms] with s hs
    rw [primary_left A hc]
    refine (b s hs (v s)).trans_eq ?_
    rw [show -α*(t-s) = -α*t+α*s by ring,exp_add]
    ring
  have ig := (h.weight.mono_set sub).const_mul (C*exp (-α*t))
  have i := ig.mono' (me.mono_measure (Measure.restrict_mono sub le_rfl)) bd
  refine ⟨i,(norm_integral_le_integral_norm _).trans ((integral_mono_ae i.norm ig bd).trans ?_)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set h.weight
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ hs => sub hs)) (by positivity)

end WeightedPath
end SpatialRDAttractor.Entry

