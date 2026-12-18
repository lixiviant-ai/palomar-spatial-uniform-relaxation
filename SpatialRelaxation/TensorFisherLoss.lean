module

public import SpatialRelaxation.FlowTail
public import SpatialRelaxation.SelectorHessian

/-! Real integral bounds for the two terms in the entropy budget. -/

@[expose] public section

open MeasureTheory Filter Set
open SpatialBarrier (fisherSum)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : Network S E} {D : Set ℝ}
    {q : S → ℝ} {lo hi B a b : ℝ} {f : SpatialFlow S n}
    [IsProbabilityMeasure (domainMeasure U)]

/-- Each matrix controls the full square sum for its own species. -/
theorem tensor_fisher_loss (h : f.Admitted U N q lo hi B)
    (r : f.EnergyTimes U N q B D) (hl : 0 < lo) (ha : 0 ≤ a) (ab : a ≤ b) :
    let m := (volume.restrict (Ioc a b)).prod (domainMeasure U)
    Integrable (fun y => fisherSum (f.p y.1 y.2)) m ∧
    (∫ y, fisherSum (f.p y.1 y.2) ∂m) ≤ (1/(4*lo)) * (f.loss U N q a b).toReal := by
  intro m
  have sub : m ≤ (volume.restrict (Ioc 0 (b+1))).prod (domainMeasure U) :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha (lt_add_one _).le) le_rfl) le_rfl
  have hp := (ha.trans ab).trans_lt (lt_add_one b)
  have ell := ae_mono sub (h.data.ell _ hp)
  have en := (h.data.energy _ hp).mono_measure sub
  have fi : Integrable (fun y => fisherSum (f.p y.1 y.2)) m :=
    (SpatialBarrier.velocityIntegrable m N.field N.continuousField 0
      (Function.uncurry f.u) (Function.uncurry f.p) h.data.mu h.data.mp en
      (fun _ => 0) contDiff_const HasCompactSupport.zero).2.2
  refine ⟨fi,?_⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm,← integral_const_mul]
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  have nn (y : ℝ × (Fin n → ℝ)) : 0 ≤ fisherSum (f.p y.1 y.2) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ofReal_integral_eq_lintegral_ofReal (fi.const_mul (4 * lo))
    (Eventually.of_forall fun y => mul_nonneg (by positivity) (nn y)),
    ENNReal.ofReal_toReal (r.finite ha (ha.trans ab))]
  apply lintegral_mono_ae
  filter_upwards [ell] with y hy
  unfold totalLoss
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_add_of_nonneg_left bot_le)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold fisherSum
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (f := fun k i =>
    f.p y.1 y.2 k i * diffusion (f.A y.1 y.2) (f.p y.1 y.2) k i)]
  exact Finset.sum_le_sum fun i _ => hy.lower i (fun k => f.p y.1 y.2 k i)

/-- On positive samples the closed-cone reaction cost is the real dissipation. -/
theorem tensor_dissipation_loss (h : f.Admitted U N q lo hi B)
    (r : f.EnergyTimes U N q B D) (hq : N.Balanced q) (ha : 0 ≤ a) (ab : a ≤ b)
    (pos : ∀ᵐ y ∂(volume.restrict (Ioc a b)).prod (domainMeasure U), ∀ i, 0 < f.u y.1 y.2 i) :
    let m := (volume.restrict (Ioc a b)).prod (domainMeasure U)
    Integrable (fun y => N.dissipation (f.u y.1 y.2) q) m ∧
    (∫ y, N.dissipation (f.u y.1 y.2) q ∂m) ≤ (f.loss U N q a b).toReal := by
  intro m
  let d (y : ℝ × (Fin n → ℝ)) := N.extendedDissipation q (f.u y.1 y.2)
  have md : Measurable d := (N.extendedDissipation_lsc hq.1).measurable.comp h.data.mu
  have bnd : (∫⁻ y, d y ∂m) ≤ f.loss U N q a b :=
    lintegral_mono fun _ => le_add_of_nonneg_right bot_le
  have fin := r.finite ha (ha.trans ab)
  have i := integrable_toReal_of_lintegral_ne_top md.aemeasurable
    (ne_of_lt (bnd.trans_lt (lt_top_iff_ne_top.mpr fin)))
  have eq : (fun y => (d y).toReal) =ᵐ[m] (fun y => N.dissipation (f.u y.1 y.2) q) := by
    filter_upwards [pos] with y hy
    unfold d
    rw [N.extendedDissipation_pos hq.1 hy,
      ENNReal.toReal_ofReal ((N.defectNonneg hq.1 _).trans (N.defectBound hq.1 hy))]
  refine ⟨i.congr eq,?_⟩
  rw [← integral_congr_ae eq]
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal fin]
  exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans bnd

end SpatialRDAttractor.Entry
