module

public import SpatialRelaxation.SelectorOrbit
public import SpatialRelaxation.SpatialFlow

@[expose] public section

open MeasureTheory Set Filter

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : Network S E} {D : Set ℝ}
    {q : S → ℝ} {lo hi B a b : ℝ} {f : SpatialFlow S n}
    [IsProbabilityMeasure (domainMeasure U)]

/-- Strict positivity on regular slices transfers both to space-time and to
the means used in the selector. Entropy supplies integrability on each slice. -/
theorem selector_positive (h : f.Admitted U N q lo hi B)
    (r : f.EnergyTimes U N q B D) (hq : N.Balanced q) (ha : 0 ≤ a) (_ab : a ≤ b)
    (pos : ∀ t ∈ D, t ∈ Icc a b → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u t x i) :
    (∀ᵐ y ∂(volume.restrict (Ioc a b)).prod (domainMeasure U), ∀ i, 0 < f.u y.1 y.2 i) ∧
    (∀ᵐ t ∂volume.restrict (Ioc a b), ∀ i,
      0 < SpatialBarrier.Network.mean (domainMeasure U) f.u t i) := by
  have good : ∀ᵐ t ∂volume.restrict (Ioc a b),
      t ∈ D ∧ ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u t x i := by
    filter_upwards [ae_restrict_of_ae r.full,ae_restrict_mem measurableSet_Ioc] with t ht tm
    have td := ht (ha.trans_lt tm.1)
    exact ⟨td,pos t td (Ioc_subset_Icc_self tm)⟩
  constructor
  · have s : MeasurableSet {y : ℝ × (Fin n → ℝ) | ∀ i, 0 < f.u y.1 y.2 i} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const ((measurable_pi_apply i).comp h.data.mu)
    exact (Measure.ae_prod_iff_ae_ae s).mpr (good.mono fun _ ht => ht.2)
  · filter_upwards [good] with t ht i
    have mt : Measurable (f.u t) := h.data.mu.comp (measurable_const.prodMk measurable_id)
    have hi := entropy_integrable_coord hq.1 mt.aemeasurable (r.nn t ht.1) (r.fin t ht.1) i
    have supp : Function.support (fun x => f.u t x i) =ᵐ[domainMeasure U] univ := by
      filter_upwards [ht.2] with x hx
      exact propext (iff_of_true (hx i).ne' (mem_univ x))
    unfold SpatialBarrier.Network.mean
    rw [integral_pos_iff_support_of_nonneg_ae ((r.nn t ht.1).mono fun _ hx => hx i) hi,
      measure_congr supp,measure_univ]
    exact zero_lt_one

end SpatialRDAttractor.Entry
