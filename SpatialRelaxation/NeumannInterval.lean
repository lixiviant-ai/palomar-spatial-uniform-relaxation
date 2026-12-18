module

public import SpatialRelaxation.NeumannQuadratic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
namespace SpatialRDAttractor.Entry

/-- An integrable signed lower bound for an extended loss can be
inserted directly in the real entropy inequality. -/
theorem interval_lower {a t E F : ℝ} {L : ℝ → ℝ≥0∞} {P : ℝ → ℝ}
    (ep : 0 ≤ E)
    (h : ENNReal.ofReal F + (∫⁻ s in Ioc a t, L s) ≤ ENNReal.ofReal E)
    (i : IntegrableOn P (Ioc a t))
    (b : ∀ᵐ s ∂volume.restrict (Ioc a t), ENNReal.ofReal (P s) ≤ L s) :
    F + (∫ s in Ioc a t, P s) ≤ E := by
  apply (ENNReal.ofReal_le_ofReal_iff ep).mp
  refine ENNReal.ofReal_add_le.trans ((add_le_add le_rfl ?_).trans h)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    (ENNReal.ofReal_toReal_le.trans (lintegral_mono_ae b))

namespace SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

theorem Admitted.energy_measurable [IsFiniteMeasure (domainMeasure U)]
    (h : f.Admitted U N q lo hi B) (hq : N.Balanced q) :
    Measurable (f.energy U q) :=
  ((continuous_entropy hq.1).measurable.comp h.data.mu).stronglyMeasurable.integral_prod_right'.measurable

theorem Admitted.sliceLoss_measurable [IsFiniteMeasure (domainMeasure U)]
    (h : f.Admitted U N q lo hi B) (hq : N.Balanced q) (d : S → ℝ) :
    Measurable (fun s => sliceLoss U N q d (f.u s) (f.p s)) :=
  (totalLoss_measurable N hq.1 h.data.mu h.data.mp
    (measurable_const (a := spatialDiagonal n d))).lintegral_prod_right'

/-- Simultaneous interval inequalities for every pair of regular times
and for the prescribed initial trace, with the loss integrated by slices. -/
theorem Admitted.intervalEntropy (h : f.Admitted U N q lo hi B) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) (hq : N.Balanced q)
    (hh : 0 < hi) (hb : 0 ≤ B) (ha : f.A = fun _ _ => spatialDiagonal n d) :
    ∃ R, f.EnergyTimes U N q B R ∧
      (∀ t ∈ R, ENNReal.ofReal (f.energy U q t) +
        (∫⁻ s in Ioc 0 t, sliceLoss U N q d (f.u s) (f.p s)) ≤
          ENNReal.ofReal (∫ x, entropy q (f.initial x) ∂domainMeasure U)) ∧
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t → ENNReal.ofReal (f.energy U q t) +
        (∫⁻ s in Ioc a t, sliceLoss U N q d (f.u s) (f.p s)) ≤
          ENNReal.ofReal (f.energy U q a) := by
  let _ := domainProbability op bd ne
  obtain ⟨D,base,full,_,loss⟩ :=
    spatialEnergy op bd ne h.data hq hh h.mi h.ini h.fin h.nn h.grad
  obtain ⟨Q,r⟩ := h.energyTimes op bd ne hq hh hb
  let R := Q ∩ D
  have rr : f.EnergyTimes U N q B R := by
    refine ⟨?_,fun t ht => r.positive t ht.1,fun t ht => r.nn t ht.1,
      fun t ht => r.fin t ht.1,fun t ht => r.bound t ht.1,fun t ht => r.cls t ht.1,
      r.anti.mono inter_subset_left,r.budget⟩
    filter_upwards [r.full,full] with t ht hD tp
    exact ⟨ht tp,hD tp.le⟩
  have m : Measurable (fun y : ℝ × (Fin n → ℝ) => totalLoss N q (f.u y.1 y.2)
      (f.p y.1 y.2) (f.A y.1 y.2)) := totalLoss_measurable N hq.1 h.data.mu h.data.mp h.data.ma
  have step (a) (ad : a ∈ D) (t) (ht : t ∈ R) (at' : a ≤ t) :
      ENNReal.ofReal (f.energy U q t) +
        (∫⁻ s in Ioc a t, sliceLoss U N q d (f.u s) (f.p s)) ≤
          ENNReal.ofReal (∫ x, entropy q (traceAt f.initial f.u a x) ∂domainMeasure U) := by
    have p : ∀ᵐ x ∂domainMeasure U, 0 ≤ entropy q (f.u t x) :=
      (rr.nn t ht).mono fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
    have e := loss a ad t ht.2 at'
    rw [show traceAt f.initial f.u t = f.u t by simp [traceAt,(rr.positive t ht).ne'],
      lintegral_prod _ m.aemeasurable,ha] at e
    rw [energy,ofReal_integral_eq_lintegral_ofReal (rr.fin t ht) p]
    exact e
  refine ⟨R,rr,?_,?_⟩
  · intro t ht
    simpa only [traceAt,ite_true] using step 0 base t ht (rr.positive t ht).le
  intro a ad t ht at'
  simpa only [traceAt,ite_eq_right (rr.positive a ad).ne',energy] using step a ad.2 t ht at'

end SpatialFlow
end SpatialRDAttractor.Entry
