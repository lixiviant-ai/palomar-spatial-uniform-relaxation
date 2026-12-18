module

public import SpatialRelaxation.SpatialFlow
public import SpatialRelaxation.MomentTests
public import SpatialRelaxation.MomentRate
public import SpatialRelaxation.WindowEnableCore

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

/-- Regular endpoints for the three bounded moments and entropy. -/
structure Regular (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (N : Network S E)
    (q : S → ℝ) (B : ℝ) (ζ : (S → ℝ) → ℝ) (R : Set ℝ) : Prop
    extends f.EnergyTimes U N q B R where
  restart : ∀ a ∈ R, ∀ t ∈ R, a ≤ t → ∀ k,
    (∫ x, momentTest ζ k (f.u t x) ∂domainMeasure U) =
    (∫ x, momentTest ζ k (f.u a x) ∂domainMeasure U) +
    ∫ y, rate N (momentTest ζ k) (f.u y.1 y.2) (f.p y.1 y.2) (f.A y.1 y.2)
      ∂(volume.restrict (Ioc a t)).prod (domainMeasure U)

theorem Admitted.regular (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (sm : ContDiff ℝ ∞ ζ) (kg : HasCompactSupport ζ) :
    ∃ R, f.Regular U N q B ζ R := by
  let _ := domainProbability op bd ne
  obtain ⟨Q,a⟩ := h.energyTimes op bd ne hq hh hb
  obtain ⟨D,_,full,eq⟩ := h.data.restart (momentTest ζ)
    (fun k => (moment_regular sm kg k).1) (fun k => (moment_regular sm kg k).2)
  refine ⟨Q ∩ D,⟨?_,?_⟩⟩
  · refine ⟨?_,fun t ht => a.positive t ht.1,fun t ht => a.nn t ht.1,
      fun t ht => a.fin t ht.1,fun t ht => a.bound t ht.1,fun t ht => a.cls t ht.1,
      fun _ ha _ ht hat => a.anti ha.1 ht.1 hat,a.budget⟩
    filter_upwards [a.full,full] with t ht hd tp
    exact ⟨ht tp,hd tp.le⟩
  intro r hr t ht hrt k
  simpa only [traceAt,ite_eq_right (a.positive r hr.1).ne',ite_eq_right (a.positive t ht.1).ne']
    using eq r hr.2 t ht.2 hrt k

theorem Admitted.unit_data (h : f.Admitted U N q lo hi B)
    [IsProbabilityMeasure (domainMeasure U)] {a : ℝ} (ha : 0 < a) :
    let ν := (volume.restrict (Ioc a (a+1))).prod (domainMeasure U)
    (∀ᵐ y ∂ν, ∀ i, 0 ≤ f.u y.1 y.2 i) ∧
    Integrable (fun y => ‖f.p y.1 y.2‖^2) ν ∧
    (∀ᵐ y ∂ν, Elliptic lo hi (f.A y.1 y.2)) := by
  have hp := ha.trans (lt_add_one _)
  have sub : (volume.restrict (Ioc a (a+1))).prod (domainMeasure U) ≤
      (volume.restrict (Ioc 0 (a+1))).prod (domainMeasure U) :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha.le le_rfl) le_rfl) le_rfl
  refine ⟨?_,(h.data.energy _ hp).mono_measure sub,ae_mono sub (h.data.ell _ hp)⟩
  have s : MeasurableSet {y : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ f.u y.1 y.2 i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).comp h.data.mu)
  apply (Measure.ae_prod_iff_ae_ae s).mpr
  filter_upwards [ae_restrict_of_ae h.nn,ae_restrict_mem measurableSet_Ioc] with t ht hp'
  exact ht (ha.le.trans hp'.1.le)

theorem Admitted.pick (h : f.Admitted U N q lo hi B)
    [IsProbabilityMeasure (domainMeasure U)] (hq : N.Balanced q)
    (r : f.Regular U N q B ζ R) {a δ : ℝ} (ha : a ∈ R) (hd : 0 < δ)
    (loss : f.loss U N q a (a+1) ≤ ENNReal.ofReal δ) :
    ∃ t ∈ Ioc a (a+1), t ∈ R ∧
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(f.u t x i))
        (fun x k => f.p t x k i)) ∧
      Integrable (fun x => ‖f.p t x‖^2) (domainMeasure U) ∧
      (∀ᵐ x ∂domainMeasure U, Elliptic lo hi (f.A t x)) ∧
      (∫⁻ x, totalLoss N q (f.u t x) (f.p t x) (f.A t x) ∂domainMeasure U)
        ≤ ENNReal.ofReal (2*δ) := by
  have tp := r.positive a ha
  obtain ⟨_,en,ell⟩ := h.unit_data tp
  have sub : volume.restrict (Ioc a (a+1)) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono (fun _ ht => tp.trans ht.1) le_rfl
  have good : ∀ᵐ t ∂volume.restrict (Ioc a (a+1)), t ∈ R ∧
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(f.u t x i))
        (fun x k => f.p t x k i)) ∧
      Integrable (fun x => ‖f.p t x‖^2) (domainMeasure U) ∧
      (∀ᵐ x ∂domainMeasure U, Elliptic lo hi (f.A t x)) := by
    filter_upwards [ae_restrict_of_ae r.full,ae_restrict_mem measurableSet_Ioc,
      ae_mono sub h.grad,en.prod_right_ae,Measure.ae_ae_of_ae_prod ell] with t ht hm hg ip he
    exact ⟨ht (tp.trans hm.1),hg,ip,he⟩
  obtain ⟨t,ht,⟨reg,hg,ip,he⟩,tiny⟩ :=
    lossSelect (totalLoss_measurable N hq.1 h.data.mu h.data.mp h.data.ma) hd good loss
  exact ⟨t,ht,reg,hg,ip,he,tiny⟩

end SpatialFlow
end SpatialRDAttractor.Entry
