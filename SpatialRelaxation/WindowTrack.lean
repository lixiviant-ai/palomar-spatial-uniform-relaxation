module

public import SpatialRelaxation.WindowBudget
public import SpatialRelaxation.WindowChebyshev

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

/-- Regular-time estimates for the finite-window argument. All tests are
chosen independently of the solution. Time zero denotes the initial trace. -/
structure WindowTrack {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q : S → ℝ) (w : ∀ i, PresenceFamily N n hi i) (lo B F P T : ℝ)
    (v : ℝ → X → S → ℝ) (R : Set ℝ) : Prop where
  zero : 0 ∈ R
  full : ∀ᵐ t : ℝ, 0 ≤ t → t ∈ R
  nonneg : ∀ t ∈ R, 0 ≤ t
  meas : Measurable (Function.uncurry v)
  nn : ∀ t ∈ R, ∀ᵐ x ∂μ, ∀ i, 0 ≤ v t x i
  entropy_bound : ∀ t ∈ R, Integrable (fun x => entropy q (v t x)) μ ∧
    (∫ x, entropy q (v t x) ∂μ) ≤ B
  gain : ∀ a ∈ R, ∀ t ∈ R, a ≤ t → t ≤ T → ∀ i j,
    (∫ x, (w i).g j (v a x) ∂μ) - (w i).driftCost lo T F j ≤ ∫ x, (w i).g j (v t x) ∂μ
  variance : ∀ a ∈ R, ∀ t ∈ R, a ≤ t → t ≤ T → ∀ i j,
    ∃ G : ℝ × X → ℝ, Integrable G ((volume.restrict (Ioc a t)).prod μ) ∧
      (∀ᵐ r ∂volume.restrict (Ioc a t),
        (∫ x, ((w i).f j (v r x) - ∫ y, (w i).f j (v r y) ∂μ)^2 ∂μ) ≤
          P * ∫ x, G (r,x) ∂μ) ∧
      (∫ z, G z ∂(volume.restrict (Ioc a t)).prod μ) ≤ (w i).gradientCost lo T F j
  production : ∀ a ∈ R, ∀ t ∈ R, a ≤ t → t ≤ T → ∀ i j,
    let ν := (volume.restrict (Ioc a t)).prod μ
    ∃ (p : ℝ × X → Fin n → S → ℝ) (A : ℝ × X → S → Fin n → Fin n → ℝ),
      let r := fun y => (w i).corrected lo j (v y.1 y.2) (p y) (A y)
      (∀ᵐ y ∂ν, Elliptic lo hi (A y)) ∧ Integrable r ν ∧ (∀ᵐ y ∂ν, 0 ≤ r y) ∧
      (∫ y, r y ∂ν) ≤ 1 + (w i).driftCost lo T F j

namespace WindowTrack
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {q : S → ℝ} {w : ∀ i, PresenceFamily N n hi i} {B F P T : ℝ}
    {v : ℝ → X → S → ℝ} {R : Set ℝ}
    (h : WindowTrack μ q w lo B F P T v R)

include h

omit [IsProbabilityMeasure μ] in theorem slice (t : ℝ) : Measurable (v t) :=
  h.meas.comp (measurable_const.prodMk measurable_id)

theorem cylinder {a t : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ y ∂(volume.restrict (Ioc a t)).prod μ, ∀ i, 0 ≤ v y.1 y.2 i := by
  have s : MeasurableSet {y : ℝ × X | ∀ i, 0 ≤ v y.1 y.2 i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le measurable_const ((measurable_pi_apply k).comp h.meas)
  apply (Measure.ae_prod_iff_ae_ae s).mpr
  filter_upwards [ae_restrict_of_ae h.full,ae_restrict_mem measurableSet_Ioc] with r hr m
  exact h.nn r (hr (ha.trans m.1.le))

end WindowTrack
end SpatialRDAttractor.Entry

