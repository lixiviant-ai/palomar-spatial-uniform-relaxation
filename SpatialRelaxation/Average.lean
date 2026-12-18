module

public import SpatialRelaxation.Rate
public import SpatialRelaxation.TensorBoundCore

/-! Spatial averages for (2.1), including the time-zero trace. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {U : Set (Fin n → ℝ)}

theorem integrable_rate {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
    (N : Network S E) {v : X → S → ℝ} {w : X → Fin n → S → ℝ}
    {a : X → S → Fin n → Fin n → ℝ} {lo hi : ℝ}
    (mv : Measurable v) (mw : Measurable w) (ma : Measurable a)
    (ell : ∀ᵐ x ∂m, Elliptic lo hi (a x)) (en : Integrable (fun x => ‖w x‖^2) m)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) :
    Integrable (fun x => rate N φ (v x) (w x) (a x)) m := by
  obtain ⟨C,_,bound⟩ := rate_bound (n := n) N φ sm kg hi
  have meas := (continuous_rate N φ sm).measurable.comp (mv.prodMk (mw.prodMk ma))
  refine (((integrable_const (1:ℝ)).add en).const_mul C).mono' meas.aestronglyMeasurable ?_
  filter_upwards [ell] with x hx
  exact (Real.norm_eq_abs _).le.trans (bound _ _ _ hx.norm_le)

/-- Regular endpoints for one compactly supported smooth concentration test.
Only the measurable fields and local gradient energy enter besides the PDE. -/
theorem WeakIdentity.endpoints (h : WeakIdentity μ N A b u₀ u p)
    (bd : Bornology.IsBounded U) (supp : ∀ᵐ x ∂μ, x ∈ U)
    (mu : Measurable (Function.uncurry u)) (mp : Measurable (Function.uncurry p))
    (ma : Measurable (Function.uncurry A)) {lo hi : ℝ}
    (ell : ∀ T : ℝ, 0 < T → ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ,
      Elliptic lo hi (A z.1 z.2))
    (energy : ∀ T : ℝ, 0 < T → Integrable (fun z : ℝ × (Fin n → ℝ) => ‖p z.1 z.2‖^2)
      ((volume.restrict (Ioc 0 T)).prod μ))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval
      (primitive (∫ x, φ (u₀ x) ∂μ) (fun t => ∫ x, rate N φ (u t x) (p t x) (A t x) ∂μ)) 0 T) ∧
    ∀ᵐ t, 0 ≤ t → (∫ x, φ (u t x) ∂μ) =
      (∫ x, φ (u₀ x) ∂μ) + ∫ s in (0:ℝ)..t, ∫ x, rate N φ (u s x) (p s x) (A s x) ∂μ := by
  have der := HasCompactSupport.fderiv ℝ kg
  have iv (T : ℝ) (tp : 0 < T) : IntervalIntegrable
      (fun t => ∫ x, rate N φ (u t x) (p t x) (A t x) ∂μ) volume 0 T := by
    rw [intervalIntegrable_iff,uIoc_of_le tp.le]
    exact (integrable_rate N mu mp ma (ell T tp) (energy T tp) sm der).integral_prod_left
  refine ⟨fun T tp => primitiveAC _ (iv T tp), (h.average bd supp sm der).endpoint ?_ iv⟩
  intro T tp
  rw [intervalIntegrable_iff,uIoc_of_le tp.le]
  obtain ⟨C,hC⟩ := kg.exists_bound_of_continuous sm.continuous
  have v : Integrable (fun z : ℝ × (Fin n → ℝ) => φ (u z.1 z.2))
      ((volume.restrict (Ioc 0 T)).prod μ) :=
    (integrable_const C).mono' (sm.continuous.measurable.comp mu).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  exact v.integral_prod_left

end SpatialRDAttractor.Entry
