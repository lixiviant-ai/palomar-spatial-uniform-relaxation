module

public import SpatialRelaxation.NeumannPassage

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    {lo hi K : ℝ}

set_option maxHeartbeats 600000 in
/-- Extension of separated smooth spatial tests to bounded Sobolev tests,
with the prescribed initial trace and an integrable time derivative. -/
theorem AverageData.sobolev_pair (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (m₀ : Measurable u₀) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (domainMeasure U),
      ‖b z.1 z.2‖ ≤ L)
    (hv : SobolevGradient (domainMeasure U) v a)
    (bv : ∀ᵐ x ∂domainMeasure U, |v x| ≤ K) :
    let V := fun t => ∫ x, v x * rate N φ (u t x) (p t x) (A t x) -
      ∑ k, a x k * flux φ (u t x) (p t x) (A t x) (b t x) k ∂domainMeasure U
    (∀ T > (0:ℝ), IntervalIntegrable V volume 0 T) ∧
      ∀ᵐ t : ℝ, 0 < t → (∫ x, v x * φ (u t x) ∂domainMeasure U) =
        (∫ x, v x * φ (u₀ x) ∂domainMeasure U) + ∫ s in (0:ℝ)..t, V s := by
  intro V
  let _ := domainProbability op bd ne
  let D := domainMeasure U
  let R := fun y : ℝ × (Fin n → ℝ) => rate N φ (u y.1 y.2) (p y.1 y.2) (A y.1 y.2)
  let G := fun y : ℝ × (Fin n → ℝ) => flux φ (u y.1 y.2) (p y.1 y.2) (A y.1 y.2) (b y.1 y.2)
  have ir (T : ℝ) (ht : 0 < T) : Integrable R ((volume.restrict (Ioc 0 T)).prod D) :=
    integrable_rate N h.mu h.mp h.ma (h.ell T ht) (h.energy T ht) sm (kg.fderiv ℝ)
  have mg (T : ℝ) (ht : 0 < T) (k) :
      MemLp (fun y => G y k) 2 ((volume.restrict (Ioc 0 T)).prod D) := by
    have m := h.flux_component sm kg mb bb T ht k
    exact (memLp_two_iff_integrable_sq m.1.aestronglyMeasurable).mpr m.2
  constructor
  · intro T ht
    rw [intervalIntegrable_iff,uIoc_of_le ht.le]
    exact ((cylinder_rate_integrable hv.1.aestronglyMeasurable bv (ir T ht)).sub
      (cylinder_integrable hv.2.1 (mg T ht))).integral_prod_left
  obtain ⟨L,f,_,cs,ks,bf,l,mf,df⟩ := hv.bounded_smooth_approx op bd ne bv
  have eq (j : ℕ) := (h.pair sm kg (cs j) (ks j) mb bb).endpoint
    (fun T ht => by
      rw [intervalIntegrable_iff,uIoc_of_le ht.le]
      exact (h.pair_integrable sm kg (cs j) (ks j) mb bb T ht).1.integral_prod_left)
    (fun T ht => by
      rw [intervalIntegrable_iff,uIoc_of_le ht.le]
      exact (h.pair_integrable sm kg (cs j) (ks j) mb bb T ht).2.1.integral_prod_left)
  have lim (w : (Fin n → ℝ) → S → ℝ) (mw : Measurable w) :
      Tendsto (fun j => ∫ x, f j x * φ (w x) ∂D) atTop (𝓝 (∫ x, v x * φ (w x) ∂D)) := by
    obtain ⟨P,hp⟩ := kg.exists_bound_of_continuous sm.continuous
    exact bounded_pair_limit (fun j => (cs j).continuous.aestronglyMeasurable) bf l
      ((integrable_const P).mono' (sm.continuous.measurable.comp mw).aestronglyMeasurable
        (ae_of_all _ fun x => hp (w x)))
  filter_upwards [ae_all_iff.mpr eq] with t ht tp
  have step := cylinder_passage (d := fun j => coordGradient (f j)) tp
    (fun j => (cs j).continuous.measurable) bf l hv.1.aestronglyMeasurable bv
    hv.2.1 mf df (ir t tp) (mg t tp)
  have mt : Measurable (u t) := h.mu.comp (measurable_const.prodMk measurable_id)
  exact tendsto_nhds_unique (lim _ mt) (((lim _ m₀).add step).congr'
    (Eventually.of_forall fun j => (ht j tp.le).symm))

end SpatialRDAttractor.Entry

