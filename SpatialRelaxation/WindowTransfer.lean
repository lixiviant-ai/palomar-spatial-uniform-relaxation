module

public import SpatialRelaxation.WindowIdentity
public import SpatialRelaxation.WindowComposition

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

variable {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}

variable {q : S → ℝ} {B F P T : ℝ}
    {w : ∀ i, PresenceFamily N n hi i}
    {v : ℝ → (Fin n → ℝ) → S → ℝ} {R : Set ℝ}

/-- Uniform interval estimates follow from the actual weak identity.
The sole domain estimate used here is the smooth spatial Poincaré inequality. -/
theorem WindowIdentity.track (h : WindowIdentity μ q w lo B F A p v R)
    (hl : 0 < lo) (hp : 0 ≤ P)
    (pc : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ) ≤ P * ∫ x, ∑ k, coordGradient f x k ^ 2 ∂μ)
    (T : ℝ) : WindowTrack μ q w lo B F P T v R := by
  have mv (r : ℝ) : Measurable (v r) := h.meas.comp (measurable_const.prodMk measurable_id)
  have mp (r : ℝ) : Measurable (p r) := h.mp.comp (measurable_const.prodMk measurable_id)
  have nz (a t : ℝ) (ha : 0 ≤ a) :
      ∀ᵐ y ∂(volume.restrict (Ioc a t)).prod μ, ∀ k, 0 ≤ v y.1 y.2 k := by
    have s : MeasurableSet {y : ℝ × (Fin n → ℝ) | ∀ k, 0 ≤ v y.1 y.2 k} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun k =>
        measurableSet_le measurable_const ((measurable_pi_apply k).comp h.meas)
    apply (Measure.ae_prod_iff_ae_ae s).mpr
    filter_upwards [ae_restrict_of_ae h.full,ae_restrict_mem measurableSet_Ioc] with r hr m
    exact h.nn r (hr (ha.trans m.1.le))
  have len {a t : ℝ} (ha : a ∈ R) (hat : a ≤ t) (ht : t ≤ T) :
      ((volume.restrict (Ioc a t)).prod μ).real univ ≤ T := by
    rw [measureReal_def,← univ_prod_univ,Measure.prod_prod,measure_univ (μ := μ),
      mul_one,Measure.restrict_apply_univ,← measureReal_def,Real.volume_real_Ioc_of_le hat]
    exact (sub_le_self _ (h.nonneg a ha)).trans ht
  have cost (a : ℝ) (ha : a ∈ R) (t : ℝ) (ht : t ∈ R) (hat : a ≤ t) (htT : t ≤ T)
      (i : S) (j : ℕ) :=
    (w i).window_budget hl j (mv a) (mv t) (h.nn a ha) (h.nn t ht) h.meas h.mp h.ma
      (h.interval a ha t ht hat).1 (h.interval a ha t ht hat).2.1 (nz a t (h.nonneg a ha))
      (len ha hat htT) (h.interval a ha t ht hat).2.2.1 ((h.interval a ha t ht hat).2.2.2 i j)
  refine ⟨h.zero,h.full,h.nonneg,h.meas,h.nn,h.entropy_bound,
    fun a ha t ht hat htT i j => (cost a ha t ht hat htT i j).1,?_,?_⟩
  · intro a ha t ht hat htT i j
    obtain ⟨_,_,_,_,G,ig,bg,hg⟩ := cost a ha t ht hat htT i j
    refine ⟨G,ig,?_,hg⟩
    have sub : volume.restrict (Ioc a t) ≤ volume.restrict (Ioi 0) :=
      Measure.restrict_mono (fun _ hy => (h.nonneg a ha).trans_lt hy.1) le_rfl
    filter_upwards [ae_mono sub h.grad,Measure.ae_ae_of_ae_prod bg,ig.prod_right_ae,
      Measure.ae_ae_of_ae_prod (nz a t (h.nonneg a ha))] with r gr bgr ir nr
    obtain ⟨_,_,iv,bv⟩ := window_composition hp pc (mv r) (mp r) nr gr ((w i).sf j) ((w i).kf j)
    exact bv.trans (mul_le_mul_of_nonneg_left (integral_mono_ae iv ir bgr) hp)
  · intro a ha t ht hat htT i j
    obtain ⟨_,ir,nn,ub,_⟩ := cost a ha t ht hat htT i j
    exact ⟨Function.uncurry p,Function.uncurry A,(h.interval a ha t ht hat).1,ir,nn,ub⟩

end SpatialRDAttractor.Entry

