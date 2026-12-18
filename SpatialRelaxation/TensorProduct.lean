module

public import SpatialRelaxation.SpatialFlow
public import SpatialRelaxation.SelectorJets

/-! Spatial tensorization for tensor diffusion. Adapted from SpatialBarrier.spatialTensorTest
and SpatialBarrier.renormalizedProduct in SelectorJets (Apache-2.0). -/

@[expose] public section

open MeasureTheory Filter Set SpatialBarrier
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y]

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Spatial velocities need only be integrable on almost every time slice.
The exceptional set of times is common to all the concentration tests. -/
theorem tensor_test_ae (μ : Measure Ω) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (f d : Y → ι → ℝ → Ω → ℝ) (K : Y → ℝ) {a b : ℝ}
    (h : ∀ᵐ y ∂ν, ∀ i, SlotLaw a b (slotMean μ f y i) (slotMean μ d y i))
    (hf : ∀ y i t, Integrable (f y i t) μ)
    (hd : ∀ᵐ t ∂volume.restrict (uIoc a b), ∀ y i, Integrable (d y i t) μ)
    (ha : Integrable (Function.uncurry (sampleValue K f a))
      (ν.prod (Measure.pi (fun _ : ι => μ))))
    (hb : Integrable (Function.uncurry (sampleValue K f b))
      (ν.prod (Measure.pi (fun _ : ι => μ))))
    (hv : Integrable (fun p : ℝ × Y × (ι → Ω) => sampleVelocity K f d p.1 p.2.1 p.2.2)
      ((volume.restrict (uIoc a b)).prod (ν.prod (Measure.pi (fun _ : ι => μ))))) :
    (∫ t in a..b, ∫ x, ∫ y, sampleVelocity K f d t y x ∂ν ∂Measure.pi (fun _ : ι => μ)) =
      (∫ x, ∫ y, sampleValue K f b y x ∂ν ∂Measure.pi (fun _ : ι => μ)) -
      ∫ x, ∫ y, sampleValue K f a y x ∂ν ∂Measure.pi (fun _ : ι => μ) := by
  let ρ := Measure.pi (fun _ : ι => μ)
  let τ := volume.restrict (uIoc a b)
  have val (t : ℝ) (y : Y) : (∫ x, sampleValue K f t y x ∂ρ) =
      K y * ∏ i, slotMean μ f y i t := by
    unfold sampleValue slotMean
    rw [integral_const_mul, integral_fintype_prod_eq_prod (μ := fun _ : ι => μ)
      (fun i => f y i t)]
  have vel (t : ℝ) (ht : ∀ y i, Integrable (d y i t) μ) (y : Y) : (∫ x, sampleVelocity K f d t y x ∂ρ) =
      K y * SpatialBarrier.tensorRate Finset.univ (slotMean μ f y) (slotMean μ d y) t := by
    unfold sampleVelocity
    rw [integral_const_mul, spatialRate_integral μ _ _
      (fun i => hf y i t) (fun i => ht y i)]
    rfl
  have hv' : Integrable (fun p : (ℝ × Y) × (ι → Ω) =>
      sampleVelocity K f d p.1.1 p.1.2 p.2) ((τ.prod ν).prod ρ) :=
    ((measurePreserving_prodAssoc τ ν ρ).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hv
  have hta : Integrable (fun y => K y * ∏ i, slotMean μ f y i a) ν :=
    ha.integral_prod_left.congr (Eventually.of_forall (val a))
  have htb : Integrable (fun y => K y * ∏ i, slotMean μ f y i b) ν :=
    hb.integral_prod_left.congr (Eventually.of_forall (val b))
  have hi : Integrable (Function.uncurry fun t y =>
      K y * SpatialBarrier.tensorRate Finset.univ (slotMean μ f y) (slotMean μ d y) t) (τ.prod ν) :=
    hv'.integral_prod_left.congr (((Measure.quasiMeasurePreserving_fst (ν := ν)).ae hd).mono fun p hp => vel p.1 hp p.2)
  rw [← integral_integral_swap hb, ← integral_integral_swap ha]
  have veq (t : ℝ) : (∫ y, ∫ x, sampleValue K f t y x ∂ρ ∂ν) =
      ∫ y, K y * ∏ i, slotMean μ f y i t ∂ν :=
    integral_congr_ae (Eventually.of_forall (val t))
  rw [veq b, veq a]
  rw [← integratedTensor ν Finset.univ (slotMean μ f) (slotMean μ d) K
    (h.mono fun y hy i _ => hy i) hta htb hi]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [hv.prod_right_ae,hd] with t ht ht'
  have hh : Integrable (Function.uncurry (sampleVelocity K f d t)) (ν.prod ρ) := ht
  exact (integral_integral_swap hh).symm.trans
    (integral_congr_ae (Eventually.of_forall (vel t ht')))

end

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ} {g : SpatialFlow S n} [IsProbabilityMeasure (domainMeasure U)]

/-- Product law for a measurable family of compact scalar tests. The single
full-measure set works for all integrable mixtures of the same tests. -/
theorem tensor_product (ν : Measure Y) [SigmaFinite ν] (h : g.Admitted U N q lo hi B)
    (φ : Y → ι → (S → ℝ) → ℝ)
    (smooth : ∀ y i, ContDiff ℝ ∞ (φ y i)) (supp : ∀ y i, HasCompactSupport (φ y i))
    (mf : ∀ i, Measurable (fun p : (Y × ℝ) × (Fin n → ℝ) => φ p.1.1 i (g.u p.1.2 p.2)))
    (mg : ∀ i, Measurable (fun p : (Y × ℝ) × (Fin n → ℝ) =>
      rate N (φ p.1.1 i) (g.u p.1.2 p.2) (g.p p.1.2 p.2) (g.A p.1.2 p.2)))
    (mi : ∀ i, Measurable (fun p : Y × (Fin n → ℝ) => φ p.1 i (g.initial p.2))) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
    let f := fun y i t x => φ y i (g.u t x)
    let v := fun y i t x => rate N (φ y i) (g.u t x) (g.p t x) (g.A t x)
    let ρ := Measure.pi (fun _ : ι => domainMeasure U)
    ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b →
      ∀ w : Y → ℝ, Integrable (Function.uncurry (sampleValue w f a)) (ν.prod ρ) →
      Integrable (Function.uncurry (sampleValue w f b)) (ν.prod ρ) →
      Integrable (fun p : ℝ × Y × (ι → (Fin n → ℝ)) => sampleVelocity w f v p.1 p.2.1 p.2.2)
        ((volume.restrict (uIoc a b)).prod (ν.prod ρ)) →
      (∫ t in a..b, ∫ x, ∫ y, sampleVelocity w f v t y x ∂ν ∂ρ) =
        (∫ x, ∫ y, sampleValue w f b y x ∂ν ∂ρ) -
        ∫ x, ∫ y, sampleValue w f a y x ∂ν ∂ρ := by
  let μ := domainMeasure U
  let f := fun y i t x => φ y i (g.u t x)
  let v := fun y i t x => rate N (φ y i) (g.u t x) (g.p t x) (g.A t x)
  let I := fun y i => ∫ x, φ y i (g.initial x) ∂μ
  have M (i : ι) (_ : i ∈ Finset.univ) := measurableWeakTrace
    (fun y => slotMean μ f y i) (fun y => slotMean μ v y i) (fun y => I y i)
    ((mf i).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    ((mg i).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    ((mi i).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have bounds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      let τ := volume.restrict (uIoc a b)
      (∀ᵐ z ∂τ.prod μ, Elliptic lo hi (g.A z.1 z.2)) ∧
      Integrable (fun z : ℝ × (Fin n → ℝ) => ‖g.p z.1 z.2‖^2) (τ.prod μ) := by
    have hp : 0 < max a b + 1 := (ha.trans (le_max_left _ _)).trans_lt (lt_add_one _)
    have sub : uIoc a b ⊆ Ioc 0 (max a b + 1) :=
      Ioc_subset_Ioc (le_min ha hb) (lt_add_one _).le
    have le : (volume.restrict (uIoc a b)).prod μ ≤
        (volume.restrict (Ioc 0 (max a b + 1))).prod μ :=
      Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl
    exact ⟨ae_mono le (h.data.ell _ hp),(h.data.energy _ hp).mono_measure le⟩
  have loc (y i) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      IntervalIntegrable (slotMean μ v y i) volume a b := by
    obtain ⟨ell,en⟩ := bounds a b ha hb
    have : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
      apply isFiniteMeasure_restrict.mpr
      rw [uIoc,Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    rw [intervalIntegrable_iff]
    exact (integrable_rate N h.data.mu h.data.mp h.data.ma ell en (smooth y i)
      (HasCompactSupport.fderiv ℝ (supp y i))).integral_prod_left
  obtain ⟨D,bd,s⟩ := h.data.bounded
  obtain ⟨T,hT,laws⟩ := commonTensorTimes ν Finset.univ (slotMean μ f) (slotMean μ v) I
    (Eventually.of_forall fun y i _ => loc y i) M
    (Eventually.of_forall fun y i _ => (h.data.weak.endpoints bd s h.data.mu h.data.mp
      h.data.ma h.data.ell h.data.energy (smooth y i) (supp y i)).2)
  refine ⟨T,hT,?_⟩
  intro f₁ v₁ ρ₁ a ha b hb a0 b0 w
  refine tensor_test_ae μ ν f v w
    ((laws a ha b hb a0 b0).mono fun _ hr i => hr i (Finset.mem_univ _)) ?_ ?_
  · intro y i t
    obtain ⟨C,hC⟩ := (supp y i).exists_bound_of_continuous (smooth y i).continuous
    have mt : Measurable (g.u t) := h.data.mu.comp (measurable_const.prodMk measurable_id)
    exact (integrable_const C).mono'
      ((smooth y i).continuous.measurable.comp mt).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  · obtain ⟨ell,en⟩ := bounds a b a0 b0
    filter_upwards [Measure.ae_ae_of_ae_prod ell,en.prod_right_ae] with t he hp y i
    have mt : Measurable (g.u t) := h.data.mu.comp (measurable_const.prodMk measurable_id)
    have pt : Measurable (g.p t) := h.data.mp.comp (measurable_const.prodMk measurable_id)
    have at' : Measurable (g.A t) := h.data.ma.comp (measurable_const.prodMk measurable_id)
    exact integrable_rate N mt pt at' he hp (smooth y i) (HasCompactSupport.fderiv ℝ (supp y i))

end SpatialRDAttractor.Entry
