module

public import SpatialRelaxation.TensorProduct
public import SpatialRelaxation.TensorMarginal
public import SpatialRelaxation.TensorMixture
public import SpatialRelaxation.TensorTranslated

/- Adapted from Spatial.Part02 (Apache-2.0). All coefficients and
root gradients are sampled at the actual space-time points. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open SpatialBarrier (SmoothMixture jetIntegrable frozenFactor frozenTranslations mixtureKernel
  sampleValue sampleVelocity spatialRate sampleEnergy sampleEndpoint integrableDifferentiatedProduct)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E ι Y : Type*} [Fintype S] [Fintype E] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Y] {U : Set (Fin n → ℝ)} {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}


variable [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y]
    [IsProbabilityMeasure (domainMeasure U)]

/-- Chain rule for translated products with a compact parameter space.
There is a common full-measure set of endpoints for every continuous
weight. Time-slice gradient integrability is used only almost everywhere. -/
theorem tensor_compact_product (ν : Measure Y) [IsProbabilityMeasure ν]
    (h : f.Admitted U N q lo hi B)
    (ψ : ι → (S → ℝ) → ℝ) (c : Y → ι → S → ℝ)
    (cc : ∀ i, Continuous (fun y => c y i))
    (sm : ∀ i, ContDiff ℝ ∞ (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i)) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b → ∀ w : Y → ℝ, Continuous w →
      let Φ := mixtureKernel ν w (fun y i z => ψ i (z + c y i))
      let ρ := Measure.pi (fun _ : ι => domainMeasure U)
      Integrable (fun y : ℝ × (ι → Fin n → ℝ) =>
        sampleRate N Φ (f.u y.1 ∘ y.2) (f.p y.1 ∘ y.2) (f.A y.1 ∘ y.2))
        ((volume.restrict (uIoc a b)).prod ρ) ∧
      (∫ t in a..b, ∫ x, sampleRate N Φ (f.u t ∘ x) (f.p t ∘ x) (f.A t ∘ x) ∂ρ) =
        (∫ x, Φ (f.u b ∘ x) ∂ρ) - ∫ x, Φ (f.u a ∘ x) ∂ρ := by
  let μ := domainMeasure U
  let φ := fun y i z => ψ i (z + c y i)
  have s2 (i : ι) : ContDiff ℝ 2 (ψ i) :=
    (sm i).of_le (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
  have smooth (y : Y) (i : ι) : ContDiff ℝ ∞ (φ y i) :=
    (sm i).comp (contDiff_id.add (contDiff_const (c := c y i)))
  have supp (y : Y) (i : ι) : HasCompactSupport (φ y i) :=
    (sp i).comp_homeomorph (Homeomorph.addRight (c y i))
  have proj : Measurable (fun p : (Y × ℝ) × (Fin n → ℝ) => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have mφ (i : ι) : Measurable (fun p : (Y × ℝ) × (Fin n → ℝ) =>
      φ p.1.1 i (f.u p.1.2 p.2)) :=
    (sm i).continuous.measurable.comp ((h.data.mu.comp proj).add
      ((cc i).measurable.comp (measurable_fst.comp measurable_fst)))
  have mv (i : ι) : Measurable (fun p : (Y × ℝ) × (Fin n → ℝ) =>
      rate N (φ p.1.1 i) (f.u p.1.2 p.2) (f.p p.1.2 p.2) (f.A p.1.2 p.2)) :=
    (continuous_translatedRate (n := n) N _ (s2 i)).measurable.comp
      (((cc i).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        ((h.data.mu.comp proj).prodMk ((h.data.mp.comp proj).prodMk (h.data.ma.comp proj))))
  have mi (i : ι) : Measurable (fun p : Y × (Fin n → ℝ) => φ p.1 i (f.initial p.2)) :=
    (sm i).continuous.measurable.comp
      ((h.mi.comp measurable_snd).add ((cc i).measurable.comp measurable_fst))
  obtain ⟨T,ht,law⟩ := tensor_product ν h φ smooth supp mφ mv mi
  refine ⟨T,ht,?_⟩
  intro a ha b hb a0 b0 w cw Φ ρ
  have kw : HasCompactSupport w := isClosed_tsupport w |>.isCompact
  have bw := kw.exists_bound_of_continuous cw
  have bp (i : ι) := (sp i).exists_bound_of_continuous (sm i).continuous
  have us (t : ℝ) : Measurable (f.u t) := h.data.mu.comp (measurable_const.prodMk measurable_id)
  have endpoint (t : ℝ) := sampleEndpoint ν μ w
    (fun y i x => ψ i (f.u t x + c y i)) cw.measurable bw
    (fun i => (sm i).continuous.measurable.comp (((us t).comp measurable_snd).add
      ((cc i).measurable.comp measurable_fst)))
    (fun i => (bp i).imp fun _ h y x => h (f.u t x + c y i))
  have frozen := frozenTranslations ν w c ψ cw kw cc s2 sp
  have step (t : ℝ) (x : ι → Fin n → ℝ) :=
    tensor_mixtureRate ν w φ N f.A f.u f.p t x (frozen _) (fun i =>
      rate_jet_integrable (frozen _ i) _ _ _)
  let τ := volume.restrict (uIoc a b)
  have : IsFiniteMeasure τ := by
    apply isFiniteMeasure_restrict.mpr
    rw [uIoc,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let M := τ.prod (ν.prod ρ)
  let Yp := fun q : ℝ × Y × (ι → Fin n → ℝ) => q.2.1
  let P := fun i (q : ℝ × Y × (ι → Fin n → ℝ)) => (q.1,q.2.2 i)
  have my : Measurable Yp := measurable_fst.comp measurable_snd
  have mP (i : ι) : Measurable (P i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  let F := fun i (q : ℝ × Y × (ι → Fin n → ℝ)) =>
    ψ i (f.u q.1 (q.2.2 i) + c (Yp q) i)
  let D := fun i (q : ℝ × Y × (ι → Fin n → ℝ)) =>
    rate N (fun z => ψ i (z + c (Yp q) i))
      (f.u q.1 (q.2.2 i)) (f.p q.1 (q.2.2 i)) (f.A q.1 (q.2.2 i))
  have mF (i : ι) : Measurable (F i) :=
    (sm i).continuous.measurable.comp ((h.data.mu.comp (mP i)).add ((cc i).measurable.comp my))
  have iD (i : ι) : Integrable (D i) M := by
    obtain ⟨ell,en⟩ := sample_physical ν h a0 b0 i
    exact tensor_sampledVelocityInt N M lo hi (ψ i) (s2 i) (sp i) (fun y => c y i) (cc i)
      Yp my _ (h.data.mu.comp (mP i)) _ (h.data.mp.comp (mP i)) _ (h.data.ma.comp (mP i)) ell en
  have integr := integrableDifferentiatedProduct M (w ∘ Yp) F D
    (cw.measurable.comp my) (bw.imp fun _ h q => h (Yp q)) mF
    (fun i => (bp i).imp fun _ h q => h (f.u q.1 (q.2.2 i) + c (Yp q) i)) iD
  let F₀ := fun y i t x => φ y i (f.u t x)
  let D₀ := fun y i t x => rate N (φ y i) (f.u t x) (f.p t x) (f.A t x)
  have full : Integrable (fun q : ℝ × Y × (ι → Fin n → ℝ) =>
      sampleVelocity w F₀ D₀ q.1 q.2.1 q.2.2) M := by
    simp only [sampleVelocity,spatialRate,ite_apply]
    exact integr
  constructor
  · have swap : MeasurePreserving Prod.swap (ρ.prod ν) (ν.prod ρ) := Measure.measurePreserving_swap
    have pull := ((MeasurePreserving.id τ).prod swap).comp (measurePreserving_prodAssoc τ ρ ν)
    have int := pull.integrable_comp_of_integrable full
    exact int.integral_prod_left.congr (Eventually.of_forall fun y => step y.1 y.2)
  · change (∫ t in a..b, ∫ x, sampleRate N (mixtureKernel ν w φ)
      (f.u t ∘ x) (f.p t ∘ x) (f.A t ∘ x) ∂ρ) = _
    simp_rw [← step]
    exact law a ha b hb a0 b0 w (endpoint a) (endpoint b) full

end SpatialRDAttractor.Entry
