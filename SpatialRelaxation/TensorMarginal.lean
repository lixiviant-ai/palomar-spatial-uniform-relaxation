module

public import SpatialRelaxation.TensorSample
public import SpatialRelaxation.SpatialFlow

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open SpatialBarrier (SmoothMixture jetIntegrable frozenFactor frozenTranslations mixtureKernel
  sampleValue sampleVelocity spatialRate sampleEnergy sampleEndpoint integrableDifferentiatedProduct)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E ι Y : Type*} [Fintype S] [Fintype E] [Fintype ι]
    [MeasurableSpace Y] {U : Set (Fin n → ℝ)} {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}


private theorem applyRateJet {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure Y} {g : Y → D →L[ℝ] F}
    (h : jetIntegrable g ν) (x : D) : jetIntegrable (fun y => g y x) ν :=
  (ContinuousLinearMap.apply ℝ F x).integrable_comp h

theorem rate_jet_integrable {ν : Measure Y} {F : Y → (S → ℝ) → ℝ}
    (h : SmoothMixture ν F) (z : S → ℝ) (p : Fin n → S → ℝ)
    (A : S → Fin n → Fin n → ℝ) :
    Integrable (fun y => rate N (F y) z p A) ν := by
  have hx : Integrable (fun y => fderiv ℝ (F y) z (N.field z)) ν :=
    applyRateJet (h.first z) (N.field z)
  have hk (k : Fin n) (_ : k ∈ Finset.univ) : Integrable
      (fun y => fderiv ℝ (fderiv ℝ (F y)) z (gradient z p k)
        (diffusion A (gradient z p) k)) ν :=
    applyRateJet (applyRateJet (h.second z) (gradient z p k)) _
  exact hx.sub (integrable_finsetSum _ hk)

/-- Restrict the physical energy and ellipticity to a sample in a
finite time window. The marginal on the sample is the original domain law. -/
theorem sample_physical [IsProbabilityMeasure (domainMeasure U)]
    (ν : Measure Y) [IsProbabilityMeasure ν] (h : f.Admitted U N q lo hi B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ι) :
    let τ := volume.restrict (uIoc a b)
    let μ := domainMeasure U
    let M := τ.prod (ν.prod (Measure.pi (fun _ : ι => μ)))
    (∀ᵐ y ∂M, Elliptic lo hi (f.A y.1 (y.2.2 i))) ∧
      Integrable (fun y => ‖f.p y.1 (y.2.2 i)‖^2) M := by
  let τ := volume.restrict (uIoc a b)
  let μ := domainMeasure U
  have : IsFiniteMeasure τ := by
    apply isFiniteMeasure_restrict.mpr
    rw [uIoc,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have m : τ.prod μ ≤ (volume.restrict (Ioc 0 (max a b + 1))).prod μ :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc (le_min ha hb) (le_add_of_nonneg_right zero_le_one)) le_rfl) le_rfl
  have tp := lt_of_le_of_lt (ha.trans (le_max_left a b)) (lt_add_one (max a b))
  have eval := measurePreserving_eval (fun _ : ι => μ) i
  have hs : MeasurePreserving Prod.snd (ν.prod (Measure.pi (fun _ : ι => μ)))
      (Measure.pi (fun _ : ι => μ)) := measurePreserving_snd
  have hp := (MeasurePreserving.id τ).prod (eval.comp hs)
  exact ⟨hp.quasiMeasurePreserving.ae (ae_mono m (h.data.ell _ tp)),
    sampleEnergy τ ν μ (fun t x => ‖f.p t x‖^2) ((h.data.energy _ tp).mono_measure m) i⟩

end SpatialRDAttractor.Entry
