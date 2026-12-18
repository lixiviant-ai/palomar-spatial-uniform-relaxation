module

public import SpatialRelaxation.TensorCompact

/- Adapted from Spatial.Part02 (Apache-2.0) to the tensor weak identity. -/
@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff
open SpatialBarrier (SmoothMixture jetIntegrable frozenFactor frozenTranslations mixtureKernel
  sampleValue sampleVelocity spatialRate sampleEnergy sampleEndpoint integrableDifferentiatedProduct)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E ι Y : Type*} [Fintype S] [Fintype E] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Y] {U : Set (Fin n → ℝ)} {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

open SpatialBarrier (centers centersProb centersConvolution slotConvolution slotNeg displacementIntegral)

/-- One set of regular endpoints works for every continuous kernel
supported in the center box. The spatial rate is jointly integrable. -/
theorem tensor_convolved_test [IsProbabilityMeasure (domainMeasure U)]
    (h : f.Admitted U N q lo hi B)
    (ψ : ι → (S → ℝ) → ℝ) (sm : ∀ i, ContDiff ℝ ∞ (ψ i))
    (sp : ∀ i, HasCompactSupport (ψ i)) (np : ∀ i x, 0 ≤ ψ i x)
    (D : Set (ι → S → ℝ)) (cb : IsCompact D) (pb : volume D ≠ 0) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b → ∀ W : (ι → S → ℝ) → ℝ,
      Continuous W → (∀ z, z ∉ D → W z = 0) →
      let Φ := slotConvolution ψ W
      let ρ := Measure.pi (fun _ : ι => domainMeasure U)
      Integrable (fun y : ℝ × (ι → Fin n → ℝ) =>
        sampleRate N Φ (f.u y.1 ∘ y.2) (f.p y.1 ∘ y.2) (f.A y.1 ∘ y.2))
        ((volume.restrict (uIoc a b)).prod ρ) ∧
      (∫ t in a..b, ∫ x, sampleRate N Φ (f.u t ∘ x) (f.p t ∘ x) (f.A t ∘ x) ∂ρ) =
        (∫ x, Φ (f.u b ∘ x) ∂ρ) - ∫ x, Φ (f.u a ∘ x) ∂ρ := by
  have : Measure.IsNegInvariant (volume : Measure (ι → S → ℝ)) := slotNeg
  let ν := centers volume D
  have : CompactSpace D := isCompact_iff_compactSpace.mp cb
  have : IsProbabilityMeasure ν := centersProb volume cb.measurableSet pb cb.measure_lt_top.ne
  let c := fun (y : D) (i : ι) => -(y.val i)
  have cc (i) : Continuous (fun y => c y i) := ((continuous_apply i).comp continuous_subtype_val).neg
  obtain ⟨T,hT,law⟩ := tensor_compact_product ν h ψ c cc sm sp
  refine ⟨T,hT,?_⟩
  intro a ha b hb a0 b0 W cw out
  let w := fun y : D => (volume D).toReal*W y
  have eq : slotConvolution ψ W = mixtureKernel ν w (fun y i z => ψ i (z+c y i)) := by
    funext z
    exact (displacementIntegral ψ np (fun i => (sm i).continuous) W z).trans
      (centersConvolution (volume : Measure (ι → S → ℝ)) cb.measurableSet pb cb.measure_lt_top.ne W out ψ z).symm
  rw [eq]
  exact law a ha b hb a0 b0 w (continuous_const.mul (cw.comp continuous_subtype_val))

end SpatialRDAttractor.Entry
