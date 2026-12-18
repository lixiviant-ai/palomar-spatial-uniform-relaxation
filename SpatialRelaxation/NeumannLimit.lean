module

public import SpatialRelaxation.StrongPair
public import SpatialRelaxation.NeumannSmooth

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {v : X → ℝ} {L : ℝ}

theorem bounded_pair_limit (mf : ∀ j, AEStronglyMeasurable (f j) μ)
    (bf : ∀ j x, |f j x| ≤ L)
    (l : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (v x)))
    {r : X → ℝ} (ir : Integrable r μ) :
    Tendsto (fun j => ∫ x, f j x * r x ∂μ) atTop (𝓝 (∫ x, v x * r x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => L*‖r x‖)
    (fun j => (mf j).mul ir.aestronglyMeasurable) (ir.norm.const_mul L) ?_ ?_
  · intro j
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul,Real.norm_eq_abs (f j x)]
    exact mul_le_mul_of_nonneg_right (bf j x) (norm_nonneg _)
  filter_upwards [l] with x hx
  exact hx.mul tendsto_const_nhds

variable {T : ℝ} {r : ℝ × X → ℝ}

theorem cylinder_rate_integrable (mv : AEStronglyMeasurable v μ)
    (bv : ∀ᵐ x ∂μ, |v x| ≤ L)
    (ir : Integrable r ((volume.restrict (Ioc 0 T)).prod μ)) :
    Integrable (fun y => v y.2 * r y) ((volume.restrict (Ioc 0 T)).prod μ) := by
  refine ir.bdd_mul (mv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd) (c := L) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae bv] with x hx
  rwa [Real.norm_eq_abs]

theorem cylinder_rate_limit (mf : ∀ j, Measurable (f j))
    (bf : ∀ j x, |f j x| ≤ L)
    (l : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (v x)))
    (ir : Integrable r ((volume.restrict (Ioc 0 T)).prod μ)) :
    Tendsto (fun j => ∫ y, f j y.2 * r y ∂((volume.restrict (Ioc 0 T)).prod μ))
      atTop (𝓝 (∫ y, v y.2 * r y ∂((volume.restrict (Ioc 0 T)).prod μ))) :=
  bounded_pair_limit (f := fun j y => f j y.2) (v := fun y => v y.2)
    (fun j => ((mf j).comp measurable_snd).aestronglyMeasurable)
    (fun j y => bf j y.2) (Measure.quasiMeasurePreserving_snd.ae l) ir

end SpatialRDAttractor.Entry

