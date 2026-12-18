module

public import SpatialRelaxation.TensorLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter Topology MeasureTheory

namespace SpatialRDAttractor.Entry

/-- Integrated cutoff error on an arbitrary measure space, including a
finite space-time cylinder. Only square integrability of the gradient and
measurability of the concentrations are used. -/
theorem integral_cutoff_error {S X ι : Type*} [Fintype S] [MeasurableSpace X]
    {n : ℕ} {μ : Measure X} {q : S → ℝ} {z : X → S → ℝ} {p : X → Fin n → S → ℝ}
    {l : Filter ι} [l.IsCountablyGenerated] {M ε : ι → ℝ}
    (hq : ∀ i, 0 < q i) (hz : Measurable z)
    (hp : Integrable (fun x => ‖p x‖ ^ 2) μ)
    (C : ℝ) (hm : Tendsto M l atTop) (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun j => ∫ x, if M j ≤ shiftedH q (z x) (ε j) then C * ‖p x‖ ^ 2 else 0 ∂μ)
      l (𝓝 0) := by
  let F (j : ι) (x : X) := if M j ≤ shiftedH q (z x) (ε j) then C * ‖p x‖ ^ 2 else 0
  have meas (j : ι) : AEStronglyMeasurable (F j) μ := by
    have hset : MeasurableSet {x | M j ≤ shiftedH q (z x) (ε j)} :=
      measurableSet_le measurable_const ((continuous_shiftedH hq (ε j)).measurable.comp hz)
    refine ((hp.const_mul C).indicator hset).aestronglyMeasurable.congr ?_
    filter_upwards with x
    by_cases h : M j ≤ shiftedH q (z x) (ε j) <;> simp [Set.indicator, F, h]
  have bound (j : ι) (x : X) : ‖F j x‖ ≤ |C| * ‖p x‖ ^ 2 := by
    unfold F
    split
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖p x‖)]
    · rw [norm_zero]
      positivity
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := l)
    (F := F) (f := fun _ => (0 : ℝ)) (fun x => |C| * ‖p x‖ ^ 2)
    (Eventually.of_forall meas) (Eventually.of_forall fun j => Eventually.of_forall (bound j))
    (hp.const_mul |C|) (Eventually.of_forall fun x =>
      tendsto_cutoff_error hq (z x) (p x) C hm he)
  simpa only [integral_zero] using h

end SpatialRDAttractor.Entry
