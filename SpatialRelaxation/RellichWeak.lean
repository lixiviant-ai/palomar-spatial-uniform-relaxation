module

public import SpatialRelaxation.WindowPoincare
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- Simultaneous subsequential convergence on all measurable subregions.
No countability assumption on the family of subregions is needed. -/
theorem rellich_set_convergence {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [SecondCountableTopology (Lp ℝ 2 μ)]
    (u : ℕ → Lp ℝ 2 μ) (R : ℝ) (hu : ∀ j, ‖u j‖ ≤ R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ s : Set X, MeasurableSet s →
      ∃ c : ℝ, Tendsto (fun j => ∫ x in s, u (σ j) x ∂μ) atTop (𝓝 c) := by
  let H := Lp ℝ 2 μ
  let v := fun j => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u j))
  have bd (j) : v j ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R := by
    change InnerProductSpace.toDual ℝ H (u j) ∈ Metric.closedBall (0 : StrongDual ℝ H) R
    rw [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
    exact hu j
  obtain ⟨w,_,σ,sm,lim⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 R bd
  refine ⟨σ,sm,?_⟩
  intro s hs
  let a : H := indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ)
  have c : Continuous (fun v : WeakDual ℝ H => v a) := WeakDual.eval_continuous a
  refine ⟨w a,(c.continuousAt.tendsto.comp lim).congr' (Eventually.of_forall fun j => ?_)⟩
  change ⟪u (σ j),a⟫ = _
  rw [real_inner_comm]
  exact L2.inner_indicatorConstLp_one hs _ _

theorem rellich_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (m : MemLp f 2 μ) : ‖m.toLp f‖^2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  simp [hx,sq]

theorem rellich_weak (bd : Bornology.IsBounded U)
    (f : ℕ → (Fin n → ℝ) → ℝ) (cf : ∀ j, Continuous (f j))
    {B : ℝ} (b : ∀ j, (∫ x in U, f j x ^ 2) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ s : Set (Fin n → ℝ), MeasurableSet s → s ⊆ U →
      ∃ c : ℝ, Tendsto (fun j => ∫ x in s, f (σ j) x) atTop (𝓝 c) := by
  let μ := volume.restrict U
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact bd.measure_lt_top⟩
  have m (j) : MemLp (f j) 2 μ := (memLp_two_iff_integrable_sq
    (cf j).aestronglyMeasurable).mpr (boundedIntegrable bd ((cf j).pow 2))
  have nrm (j) : ‖(m j).toLp (f j)‖ ≤ Real.sqrt B :=
    Real.le_sqrt_of_sq_le (by rw [rellich_norm_sq]; exact b j)
  let _ : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨σ,sm,lim⟩ := rellich_set_convergence μ _ _ nrm
  refine ⟨σ,sm,?_⟩
  intro s hs sub
  obtain ⟨c,l⟩ := lim s hs
  refine ⟨c,l.congr' (Eventually.of_forall fun j => ?_)⟩

  rw [show (∫ x in s, (m (σ j)).toLp (f (σ j)) x ∂μ) = ∫ x in s, f (σ j) x ∂μ from
    integral_congr_ae (ae_restrict_of_ae (m (σ j)).coeFn_toLp)]
  unfold μ
  rw [Measure.restrict_restrict hs,inter_eq_left.mpr sub]

end SpatialRDAttractor.Entry

