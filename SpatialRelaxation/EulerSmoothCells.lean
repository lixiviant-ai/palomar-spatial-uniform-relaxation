module

public import SpatialRelaxation.EulerGlobalLaw
public import SpatialRelaxation.EulerNodeRegular
public import SpatialRelaxation.EulerCellSpatialLimit

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T M B τ : ℝ} {u₀ : (Fin n → ℝ) → ℝ} {u f : ℝ × (Fin n → ℝ) → ℝ}
    {F : Fin n → ℝ × (Fin n → ℝ) → ℝ}

theorem CapEquation.smooth_cells (eq : CapEquation U T M B u₀ u f F)
    (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T-1)
    {b : ℕ → (Fin n → ℝ) → ℝ} (sb : ∀ j, ContDiff ℝ ∞ (b j))
    (kb : ∀ j, HasCompactSupport (b j)) (bb : ∀ j x, |b j x| ≤ M)
    (stop : ∀ j ≥ m, b j = 0) :
    |(∫ x, cellTime τ m u₀ u b x ∂domainMeasure U) +
      (∫ z, cellBlend τ m b z * f z ∂cylMeasure U T) -
      (∑ k, ∫ z, cellBlend τ m (fun j x => coordGradient (b j) x k) z *
        F k z ∂cylMeasure U T)| ≤ B := by
  obtain ⟨cc,grad,⟨L,bc⟩,ce⟩ := node_regular (U := U) sb kb m stop
  have cb (j) := (sb j).continuous
  have hu := eq.val.integrable (by norm_num)
  have h := eq.law.blend hu (eq.source.integrable (by norm_num))
    (fun k => (eq.flux k).integrable (by norm_num)) tp m mt cb cc grad bb bc (stop m le_rfl) ce
  obtain ⟨it,e⟩ := euler_cell_sum tp m (mt.trans (sub_le_self _ zero_le_one)) hu cb bb
  have ii : Integrable (fun x => b 0 x * u₀ x) (domainMeasure U) :=
    (grad 0).1.integrable_mul eq.init
  rw [e,← integral_add ii it] at h
  have comm (x) : b 0 x * u₀ x = u₀ x * b 0 x := mul_comm _ _
  simp_rw [comm] at h
  exact h

end SpatialRDAttractor.Entry
