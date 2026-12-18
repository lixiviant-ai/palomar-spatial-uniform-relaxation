module

public import SpatialRelaxation.TensorCellLimit
public import SpatialRelaxation.TensorBoundCore

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

/-- Extract the diffusion tensors and the drift jointly, so that both
cell averages converge along a single refinement. -/
theorem tensor_cell_joint {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    [IsProbabilityMeasure (domainMeasure U)] {T lo hi Z : ℝ} {h : ℕ → ℝ}
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, ∃ m : ℕ, (m:ℝ)*h j=T)
    (A : ℝ × (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (b : ℝ × (Fin n → ℝ) → Fin n → ℝ) (ma : Measurable A) (mb : Measurable b)
    (ell : ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z))
    (hb : ∀ᵐ z ∂cylMeasure U T, ∀ k, |b z k| ≤ Z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ᵐ z ∂cylMeasure U T, Tendsto (fun j i k l =>
        eulerCell (gridCell (h (σ j)) ⌊z.1/h (σ j)⌋₊) (fun r => A r i k l) z.2)
        atTop (𝓝 (A z))) ∧
      (∀ᵐ z ∂cylMeasure U T, Tendsto (fun j k =>
        eulerCell (gridCell (h (σ j)) ⌊z.1/h (σ j)⌋₊) (fun r => b r k) z.2)
        atTop (𝓝 (b z))) := by
  let f : (S × Fin n × Fin n) ⊕ Fin n → ℝ × (Fin n → ℝ) → ℝ
    | .inl (i,k,l) => fun z => A z i k l
    | .inr k => fun z => b z k
  have hf (j) : MemLp (f j) 2 (cylMeasure U T) := by
    rcases j with ⟨i,k,l⟩ | k
    · have m : Measurable (fun z => A z i k l) :=
        (measurable_pi_apply l).comp ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp ma))
      exact MemLp.of_bound m.aestronglyMeasurable hi (ell.mono fun _ e => e.coeff_le i k l)
    exact MemLp.of_bound ((measurable_pi_apply k).comp mb).aestronglyMeasurable Z
      (hb.mono fun _ e => e k)
  obtain ⟨σ,mono,lim⟩ := tensor_cell_limit hp ht mt f hf
  refine ⟨σ,mono,lim.mono fun z hz => ?_,lim.mono fun z hz => ?_⟩
  · exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k =>
      tendsto_pi_nhds.mpr fun l => hz (.inl (i,k,l))
  exact tendsto_pi_nhds.mpr fun k => hz (.inr k)

end SpatialRDAttractor.Entry
