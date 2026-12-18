module

public import SpatialRelaxation.EulerSampleLimit
public import SpatialRelaxation.EulerSampleAE

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

/-- One subsequence recovers all tensor entries from their cell averages.
The next grid node stores the average over the current cell. -/
theorem tensor_cell_limit {n : ℕ} {U : Set (Fin n → ℝ)}
    {I : Type*} [Fintype I] [IsProbabilityMeasure (domainMeasure U)]
    {T : ℝ} {h : ℕ → ℝ} (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, ∃ m : ℕ, (m:ℝ)*h j=T) (u : I → ℝ × (Fin n → ℝ) → ℝ)
    (hu : ∀ i, MemLp (u i) 2 (cylMeasure U T)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂cylMeasure U T, ∀ i,
      Tendsto (fun j => eulerCell (gridCell (h (σ j)) ⌊z.1/h (σ j)⌋₊) (u i) z.2)
        atTop (𝓝 (u i z)) := by
  choose m hm using mt
  obtain ⟨σ,mono,conv⟩ := euler_sample_ae
    (u := fun j i => cellSample (h j) (m j) 1 (u i))
    (fun j i => (cellSample_norm (hp j) _ (hm j) (hu i) 1).1) hu
    (fun i => cellSample_limit hp ht hm (hu i) 1)
  refine ⟨σ,mono,?_⟩
  filter_upwards [cyl_interior U T,conv] with z hz hc i
  refine (hc i).congr' ?_
  filter_upwards [mono.tendsto_atTop.eventually (euler_sample_inside hp ht hm 1 hz.1 hz.2)]
    with j hj
  have hj' : ⌊z.1/h (σ j)⌋₊ < m (σ j) := hj.2
  simp only [cellSample,gridNode,ite_eq_left hj',zero_add]

end SpatialRDAttractor.Entry
