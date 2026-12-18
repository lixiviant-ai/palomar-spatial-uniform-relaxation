module

public import SpatialRelaxation.EulerGridPair
public import SpatialRelaxation.EulerBoundedGrid

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} {h : ℕ → ℝ} {m : ℕ → ℕ} {T K : ℝ}

theorem euler_grid_subsequence [Fintype S] (hp : ∀ j, 0 < h j)
    (ht : Tendsto h atTop (𝓝 0)) (mt : ∀ j, (m j:ℝ)*h j=T)
    {u : S → ℝ × (Fin n → ℝ) → ℝ} {w : S → (Fin n → ℝ) → ℝ}
    (hu : ∀ i, MemLp (u i) 2 (cylMeasure U T)) (hw : ∀ i, MemLp (w i) 2 (domainMeasure U))
    (A : ℝ) (bv : ∀ j l, ∀ᵐ x ∂domainMeasure U, ∀ i,
      |gridNode (h j) (m j) A (w i) (u i) l x| ≤ K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ GridValues U T (h ∘ σ)
      (fun j l x i => gridNode (h (σ j)) (m (σ j)) A (w i) (u i) l x)
      (fun z i => A+u i z) := by
  obtain ⟨σ,inc,lim⟩ := nodeSample_joint hp ht mt hu hw A
  refine ⟨σ,inc,fun l hl => node_limit (K := K) ?_ ?_ ?_ ?_⟩
  · intro j i
    exact (nodeSample_strong hp ht mt (hu i) (hw i) l A).mem (σ j)
  · exact fun i => (nodeSample_strong hp ht mt (hu i) (hw i) l A).target
  · intro j i
    exact euler_grid_ae_bound h T (b := fun r => gridNode (h r) (m r) A (w i) (u i))
      (fun r k => (bv r k).mono fun _ hx => hx i) l (σ j)
  exact lim.mono fun _ hz => hz ⟨l,by omega⟩

theorem euler_grid_directions (hp : ∀ j, 0 < h j)
    (ht : Tendsto h atTop (𝓝 0)) (mt : ∀ j, (m j:ℝ)*h j=T)
    {g : S → Fin n → ℝ × (Fin n → ℝ) → ℝ} {w : S → (Fin n → ℝ) → Fin n → ℝ}
    (hg : ∀ i k, MemLp (g i k) 2 (cylMeasure U T))
    (hw : ∀ i k, MemLp (fun x => w i x k) 2 (domainMeasure U)) :
    GridDirections U T h
      (fun j l x k i => gridNode (h j) (m j) 0 (fun y => w i y k) (g i k) l x)
      (fun z k i => g i k z) := by
  intro l _ k i
  have r := nodeSample_strong hp ht mt (hg i k) (hw i k) l 0
  simp only [zero_add] at r
  exact r

end SpatialRDAttractor.Entry
