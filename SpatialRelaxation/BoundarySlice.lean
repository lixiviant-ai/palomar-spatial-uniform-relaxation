module

public import SpatialRelaxation.LowSlice

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q z : S → ℝ} {lo hi B e : ℝ}
    {u : ℕ → (Fin n → ℝ) → S → ℝ}
    {p : ℕ → (Fin n → ℝ) → Fin n → S → ℝ}
    {A : ℕ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {δ : ℕ → ℝ}

noncomputable def meanCeiling (q : S → ℝ) (B : ℝ) :=
  ∑ i, |B + q i * (exp 1 - 1)|

theorem meanCeiling_nonneg (q : S → ℝ) (B : ℝ) : 0 ≤ meanCeiling q B :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The compact limit set used to exclude persistence near a boundary
equilibrium. The entropy floor rules out the positive class equilibrium. -/
def BoundaryState (N : Network S E) (q : S → ℝ) (B e : ℝ) (z : S → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ meanCeiling q B) ∧ N.SameClass z q ∧
    N.EdgeEqual z q ∧ e ≤ entropy q z ∧ ∃ i, z i = 0

/-- Low-dissipation slices with positive remaining entropy have a subsequence
converging to a constant boundary state in the correct compatibility class. -/
theorem boundary_slice (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : ∀ i, 0 < q i) (hl : 0 < lo) (he : 0 < e)
    (mu : ∀ j, Measurable (u j)) (nn : ∀ j, ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u j x i)
    (fin : ∀ j, Integrable (fun x => entropy q (u j x)) (domainMeasure U))
    (bound : ∀ j, (∫ x, entropy q (u j x) ∂domainMeasure U) ≤ B)
    (floorE : ∀ j, e ≤ ∫ x, entropy q (u j x) ∂domainMeasure U)
    (cls : ∀ j, N.SameClass (fun i => ∫ x, u j x i ∂domainMeasure U) q)
    (hg : ∀ j i, SobolevGradient (domainMeasure U) (fun x => √(u j x i))
      (fun x k => p j x k i))
    (ip : ∀ j, Integrable (fun x => ‖p j x‖^2) (domainMeasure U))
    (ell : ∀ j, ∀ᵐ x ∂domainMeasure U, Elliptic lo hi (A j x))
    (hd : ∀ j, 0 ≤ δ j) (tiny : Tendsto δ atTop (𝓝 0))
    (loss : ∀ j, (∫⁻ x, totalLoss N q (u j x) (p j x) (A j x) ∂domainMeasure U)
      ≤ ENNReal.ofReal (δ j)) :
    ∃ (s : ℕ → ℕ) (z : S → ℝ), StrictMono s ∧ BoundaryState N q B e z ∧
      (∀ i, Tendsto (fun j => ∫ x, |u (s j) x i - z i| ∂domainMeasure U) atTop (𝓝 0)) ∧
      Tendsto (fun j => ∫ x, entropy q (u (s j) x) ∂domainMeasure U) atTop (𝓝 (entropy q z)) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨s,zz,mono,nz,cz,means⟩ := mean_compact hq mu nn fin bound cls
  obtain ⟨l,el,edges⟩ := low_slice_limit (u := u ∘ s) (p := p ∘ s) (A := A ∘ s)
    (δ := δ ∘ s) op bd conn lip hq hl nz
    (fun j => mu (s j)) (fun j => nn (s j)) (fun j => fin (s j))
    (fun j => hg (s j)) (fun j => ip (s j)) (fun j => ell (s j))
    (fun j => hd (s j)) (tiny.comp mono.tendsto_atTop) (fun j => loss (s j)) means
  have low := ge_of_tendsto el (Eventually.of_forall fun j => floorE (s j))
  refine ⟨s,zz,mono,⟨nz,?_,cz,edges,low,?_⟩,l,el⟩
  · intro i
    apply le_of_tendsto (means i)
    filter_upwards with j
    exact (mean_bound hq (mu (s j)) (nn (s j)) (fin (s j)) (bound (s j)) i).trans
      ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |B + q k * (exp 1 - 1)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  by_contra! pos
  have eq := N.positiveUnique (fun i => lt_of_le_of_ne (nz i) (pos i).symm) hq edges cz
  have self : entropy q q = 0 := by
    unfold entropy
    exact Finset.sum_eq_zero fun i _ => by simp [rel,(hq i).ne']
  exact he.not_ge (by simpa only [eq,self] using low)

end SpatialRDAttractor.Entry
