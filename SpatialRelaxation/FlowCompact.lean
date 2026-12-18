module

public import SpatialRelaxation.FlowMoment
public import SpatialRelaxation.MomentBack

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

/-- Compactness at arbitrary regular starting slices, rather than just
at the selected low-dissipation slices. A positive entropy floor is only
required at the later regular endpoint. -/
theorem compact_unit (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) {e : ℝ} (he : 0 < e)
    (sm : ContDiff ℝ ∞ ζ) (kg : HasCompactSupport ζ)
    (rng : ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → ζ x ∈ Icc (0:ℝ) 1)
    (one : ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ meanCeiling q B) → ζ x = 1)
    {g : ℕ → SpatialFlow S n} {D : ℕ → Set ℝ} {a T δ : ℕ → ℝ}
    (ad : ∀ j, (g j).Admitted U N q lo hi B)
    (reg : ∀ j, (g j).Regular U N q B ζ (D j))
    (ha : ∀ j, a j ∈ D j) (ht : ∀ j, T j ∈ D j)
    (before : ∀ j, a j + 1 ≤ T j) (floorE : ∀ j, e ≤ (g j).energy U q (T j))
    (hd : ∀ j, 0 < δ j) (tiny : Tendsto δ atTop (𝓝 0))
    (loss : ∀ j, (g j).loss U N q (a j) (a j + 1) ≤ ENNReal.ofReal (δ j)) :
    ∃ (s : ℕ → ℕ) (z : S → ℝ), StrictMono s ∧ BoundaryState N q B e z ∧
      ∀ i, Tendsto (fun j => ∫ x, |(g (s j)).u (a (s j)) x i - z i| ∂domainMeasure U)
        atTop (𝓝 0) := by
  let _ := domainProbability op bd conn.nonempty
  choose t tm tr hg ip ell low using fun j =>
    (ad j).pick hq (reg j) (ha j) (hd j) (loss j)
  have mv (j : ℕ) (r : ℝ) : Measurable ((g j).u r) :=
    (ad j).data.mu.comp (measurable_const.prodMk measurable_id)
  have atT (j) : e ≤ (g j).energy U q (t j) :=
    (floorE j).trans ((reg j).anti (tr j) (ht j) ((tm j).2.trans (before j)))
  have lim : Tendsto (fun j => 2 * δ j) atTop (𝓝 0) := by simpa using tiny.const_mul 2
  obtain ⟨s,z,mono,hz,l,_⟩ := boundary_slice
    (u := fun j => (g j).u (t j)) (p := fun j => (g j).p (t j)) (A := fun j => (g j).A (t j))
    (δ := fun j => 2 * δ j) op bd conn lip hq.1 hl he
    (fun j => mv j _) (fun j => (reg j).nn _ (tr j)) (fun j => (reg j).fin _ (tr j))
    (fun j => (reg j).bound _ (tr j)) atT (fun j => (reg j).cls _ (tr j))
    hg ip ell (fun j => mul_nonneg (by norm_num) (hd j).le) lim low
  refine ⟨s,z,mono,hz,?_⟩
  refine moment_back (u := fun j => (g (s j)).u (t (s j)))
    (v := fun j => (g (s j)).u (a (s j))) sm kg rng one hq.1 hz (fun j => mv _ _)
    (fun j => entropy_integrable_coord hq.1 (mv (s j) _).aemeasurable
      ((reg (s j)).nn _ (tr (s j))) ((reg (s j)).fin _ (tr (s j)))) l
    (fun j => mv _ _) (fun j => (reg (s j)).nn _ (ha (s j)))
    (fun j => (reg (s j)).fin _ (ha (s j))) (fun j => (reg (s j)).bound _ (ha (s j))) ?_
  intro k
  obtain ⟨C,_,b⟩ := moment_variation (U := U) hq hl hi B sm kg k
  have van : Tendsto (fun j => C * (δ j + √(δ j))) atTop (𝓝 0) := by
    simpa using (tiny.add tiny.sqrt).const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j =>
    b (ad (s j)) (reg (s j)) (ha (s j)) (tr (s j)) (tm (s j)) (hd (s j)) (loss (s j)))
    (van.comp mono.tendsto_atTop)

end SpatialFlow
end SpatialRDAttractor.Entry
