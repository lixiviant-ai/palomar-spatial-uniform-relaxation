module

public import SpatialRelaxation.EulerGridPair
public import SpatialRelaxation.EulerTimeLimit

@[expose] public section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- Compose the nodal values with an outer test. A common compact ball
controls the test on every node, including the initial one. -/
theorem euler_outer_time {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {T K M L : ℝ}
    {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}
    {h : ℕ → ℝ} {m : ℕ → ℕ} (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, (m j:ℝ)*h j = T) (sm : ContDiff ℝ ∞ φ)
    {v : ℕ → ℕ → (Fin n → ℝ) → S → ℝ} {w : (Fin n → ℝ) → S → ℝ}
    {u : ℝ × (Fin n → ℝ) → S → ℝ} {η : ℝ → (Fin n → ℝ) → ℝ}
    (hv : GridValues U T h v u)
    (mv : ∀ j l i, MemLp (fun x => v j l x i) 2 (domainMeasure U))
    (bv : ∀ j l, ∀ᵐ x ∂domainMeasure U, ∀ i, |v j l x i| ≤ K)
    (init : ∀ j, v j 0 = w)
    (ce : Continuous (Function.uncurry η)) (se : ∀ x, ContDiff ℝ 1 (fun t => η t x))
    (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (de : ∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η r x) t| ≤ L) :
    Tendsto (fun j => ∫ x, φ (v j 0 x) * η (((0:ℕ):ℝ)*h j) x +
      ∑ k ∈ Finset.range (m j), φ (v j (k+1) x) *
        (η (((k+1:ℕ):ℝ)*h j) x - η ((k:ℝ)*h j) x) ∂domainMeasure U)
      atTop (𝓝 ((∫ x, φ (w x) * η 0 x ∂domainMeasure U) +
        ∫ z, deriv (fun t => η t z.2) z.1 * φ (u z) ∂cylMeasure U T)) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : S → ℝ) |K|).exists_bound_of_continuousOn
    sm.continuous.continuousOn
  have b (j l) : ∀ᵐ x ∂domainMeasure U, |φ (v j l x)| ≤ B := by
    filter_upwards [bv j l] with x hx
    apply hB
    exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (abs_nonneg K)).mpr
      fun i => (hx i).trans (le_abs_self K))
  have mφ (j l) : MemLp (fun x => φ (v j l x)) 2 (domainMeasure U) := by
    have a : AEMeasurable (v j l) (domainMeasure U) :=
      aemeasurable_pi_iff.mpr fun i => (mv j l i).aemeasurable
    exact MemLp.of_bound (sm.continuous.comp_aestronglyMeasurable a.aestronglyMeasurable)
      B (b j l)
  refine euler_time_limit (w := fun x => φ (w x)) (u := fun z => φ (u z))
    hp ht mt mφ b ?_ ?_ ce se be de
  · intro j
    rw [init j]
  filter_upwards [(hv 1 (by decide)).limit] with z hz
  exact (sm.continuous.tendsto _).comp hz

end SpatialRDAttractor.Entry
