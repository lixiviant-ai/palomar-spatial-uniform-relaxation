module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

/-- Uniform positivity on late visits. Each sequence of admissible profiles
at diverging times has a subsequence converging to a member of K. The
missing mean is continuous, and G is continuous and positive on the part
of K in the closed strip. Then one positive floor works for all sufficiently
late admissible visits, even in a slightly wider strip. Taking l = h = 0
gives the resident-floor argument with G a resident coordinate. -/
theorem lateStripFloor {X : Type*} [TopologicalSpace X] {l h : ℝ}
    {u : ℕ → ℝ → X} {ok : ℕ → Set ℝ} {K : Set X} {x G : X → ℝ}
    (extract : ∀ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop →
      Tendsto t atTop atTop → (∀ n, t n ∈ ok (i n)) →
      ∃ z ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n => u (i (σ n)) (t (σ n))) atTop (𝓝 z))
    (hx : Continuous x)
    (pos : ∀ z ∈ K, x z ∈ Icc l h → ContinuousAt G z ∧ 0 < G z) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : ℕ, ∀ i ≥ A, ∀ t ∈ ok i, (A : ℝ) ≤ t →
      x (u i t) ∈ Icc (l - δ) (h + δ) → δ ≤ G (u i t) := by
  by_contra! bad
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have dpos (n : ℕ) : 0 < δ n := by unfold δ; positivity
  choose i hi t ht ht' strip tiny using fun n => bad (δ n) (dpos n) n
  have ti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have tt : Tendsto t atTop atTop := tendsto_atTop_mono ht' tendsto_natCast_atTop_atTop
  obtain ⟨z, hz, σ, hσ, hlim⟩ := extract i t ti tt ht
  have zero : Tendsto (fun n => δ (σ n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have xlim := (hx.tendsto z).comp hlim
  have lo : l - 0 ≤ x z :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub zero) xlim fun n => (strip (σ n)).1
  have hi' : x z ≤ h + 0 :=
    le_of_tendsto_of_tendsto' xlim (tendsto_const_nhds.add zero) fun n => (strip (σ n)).2
  rw [sub_zero] at lo
  rw [add_zero] at hi'
  obtain ⟨hG, gp⟩ := pos z hz ⟨lo, hi'⟩
  exact gp.not_ge (le_of_tendsto_of_tendsto' (hG.tendsto.comp hlim) zero fun n =>
    (tiny (σ n)).le)

end SpatialRDAttractor
