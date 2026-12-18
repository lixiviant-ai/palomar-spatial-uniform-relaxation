module

public import SpatialRelaxation.ReturnsRefine

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

/-- Compactness at regular times implies compactness on the entire moving
window. Shift past the first finitely many times, approximate each profile
from the left with a trajectory-dependent time step, and use convergence
of the distance along the regular subsequence. -/
theorem regularToAll {X : Type*} [PseudoMetricSpace X] {K : Set X}
    {u : ℕ → ℝ → X} {R : ℕ → Set ℝ} {L : ℕ → ℝ}
    (cu : ∀ i, Continuous (u i)) (dense : ∀ i, Dense (R i))
    (reg : ∀ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop →
      Tendsto t atTop atTop → (∀ n, t n ∈ R (i n) ∩ Icc 0 (L (i n))) →
      ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n => u (i (σ n)) (t (σ n))) atTop (𝓝 y))
    (i : ℕ → ℕ) (t : ℕ → ℝ) (hi : Tendsto i atTop atTop)
    (ht : Tendsto t atTop atTop) (htL : ∀ n, t n ∈ Icc 0 (L (i n))) :
    ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => u (i (σ n)) (t (σ n))) atTop (𝓝 y) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pick (n : ℕ) : ∃ c ∈ R (i n), t n - 1 < c ∧ c < t n ∧
      dist (u (i n) c) (u (i n) (t n)) < ε n := by
    obtain ⟨δ, hd, hδ⟩ := Metric.continuous_iff.mp (cu (i n)) (t n) (ε n)
      (by unfold ε; positivity)
    obtain ⟨c, hc, h1, h2⟩ := (dense (i n)).exists_between
      (show max (t n - 1) (t n - δ) < t n from
        max_lt (sub_lt_self _ zero_lt_one) (sub_lt_self _ hd))
    obtain ⟨hl, hr⟩ := max_lt_iff.mp h1
    refine ⟨c, hc, hl, h2, hδ c ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h2)]
    linarith
  choose c hc h1 h2 h3 using pick
  have tc : Tendsto c atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (a + 1))] with n hn
    have := h1 n
    change a + 1 ≤ t n at hn
    linarith
  have td : Tendsto (fun n => dist (u (i n) (c n)) (u (i n) (t n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (h3 n).le)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tc.eventually (eventually_ge_atTop 0))
  let k (n : ℕ) := N + n
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_left h N
  obtain ⟨y, hy, σ, hσ, lim⟩ := reg (i ∘ k) (c ∘ k) (hi.comp hk.tendsto_atTop)
    (tc.comp hk.tendsto_atTop) fun n => ⟨hc _, hN _ (Nat.le_add_right N n),
      (h2 (k n)).le.trans (htL _).2⟩
  exact ⟨y, hy, k ∘ σ, hk.comp hσ, lim.congr_dist (td.comp (hk.comp hσ).tendsto_atTop)⟩

end SpatialRDAttractor
