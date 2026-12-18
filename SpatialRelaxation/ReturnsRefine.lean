module

public import SpatialRelaxation.ReturnsAssembly
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

/-- One may refine the regular times after choosing the face and its countably
many caps. The new endpoint lies strictly before the old one, so any upper
window constraint is preserved. -/
theorem refineEndpoint {X : Type*} [PseudoMetricSpace X] {u : ℕ → ℝ → X}
    {b : ℕ → ℝ} {z : X} {R : ℕ → Set ℝ}
    (hu : ∀ n, Continuous (u n)) (dense : ∀ n, Dense (R n))
    (time : Tendsto b atTop atTop)
    (conv : Tendsto (fun n => u n (b n)) atTop (𝓝 z)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧ (∀ n, c n ∈ R n) ∧
      (∀ n, c n < b n) ∧ Tendsto (fun n => u n (c n)) atTop (𝓝 z) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pick (n : ℕ) : ∃ t ∈ R n, b n - 1 < t ∧ t < b n ∧ dist (u n (b n)) (u n t) < ε n := by
    obtain ⟨δ, hd, hδ⟩ := Metric.continuous_iff.mp (hu n) (b n) (ε n)
      (by unfold ε; positivity)
    obtain ⟨t, ht, h1, h2⟩ := (dense n).exists_between
      (show max (b n - 1) (b n - δ) < b n from
        max_lt (sub_lt_self _ zero_lt_one) (sub_lt_self _ hd))
    obtain ⟨hl, hr⟩ := max_lt_iff.mp h1
    refine ⟨t, ht, hl, h2, ?_⟩
    rw [dist_comm]
    apply hδ
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h2)]
    linarith
  choose c hc h1 h2 h3 using pick
  refine ⟨c, ?_, hc, h2, conv.congr_dist ?_⟩
  · refine tendsto_atTop.2 fun a => ?_
    filter_upwards [time.eventually (eventually_ge_atTop (a + 1))] with n hn
    have := h1 n
    change a + 1 ≤ b n at hn
    linarith
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (h3 n).le)

end SpatialRDAttractor
