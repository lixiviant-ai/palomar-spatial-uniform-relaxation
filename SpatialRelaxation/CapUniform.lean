module

public import SpatialRelaxation.CapValue
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Filter Topology Set

namespace SpatialRDAttractor.Entry

variable {X : Type*} [TopologicalSpace X] {K : Set X} {H : X → ℝ}

/-- On a compact region where the barrier is positive, its two extreme
values suffice to choose a single cap scale for the entire region. -/
theorem cap_uniform (hk : IsCompact K) (hc : ContinuousOn H K) (hp : ∀ x ∈ K, 0 < H x) :
    TendstoUniformlyOn (fun δ x => capValue δ (H x)) (fun _ => 1) (𝓝[>] 0) K := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε he
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨a,ha,small⟩ := hk.exists_isMinOn ne hc
  obtain ⟨b,hb,large⟩ := hk.exists_isMaxOn ne hc
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (capValue_limit (hp a ha)) ε he,
    Metric.tendsto_nhds.mp (capValue_limit (hp b hb)) ε he]
    with δ hd low high x hx
  have lo := capValue_mono (show 0 < δ from hd) (hp a ha).le (small hx)
  have hi := capValue_mono (show 0 < δ from hd) (hp x hx).le (large hx)
  rw [Real.dist_eq, abs_lt] at low high ⊢
  constructor <;> linarith only [lo,hi,low.1,high.2]

theorem cap_three_quarters (hk : IsCompact K) (hc : ContinuousOn H K)
    (hp : ∀ x ∈ K, 0 < H x) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x ∈ K, 3/4 ≤ capValue δ (H x) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (cap_uniform hk hc hp)
    (1/4) (by norm_num)] with δ h x hx
  have e := h x hx
  rw [Real.dist_eq, abs_lt] at e
  linarith [e.2]

end SpatialRDAttractor.Entry
