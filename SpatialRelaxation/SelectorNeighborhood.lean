module

public import SpatialRelaxation.SelectorScreen
public import SpatialRelaxation.MeanTube

/-! The plateau of the physical cutoff contains a relative neighborhood
of every nonnegative mean in the smaller tube. -/

@[expose] public section

open Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] [DecidableEq S] {A : Finset S}
    {M q : S → ℝ} {κ s t B : ℝ} {χ : (S → ℝ) → ℝ}

theorem cut_neighborhood_tube (cut : SpatialBarrier.Network.PhysicalCut A M κ s χ)
    (kp : 0 < κ) (high : ∀ i, B < M i) (ht : t ≤ s/2) :
    MeasurableSet {x | χ x = 1} ∧
    ∀ z, SpatialFlow.MeanTube B A (2*κ) t z → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∑ i, |v i - z i|) < ρ → χ v = 1 := by
  have c : Continuous χ := continuous_iff_continuousAt.mpr fun x =>
    (cut.smooth x).self_of_nhds.continuousAt
  refine ⟨(isClosed_eq c continuous_const).measurableSet,?_⟩
  intro z hz
  have upper : ∀ᶠ v in 𝓝 z, ∀ i, v i < M i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (gt_mem_nhds ((hz.1 i).2.trans_lt (high i)))
  have lower : ∀ᶠ v in 𝓝 z, ∀ i ∉ A, κ ≤ v i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ A
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have strict : κ < z i := by linarith only [kp,hz.2.1 i hi]
    filter_upwards [(continuous_apply i).continuousAt.eventually (lt_mem_nhds strict)] with v hv
    exact fun _ => le_of_lt hv
  have cm : Continuous (fun v : S → ℝ => ∑ i ∈ A, v i) := by fun_prop
  have small : ∀ᶠ v in 𝓝 z, (∑ i ∈ A, v i) < s/2 :=
    cm.continuousAt.eventually (gt_mem_nhds (hz.2.2.trans_le ht))
  obtain ⟨ρ,rp,near⟩ := Metric.eventually_nhds_iff.mp (small.and (lower.and upper))
  refine ⟨ρ,rp,?_⟩
  intro v hv close
  have norm : ‖v-z‖ ≤ ∑ i, |v i - z i| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |v j - z j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  obtain ⟨b,l,u⟩ := near (show dist v z < ρ by rw [dist_eq_norm]; exact norm.trans_lt close)
  exact cut.one v hv b.le l (fun i => (u i).le)

theorem cut_neighborhood (cut : SpatialBarrier.Network.PhysicalCut A M κ s χ)
    (kp : 0 < κ) (high : ∀ i, meanCeiling q B < M i) (ht : t ≤ s/2) :
    MeasurableSet {x | χ x = 1} ∧
    ∀ z, SpatialFlow.Box q B A (2*κ) t z → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∑ i, |v i - z i|) < ρ → χ v = 1 :=
  cut_neighborhood_tube cut kp high ht

end SpatialRDAttractor.Entry
