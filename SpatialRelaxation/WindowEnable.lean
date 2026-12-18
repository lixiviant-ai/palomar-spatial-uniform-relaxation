module

public import SpatialRelaxation.WindowEnableCore
public import SpatialRelaxation.WindowTrack

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {X S E : Type*} [MeasurableSpace X] [Fintype S] [Fintype E]
    {n : ℕ} {hi : ℝ} {N : Network S E}

set_option maxHeartbeats 800000 in
/-- A single enabled arrow seeds its new target on a regular slice of a
unit interval. The threshold is chosen uniformly before the trajectory,
the regular terminal time and the starting time of the interval. -/
theorem windowEnable (μ : Measure X) [IsProbabilityMeasure μ] (q : S → ℝ)
    (w : ∀ i, PresenceFamily N n hi i) (lo B F P T : ℝ) (i : S)
    (hq : ∀ k, 0 < q k) (hB : 0 ≤ B) (hw : (w i).coversBoxes)
    {b : ℝ} (hb : 0 < b) (e : E) (src : N.src e i = 0) (dst : 0 < N.dst e i) :
    ∃ d : ℝ, 0 < d ∧ ∀ {v : ℝ → X → S → ℝ} {R : Set ℝ},
      WindowTrack μ q w lo B F P T v R → ∀ t ∈ R, t ≤ T → ∀ a : ℝ, 0 ≤ a → a + 1 ≤ t →
      (∀ k, 0 < N.src e k →
        ((volume.restrict (Ioc a (a+1))).prod μ).real {y | v y.1 y.2 k ≤ b} ≤
          1 / (4 * ((Fintype.card S : ℝ) + 1))) →
      ∃ r ∈ R, r ∈ Ioc a (a+1) ∧ 1 / 4 ≤ μ.real {x | d < v r x i} := by
  have inc : N.src e i < N.dst e i := src.symm ▸ dst
  have flux : 0 < N.flux (fun _ => b) e :=
    mul_pos (N.positive e) (Finset.prod_pos fun _ _ => pow_pos hb _)
  have pos : (0 : ℝ) < 1/8 := by norm_num
  obtain ⟨K, _, box⟩ := windowBox μ hq hB pos
  obtain ⟨j, small, cost⟩ := (((w i).production_small_set (Y := ℝ × X) hw K flux pos).and
    (((w i).driftCost_limit lo T F).eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨(w i).δ j, (w i).d j, ?_⟩
  intro v R h t ht htT a ha atime inputs
  let τ := (volume : Measure ℝ).restrict (Ioc a (a+1))
  let _ : IsProbabilityMeasure τ := unit_probability a
  let ν := τ.prod μ
  let z := Function.uncurry v
  let U := {y : ℝ × X | ∀ k, z y k ≤ K}
  let V := ⋃ k, {y : ℝ × X | 0 < N.src e k ∧ z y k ≤ b}
  let D := U ∩ Vᶜ
  have mu : MeasurableSet U := windowBox_measurable h.meas K
  have mv : MeasurableSet V := by
    refine MeasurableSet.iUnion fun k => ?_
    exact (MeasurableSet.const _).inter
      (measurableSet_le ((measurable_pi_apply k).comp h.meas) measurable_const)
  have md : MeasurableSet D := mu.inter mv.compl
  have ub : ν.real Uᶜ ≤ 1/8 := by
    apply unit_volume_upper mu.compl
    filter_upwards [ae_restrict_of_ae h.full, ae_restrict_mem measurableSet_Ioc] with r hr m
    have reg := hr (ha.trans m.1.le)
    exact box (v r) (h.slice r) (h.nn r reg) (h.entropy_bound r reg).1
      (h.entropy_bound r reg).2
  have vb : ν.real V ≤ 1/4 := input_union (z := z) (m := N.src e) inputs
  have sub : ν ≤ (volume.restrict (Ioc 0 t)).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha atime) le_rfl) le_rfl
  obtain ⟨p, A, ell, int, nn, budget⟩ := h.production 0 h.zero t ht (h.nonneg t ht) htT i j
  have db : ν.real {y | y ∈ D ∧ z y i ≤ (w i).δ j} ≤ 1/8 := by
    apply small (lo := lo) (p := p) (A := A) h.meas md _
      (int.mono_measure sub) (ae_mono sub nn)
    · exact (integral_mono_measure sub nn int).trans (budget.trans
        (by change (w i).driftCost lo T F j < 1 at cost; linarith))
    · filter_upwards [ae_restrict_mem md, ae_restrict_of_ae (ae_mono sub ell),
        ae_restrict_of_ae (h.cylinder ha)] with y hy hA hn
      refine ⟨hn, hy.1, hA, (N.production_floor hn hb ?_ inc).2⟩
      intro k hk
      exact le_of_not_gt fun bad => hy.2 (mem_iUnion.mpr ⟨k, hk, bad.le⟩)
  let G := {y : ℝ × X | (w i).δ j < z y i}
  have mg : MeasurableSet G := measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp h.meas)
  by_contra! absent
  have gb : ν.real G ≤ 1/4 := by
    apply unit_volume_upper mg
    filter_upwards [ae_restrict_of_ae h.full, ae_restrict_mem measurableSet_Ioc] with r hr m
    exact (absent r (hr (ha.trans m.1.le)) m).le
  have cover : (univ : Set (ℝ × X)) ⊆ (Uᶜ ∪ V) ∪ ({y | y ∈ D ∧ z y i ≤ (w i).δ j} ∪ G) := by
    intro y _
    by_cases hu : y ∈ U
    · by_cases hv : y ∈ V
      · exact .inl (.inr hv)
      · rcases le_or_gt (z y i) ((w i).δ j) with e | e
        · exact .inr (.inl ⟨⟨hu, hv⟩, e⟩)
        · exact .inr (.inr e)
    · exact .inl (.inl hu)
  have all := (measureReal_mono (μ := ν) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add ub vb))
      ((measureReal_union_le _ _).trans (add_le_add db gb))))
  rw [probReal_univ] at all
  norm_num at all

end SpatialRDAttractor.Entry
