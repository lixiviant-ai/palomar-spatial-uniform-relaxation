module

public import SpatialRelaxation.WindowEnable
public import SpatialRelaxation.WindowFinish
public import SpatialRelaxation.WindowSeed

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X]
    {N : Network S E} {hi lo B P : ℝ} {q : S → ℝ} {w : ∀ i, PresenceFamily N n hi i}

theorem common_window_floor {I : Type*} [Finite I] {d : I → ℝ} (pos : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ d i := by
  have e : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i, c ≤ d i := by
    rw [eventually_all]
    intro i
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pos i))] with c hc
    exact le_of_lt hc
  have a : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  exact (a.and e).exists
/-- One step makes a common choice over all possible input supports and
enabled edges, including the case where no new edge is needed. -/
theorem window_step (μ : Measure X) [IsProbabilityMeasure μ] (F T : ℝ)
    {b p : ℝ} (hq : ∀ i, 0 < q i) (hw : ∀ i, (w i).coversBoxes)
    (hB : 0 ≤ B) (hl : 0 < lo) (hP : 0 ≤ P) (hb : 0 < b) (hp : 0 < p) :
    ∃ d : ℝ, 0 < d ∧ d ≤ b ∧ ∀ {v R}, WindowTrack μ q w lo B F P T v R →
      ∀ t ∈ R, t ≤ T → ∀ a : ℝ, 0 ≤ a → a+1 ≤ t →
      ∀ e i, N.src e i = 0 → 0 < N.dst e i →
      (∀ k, 0 < N.src e k → ∃ r ∈ R, r ≤ a ∧ p ≤ μ.real {x | b < v r x k}) →
      ∃ r ∈ R, r ≤ a+1 ∧ 1/4 ≤ μ.real {x | d < v r x i} := by
  have he : 0 < 1 / (4 * ((Fintype.card S : ℝ) + 1)) := by positivity
  choose c hc spread using fun k => windowSpread μ F T k hq (hw k) hB hl hP hb hp he
  obtain ⟨u,hu,cu⟩ := common_window_floor hc
  let I := {z : E × S // N.src z.1 z.2 = 0 ∧ 0 < N.dst z.1 z.2}
  choose d hd enable using fun z : I => windowEnable μ q w lo B F P T z.val.2
    hq hB (hw _) hu z.val.1 z.property.1 z.property.2
  obtain ⟨D,hD,dD⟩ := common_window_floor hd
  refine ⟨min b D,lt_min hb hD,min_le_left _ _,?_⟩
  intro v R track t ht htT a ha hat e i src dst inp
  let z : I := ⟨(e,i),src,dst⟩
  have bad (k : S) (hk : 0 < N.src e k) :
      ((volume.restrict (Ioc a (a+1))).prod μ).real {y | v y.1 y.2 k ≤ u} ≤
        1 / (4 * ((Fintype.card S : ℝ) + 1)) := by
    obtain ⟨r,hr,hra,frac⟩ := inp k hk
    have high := spread k track r hr t ht (hra.trans ((le_add_of_nonneg_right zero_le_one).trans hat)) htT frac
    have sub : (volume.restrict (Ioc a (a+1))).prod μ ≤ (volume.restrict (Ioc r t)).prod μ :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc hra hat) le_rfl) le_rfl
    refine le_trans ?_ high
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact le_trans (sub _) (measure_mono fun y hy => (show v y.1 y.2 k ≤ u from hy).trans (cu k))
  obtain ⟨r,hr,m,frac⟩ := enable z track t ht htT a ha hat bad
  refine ⟨r,hr,m.2,frac.trans (measureReal_mono ?_)⟩
  exact fun x hx => lt_of_le_of_lt ((min_le_right b D).trans (dD z)) hx

end SpatialRDAttractor.Entry

