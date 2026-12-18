module

public import SpatialRelaxation.SpatialFlow
public import SpatialRelaxation.MomentTests
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Mean trajectories from smooth compact tests, without a trace assumption on the means. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S E X : Type*} [Fintype S] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q : S → ℝ} {B : ℝ}

/-- A compact concentration test recovers one coordinate average up to a uniform
entropy tail. The multiplier is fixed before the profile is chosen. -/
theorem mean_test (hq : ∀ i, 0 < q i) (i : S) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ v : X → S → ℝ, Measurable v → (∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) →
        Integrable (fun x => entropy q (v x)) μ →
        (∫ x, entropy q (v x) ∂μ) ≤ B →
        dist (∫ x, φ (v x) ∂μ) (∫ x, v x i ∂μ) ≤ 2*B/a := by
  obtain ⟨K,hK,box⟩ := entropy_box hq (q i * (exp a - 1))
  obtain ⟨ζ,sm,kg,rng,one⟩ := moment_cutoff S (zero_le_one.trans hK)
  let φ := momentTest ζ (some (i,false))
  obtain ⟨cs,ck⟩ := moment_regular sm kg (some (i,false))
  refine ⟨φ,cs,ck,?_⟩
  intro v mv nn fin bound
  obtain ⟨C,hC⟩ := ck.exists_bound_of_continuous cs.continuous
  have vi := entropy_integrable_coord hq mv.aemeasurable nn fin i
  have fi : Integrable (fun x => φ (v x)) μ :=
    (integrable_const C).mono' (cs.continuous.measurable.comp mv).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  have cmp : ∀ᵐ x ∂μ, a * |φ (v x) - v x i| ≤ 2 * entropy q (v x) := by
    filter_upwards [nn] with x hx
    have rel_le : rel (q i) (v x i) ≤ entropy q (v x) :=
      Finset.single_le_sum (f := fun k => rel (q k) (v x k))
        (fun k _ => rel_nonneg (hx k) (hq k)) (Finset.mem_univ i)
    change a * |ζ (v x) * v x i - v x i| ≤ _
    by_cases small : entropy q (v x) ≤ q i * (exp a - 1)
    · rw [one _ hx (box _ hx small), one_mul, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (by norm_num) ((rel_nonneg (hx i) (hq i)).trans rel_le)
    have r := rng _ hx
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left (hx i) r.2))]
    linarith only [not_le.mp small,rel_le,rel_dual (hx i) (hq i) a,
      mul_nonneg ha.le (mul_nonneg r.1 (hx i))]
  have h := integral_mono_ae ((fi.sub vi).abs.const_mul a) (fin.const_mul 2) cmp
  change (∫ x, a * |φ (v x) - v x i| ∂μ) ≤ (∫ x, 2 * entropy q (v x) ∂μ) at h
  rw [integral_const_mul, integral_const_mul] at h
  rw [Real.dist_eq, ← integral_sub fi vi, le_div_iff₀ ha, mul_comm]
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ha.le).trans
    (h.trans (mul_le_mul_of_nonneg_left bound (by norm_num)))

private theorem continuous_of_ae_approx {g : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {e : ℕ → ℝ}
    (c : ∀ j, Continuous (F j)) (lim : Tendsto e atTop (𝓝 0))
    (zero : ∀ j, dist (F j 0) (g 0) ≤ e j)
    (bound : ∀ j, ∀ᵐ t : ℝ, dist (F j t) (g t) ≤ e j) :
    ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = g 0 ∧ ∀ᵐ t : ℝ, m t = g t := by
  have pair (j k : ℕ) (t : ℝ) : dist (F j t) (F k t) ≤ e j + e k := by
    have h : ∀ᵐ t : ℝ, dist (F j t) (F k t) ≤ e j + e k := by
      filter_upwards [bound j,bound k] with s hj hk
      exact (dist_triangle_right _ _ (g s)).trans (add_le_add hj hk)
    exact closure_minimal (Subset.rfl)
      (isClosed_le ((c j).dist (c k)) continuous_const) (Measure.dense_of_ae h t)
  have ex (t : ℝ) : ∃ b, Tendsto (fun j => F j t) atTop (𝓝 b) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N,fun m hm n hn => (pair m n t).trans_lt
      ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))⟩
  choose m hm using ex
  have uni : TendstoUniformly F m atTop := by
    refine Metric.tendstoUniformly_iff.mpr ?_
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with j hj t
    have h := le_of_tendsto_of_tendsto ((hm t).dist (tendsto_const_nhds (x := F j t)))
      (lim.add (tendsto_const_nhds (x := e j))) (Eventually.of_forall fun k => pair k j t)
    rw [zero_add] at h
    exact h.trans_lt hj
  have eq (t : ℝ) (b : ∀ j, dist (F j t) (g t) ≤ e j) : m t = g t :=
    dist_le_zero.mp (le_of_tendsto_of_tendsto ((hm t).dist tendsto_const_nhds) lim
      (Eventually.of_forall b))
  exact ⟨m,uni.continuous (Eventually.of_forall c).frequently,eq 0 zero,
    (ae_all_iff.mpr bound).mono eq⟩

namespace SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)} [Fintype E] {N : Network S E}
    {lo hi : ℝ} {f : SpatialFlow S n} [IsProbabilityMeasure (domainMeasure U)] {R : Set ℝ}

private theorem continuous_test (h : f.Admitted U N q lo hi B)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ t ≤ 0, F t = ∫ x, φ (f.initial x) ∂domainMeasure U) ∧
      ∀ᵐ t : ℝ, 0 < t → F t = ∫ x, φ (f.u t x) ∂domainMeasure U := by
  obtain ⟨D,bd,supp⟩ := h.data.bounded
  obtain ⟨ac,eq⟩ := h.data.weak.endpoints bd supp h.data.mu h.data.mp h.data.ma h.data.ell
    h.data.energy sm kg
  let P := primitive (∫ x, φ (f.initial x) ∂domainMeasure U)
    (fun t => ∫ x, rate N φ (f.u t x) (f.p t x) (f.A t x) ∂domainMeasure U)
  let d := fun t : ℝ => max t 0
  have cd : Continuous d := continuous_id.max continuous_const
  refine ⟨fun t => P (d t),continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro t
    have ht : 0 ≤ d t := le_max_right _ _
    have hp := ht.trans_lt (lt_add_one (d t))
    have cp : ContinuousOn P (Icc 0 (d t+1)) := by
      simpa only [uIcc_of_le hp.le] using (ac _ hp).continuousOn
    have td : Tendsto d (𝓝 t) (𝓝[Icc 0 (d t+1)] (d t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨cd.continuousAt,?_⟩
      filter_upwards [cd.continuousAt (gt_mem_nhds (lt_add_one (d t)))] with s hs
      exact ⟨le_max_right _ _,le_of_lt hs⟩
    exact (cp _ ⟨ht,(lt_add_one _).le⟩).tendsto.comp td
  · intro t ht
    simp [P,d,max_eq_right ht,primitive]
  · filter_upwards [eq] with t ht hp
    rw [show d t = t from max_eq_left hp.le]
    exact (ht hp.le).symm

/-- The mean has a continuous representative on the whole time axis, extended
by the prescribed initial value before zero. -/
theorem Admitted.continuous_mean (h : f.Admitted U N q lo hi B)
    (r : f.EnergyTimes U N q B R) (hq : ∀ i, 0 < q i) :
    ∃ m : ℝ → S → ℝ, Continuous m ∧ (∀ i, m 0 i = ∫ x, f.initial x i ∂domainMeasure U) ∧
      ∀ᵐ t : ℝ, 0 < t → ∀ i, m t i = ∫ x, f.u t x i ∂domainMeasure U := by
  let μ := domainMeasure U
  let g (i : S) (t : ℝ) := if t ≤ 0 then ∫ x, f.initial x i ∂μ else ∫ x, f.u t x i ∂μ
  let a (j : ℕ) := (j : ℝ)+1
  let e (j : ℕ) := 2*B/a j
  have ta : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have lim : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop ta
  have ex (i : S) : ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = g i 0 ∧ ∀ᵐ t : ℝ, m t = g i t := by
    have step (j : ℕ) : ∃ F : ℝ → ℝ, Continuous F ∧ dist (F 0) (g i 0) ≤ e j ∧
        ∀ᵐ t : ℝ, dist (F t) (g i t) ≤ e j := by
      obtain ⟨φ,sm,kg,b⟩ := mean_test (μ := μ) hq i (show 0 < a j by unfold a; positivity) B
      obtain ⟨F,c,z,eq⟩ := continuous_test h sm kg
      have start (t) (ht : t ≤ 0) : dist (F t) (g i t) ≤ e j := by
        rw [z _ ht,show g i t = ∫ x, f.initial x i ∂μ from ite_eq_left ht]
        exact b _ h.mi h.ini h.fin h.initial_bound
      refine ⟨F,c,start _ le_rfl,?_⟩
      filter_upwards [r.full,eq] with t rt et
      rcases le_or_gt t 0 with ht|ht
      · exact start _ ht
      rw [et ht,show g i t = ∫ x, f.u t x i ∂μ from ite_eq_right ht.not_ge]
      exact b _ (h.data.mu.comp (measurable_const.prodMk measurable_id))
        (r.nn _ (rt ht)) (r.fin _ (rt ht)) (r.bound _ (rt ht))
    choose F c z b using step
    exact continuous_of_ae_approx c lim z b
  choose m c z eq using ex
  refine ⟨fun t i => m i t,continuous_pi c,fun i => ?_,?_⟩
  · simpa [g,μ] using z i
  · filter_upwards [ae_all_iff.mpr eq] with t ht hp i
    exact (ht i).trans (ite_eq_right hp.not_ge)

end SpatialFlow

end SpatialRDAttractor.Entry
