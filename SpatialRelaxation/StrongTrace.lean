module

public import SpatialRelaxation.MeanContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! L¹ reconstruction of species trajectories from smooth compact concentration tests. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S E X : Type*} [Fintype S] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q : S → ℝ} {B : ℝ}

/-- A compact concentration test recovers one coordinate in L¹ up to a uniform
entropy tail. The multiplier is fixed before the profile is chosen. -/
theorem strong_test (hq : ∀ i, 0 < q i) (i : S) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ v : X → S → ℝ, Measurable v → (∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) →
        Integrable (fun x => entropy q (v x)) μ →
        (∫ x, entropy q (v x) ∂μ) ≤ B →
        (∫ x, |φ (v x) - v x i| ∂μ) ≤ 2*B/a := by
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
  rw [le_div_iff₀ ha, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left bound (by norm_num))

private theorem strong_of_ae_approx {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {g : ℝ → Y} {F : ℕ → ℝ → Y} {e : ℕ → ℝ}
    (c : ∀ j, Continuous (F j)) (lim : Tendsto e atTop (𝓝 0))
    (zero : ∀ j, dist (F j 0) (g 0) ≤ e j)
    (bound : ∀ j, ∀ᵐ t : ℝ, dist (F j t) (g t) ≤ e j) :
    ∃ m : ℝ → Y, Continuous m ∧ m 0 = g 0 ∧ ∀ᵐ t : ℝ, m t = g t := by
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
    {lo hi : ℝ} {f : SpatialFlow S n}

/-- Uniform L¹ tails upgrade strong continuity of all compact tests to
strong continuity of a species. The same approximation controls time zero. -/
theorem raw_continuous_species (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial)
    (ini : ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ f.initial x k)
    (fin : Integrable (fun x => entropy q (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ f.u t x k)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (initial_bound : (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (test : ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ v : ℝ → Lp ℝ 1 (domainMeasure U), Continuous v ∧
        (⇑(v 0) =ᵐ[domainMeasure U] fun x => φ (f.initial x)) ∧
        ∀ᵐ t : ℝ, 0 < t → ⇑(v t) =ᵐ[domainMeasure U] fun x => φ (f.u t x))
    (i : S) :
    ∃ v : ℝ → Lp ℝ 1 (domainMeasure U), Continuous v ∧
      (⇑(v 0) =ᵐ[domainMeasure U] fun x => f.initial x i) ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(v t) =ᵐ[domainMeasure U] fun x => f.u t x i := by
  classical
  let μ := domainMeasure U
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨R,base,full,integ,budget⟩ :=
    spatialEnergy op bd conn.nonempty data hq hh mi ini fin nn grad
  have slices : ∀ᵐ t : ℝ, 0 < t →
      (∀ᵐ x ∂μ, ∀ k, 0 ≤ f.u t x k) ∧
      Integrable (fun x => entropy q (f.u t x)) μ ∧ f.energy U q t ≤ B := by
    filter_upwards [full,nn] with t rt nt tp
    have nn' := nt tp.le
    have ft : Integrable (fun x => entropy q (f.u t x)) μ := by
      simpa only [traceAt,ite_eq_right tp.ne'] using (integ t (rt tp.le)).1
    have nnE : ∀ᵐ x ∂μ, 0 ≤ entropy q (f.u t x) :=
      nn'.mono fun _ hx => Finset.sum_nonneg fun k _ => rel_nonneg (hx k) (hq.1 k)
    refine ⟨nn',ft,(ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
    have b := budget 0 base t (rt tp.le) tp.le
    simp only [traceAt,ite_eq_right tp.ne',ite_true] at b
    unfold energy
    rw [ofReal_integral_eq_lintegral_ofReal ft nnE]
    exact (le_add_of_nonneg_right bot_le).trans (b.trans (ENNReal.ofReal_le_ofReal initial_bound))
  let val (v : (Fin n → ℝ) → S → ℝ) : Lp ℝ 1 μ :=
    if hv : Integrable (fun x => v x i) μ then hv.toL1 _ else 0
  have eval (v : (Fin n → ℝ) → S → ℝ) (mv : Measurable v) (nn : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k)
      (fin : Integrable (fun x => entropy q (v x)) μ) :
      ⇑(val v) =ᵐ[μ] fun x => v x i := by
    have vi := entropy_integrable_coord hq.1 mv.aemeasurable nn fin i
    unfold val
    rw [dite_eq_left vi]
    exact vi.coeFn_toL1
  let g (t : ℝ) := if t ≤ 0 then val f.initial else val (f.u t)
  have mt (t : ℝ) : Measurable (f.u t) := data.mu.comp (measurable_const.prodMk measurable_id)
  let a (j : ℕ) := (j : ℝ)+1
  let e (j : ℕ) := 2*B/a j
  have ta : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have lim : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop ta
  have step (j : ℕ) : ∃ F : ℝ → Lp ℝ 1 μ, Continuous F ∧ dist (F 0) (g 0) ≤ e j ∧
      ∀ᵐ t : ℝ, dist (F t) (g t) ≤ e j := by
    obtain ⟨φ,sm,kg,b⟩ := strong_test (μ := μ) hq.1 i (show 0 < a j by unfold a; positivity) B
    obtain ⟨F,cf,z,eq⟩ := test φ sm kg
    have est (w : Lp ℝ 1 μ) (v : (Fin n → ℝ) → S → ℝ)
        (hw : ⇑w =ᵐ[μ] fun x => φ (v x)) (mv : Measurable v)
        (nn : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) (fin : Integrable (fun x => entropy q (v x)) μ)
        (bound : (∫ x, entropy q (v x) ∂μ) ≤ B) : dist w (val v) ≤ e j := by
      rw [L1.dist_eq_integral_dist]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (b _ mv nn fin bound)
      filter_upwards [hw,eval v mv nn fin] with x hx hy
      rw [Real.dist_eq,hx,hy]
    have start (t) (ht : t ≤ 0) : dist (F (max t 0)) (g t) ≤ e j := by
      rw [max_eq_right ht,show g t = val f.initial from ite_eq_left ht]
      exact est _ _ z mi ini fin initial_bound
    refine ⟨fun t => F (max t 0),cf.comp (continuous_id.max continuous_const),start _ le_rfl,?_⟩
    filter_upwards [slices,eq] with t rt et
    rcases le_or_gt t 0 with ht|ht
    · exact start _ ht
    rw [max_eq_left ht.le,show g t = val (f.u t) from ite_eq_right ht.not_ge]
    exact est _ _ (et ht) (mt t) (rt ht).1 (rt ht).2.1 (rt ht).2.2
  choose F cf z b using step
  obtain ⟨v,cv,vz,agree⟩ := strong_of_ae_approx cf lim z b
  refine ⟨v,cv,?_,?_⟩
  · rw [vz,show g 0 = val f.initial from ite_eq_left le_rfl]
    exact eval _ mi ini fin
  · filter_upwards [agree,slices] with t ht rt tp
    rw [ht,show g t = val (f.u t) from ite_eq_right tp.not_ge]
    exact eval _ (mt t) (rt tp).1 (rt tp).2.1

theorem Admitted.continuous_species (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (test : ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ v : ℝ → Lp ℝ 1 (domainMeasure U), Continuous v ∧
        (⇑(v 0) =ᵐ[domainMeasure U] fun x => φ (f.initial x)) ∧
        ∀ᵐ t : ℝ, 0 < t → ⇑(v t) =ᵐ[domainMeasure U] fun x => φ (f.u t x))
    (i : S) :
    ∃ v : ℝ → Lp ℝ 1 (domainMeasure U), Continuous v ∧
      (⇑(v 0) =ᵐ[domainMeasure U] fun x => f.initial x i) ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(v t) =ᵐ[domainMeasure U] fun x => f.u t x i :=
  raw_continuous_species (f := f) h.data h.mi h.ini h.fin h.nn h.grad h.initial_bound
    op bd conn hq hh hb test i

end SpatialFlow
end SpatialRDAttractor.Entry
