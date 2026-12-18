module

public import SpatialRelaxation.StrongDistance

@[expose] public section

open MeasureTheory Real Set Filter Topology
namespace SpatialRDAttractor.Entry

def LocalTimeIntegral (F : ℝ → ℝ) : Prop :=
  ∀ T > (0:ℝ), IntegrableOn F (Ioc 0 T)

namespace LocalTimeIntegral
variable {G V : ℝ → ℝ} {a b : ℝ}

theorem inside (h : LocalTimeIntegral G) (pa : 0 ≤ a) (ab : a ≤ b) :
    IntegrableOn G (Ioc a b) :=
  (h (b+1) ((pa.trans ab).trans_lt (lt_add_one b))).mono_set
    (Ioc_subset_Ioc pa (lt_add_one b).le)

theorem interval (h : LocalTimeIntegral G) (pa : 0 ≤ a) (ab : a ≤ b) :
    IntervalIntegrable G volume a b := by
  rw [intervalIntegrable_iff,uIoc_of_le ab]
  exact h.inside pa ab

theorem diff (h : LocalTimeIntegral G) (pa : 0 ≤ a) (ab : a ≤ b) :
    primitive 0 G b - primitive 0 G a = ∫ t in Ioc a b, G t := by
  unfold primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.interval le_rfl pa) (h.interval pa ab),intervalIntegral.integral_of_le ab]
  ring

theorem continuous (h : LocalTimeIntegral G) : ContinuousOn (primitive 0 G) (Ici 0) := by
  intro x hx
  have p : 0 ≤ x+1 := (show 0 ≤ x from hx).trans (lt_add_one x).le
  have c : ContinuousOn (primitive 0 G) (Icc 0 (x+1)) := by
    simpa only [uIcc_of_le p] using (primitiveAC 0 (h.interval le_rfl p)).continuousOn
  exact (c x ⟨hx,(lt_add_one _).le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (ge_mem_nhds (lt_add_one x)))

theorem mono (h : LocalTimeIntegral G) (p : ∀ t, 0 ≤ G t) :
    MonotoneOn (primitive 0 G) (Ici 0) := by
  intro a ha b _ ab
  exact sub_nonneg.mp ((h.diff ha ab).symm ▸
    (integral_nonneg (μ := volume.restrict (Ioc a b)) p))

private theorem osc_le (h : LocalTimeIntegral G) (i : LocalTimeIntegral V)
    {K : ℝ} (dom : ∀ T > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T), |V t| ≤ G t+K)
    (pa : 0 ≤ a) (ab : a ≤ b) :
    |primitive 0 V b - primitive 0 V a| ≤
      |primitive 0 G b - primitive 0 G a| + |b-a| * K := by
  rw [i.diff pa ab,h.diff pa ab,abs_of_nonneg (sub_nonneg.mpr ab)]
  have d := ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc pa (lt_add_one b).le) le_rfl) (dom (b+1) ((pa.trans ab).trans_lt (lt_add_one _)))
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae
    (i.inside pa ab).abs ((h.inside pa ab).add (integrable_const K)) d).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (h.inside pa ab) (integrable_const K),setIntegral_const,
    Real.volume_real_Ioc_of_le ab,smul_eq_mul]
  exact add_le_add (le_abs_self _) le_rfl

theorem osc (h : LocalTimeIntegral G) (i : LocalTimeIntegral V)
    {K : ℝ} (dom : ∀ T > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T), |V t| ≤ G t+K)
    (pa : 0 ≤ a) (pb : 0 ≤ b) :
    |primitive 0 V b - primitive 0 V a| ≤
      |primitive 0 G b - primitive 0 G a| + |b-a| * K := by
  rcases le_total a b with ab|ba
  · exact h.osc_le i dom pa ab
  rw [abs_sub_comm,abs_sub_comm (primitive 0 G b),abs_sub_comm b]
  exact h.osc_le i dom pb ba

end LocalTimeIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Strong continuity follows from the square law and a countable family
of spatial pairings. A single integrable function controls the spatial
approximation cost and both time increments. -/
theorem strong_from_pairings {D : Set ℝ} (full : ∀ᵐ t : ℝ, 0 < t → t ∈ D) (zero : 0 ∈ D)
    (v : ℝ → X → ℝ) (mv : ∀ t ∈ D, MemLp (v t) 2 μ)
    (G : ℝ → ℝ) (ig : LocalTimeIntegral G) (pg : ∀ t, 0 ≤ G t)
    (sq : ∀ s ∈ D, 0 < s → ∀ t ∈ D, 0 ≤ t →
      |(∫ x, (v t x)^2 ∂μ)-(∫ x, (v s x)^2 ∂μ)| ≤ |primitive 0 G t-primitive 0 G s|)
    (pair : ∀ s ∈ D, 0 < s → ∀ t ∈ D, 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ g : X → ℝ, MemLp g 2 μ ∧ (∫ x, (v s x-g x)^2 ∂μ) ≤ ε ∧
      |(∫ x, g x*v t x ∂μ)-(∫ x, g x*v s x ∂μ)| ≤
        |primitive 0 G t-primitive 0 G s| + |t-s| * G s) :
    ∃ w : ℝ → Lp ℝ 1 μ, Continuous w ∧ ⇑(w 0) =ᵐ[μ] v 0 ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(w t) =ᵐ[μ] v t := by
  classical
  let u := fun t => if h : t ∈ D then ((mv t h).integrable (by norm_num)).toL1 (v t) else 0
  have eq (t) (h : t ∈ D) : ⇑(u t) =ᵐ[μ] v t := by
    simp only [u,dite_eq_left h]
    exact Integrable.coeFn_toL1 _
  let H := fun t => 6*primitive 0 G t+t
  have ch : ContinuousOn H (Ici 0) :=
    (continuousOn_const.mul ig.continuous).add continuousOn_id
  have mh : MonotoneOn H (Ici 0) := fun a ha b hb ab =>
    add_le_add (mul_le_mul_of_nonneg_left (ig.mono pg ha hb ab) (by norm_num)) ab
  let P := fun t => 4*G t
  have dom (a b : ℝ) (ha : 0 ≤ a) (ab : a < b) :
      (∫ t in Ioc a b, P t)+(b-a) ≤ H b-H a := by
    unfold P H
    rw [integral_const_mul,← ig.diff ha ab.le]
    linarith only [ig.mono pg ha (ha.trans ab.le) ab.le]
  have inc (s) (ds : s ∈ D) (ps : 0 < s) (t) (dt : t ∈ D) (pt : 0 ≤ t) :
      dist (u t) (u s)^2 ≤ |H t-H s| + |t-s| * P s := by
    refine (strong_pair_distance (mv t dt) (mv s ds) (eq _ dt) (eq _ ds)
      (sq s ds ps t dt pt) (pair s ds ps t dt pt)).trans ?_
    unfold P
    rcases le_total s t with st|ts
    · rw [abs_of_nonneg (sub_nonneg.mpr (ig.mono pg ps.le pt st)),
        abs_of_nonneg (sub_nonneg.mpr (mh ps.le pt st))]
      unfold H
      linarith only [st]
    rw [abs_of_nonpos (sub_nonpos.mpr (ig.mono pg pt ps.le ts)),
      abs_of_nonpos (sub_nonpos.mpr (mh pt ps.le ts))]
    unfold H
    linarith only [ts]
  obtain ⟨w,c,z,p⟩ := extend_modulus full zero ch u (fun _ da _ db pa ab =>
    anchor_modulus full (fun _ _ ha l => (ig.inside ha l.le).const_mul 4) mh dom u inc da db pa ab)
  refine ⟨w,c,by rw [z]; exact eq _ zero,?_⟩
  filter_upwards [full,p] with t ht hp
  intro pt
  rw [hp pt]
  exact eq _ (ht pt)

end SpatialRDAttractor.Entry
