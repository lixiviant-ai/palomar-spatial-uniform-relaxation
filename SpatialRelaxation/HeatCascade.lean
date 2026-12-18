module

public import SpatialRelaxation.HeatClock
public import SpatialRelaxation.HeatCompareLogistic
public import SpatialRelaxation.HeatCosineBase

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

/-- The three equations on a reflecting interval, with a classical
positive-time evolution and L² traces at zero. The only a priori bound
on a positive-time solution used here is a lower bound on the catalyst. -/
structure IntervalSolution (L Da Db Dc k g M ε : ℝ) where
  a : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  c : ℝ → ℝ → ℝ
  a₀ : ℝ → ℝ
  b₀ : ℝ → ℝ
  c₀ : ℝ → ℝ
  atime : ℝ → ℝ → ℝ
  ax : ℝ → ℝ → ℝ
  axx : ℝ → ℝ → ℝ
  btime : ℝ → ℝ → ℝ
  bx : ℝ → ℝ → ℝ
  bxx : ℝ → ℝ → ℝ
  ctime : ℝ → ℝ → ℝ
  cx : ℝ → ℝ → ℝ
  cxx : ℝ → ℝ → ℝ
  ca : Classical L a atime ax axx
  cb : Classical L b btime bx bxx
  cc : Classical L c ctime cx cxx
  ta : Trace L a a₀
  tb : Trace L b b₀
  tc : Trace L c c₀
  ia : ∀ᵐ x ∂volume.restrict (Ioc 0 L), |a₀ x-1| ≤ M
  ib : ∀ᵐ x ∂volume.restrict (Ioc 0 L), |b₀ x-1| ≤ M
  ic : ∀ᵐ x ∂volume.restrict (Ioc 0 L), c₀ x ∈ Icc (0:ℝ) 1
  seed : cosineCoeff L c₀ 0 = ε
  lower : ∃ R ≥ (0:ℝ), ∀ t, 0 < t → ∀ x ∈ Icc 0 L, -R ≤ c t x
  pa : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, atime t x - Da*axx t x = k*c t x*(1-a t x)
  pb : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, btime t x - Db*bxx t x = k*c t x*(a t x-b t x)
  pc : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ctime t x - Dc*cxx t x = g*c t x*(1-c t x)

namespace IntervalSolution

variable {L Da Db Dc k g M ε T : ℝ} (w : IntervalSolution L Da Db Dc k g M ε)

theorem catalyst_box (hl : 0 < L) (hc : 0 ≤ Dc) (hg : 0 < g) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, w.c t x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨R,hR,low⟩ := w.lower
  exact logistic_bounds hl hc hg w.cc w.tc w.ic hR low w.pc

theorem initial_box (hl : 0 < L) (ha : 0 ≤ Da) (hb : 0 ≤ Db) (hc : 0 ≤ Dc)
    (hk : 0 < k) (hg : 0 < g) (hm : 0 ≤ M) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, |w.a t x - 1| ≤ M ∧ |w.b t x - 1| ≤ M := by
  have nn (t) (ht : 0 < t) (x) (hx : x ∈ Icc 0 L) : 0 ≤ k*w.c t x :=
    mul_nonneg hk.le (w.catalyst_box hl hc hg t ht x hx).1
  have a := damped_box (r := fun t x => k*w.c t x) (v := fun _ _ => 1) hl ha w.ca w.ta w.ia
    nn (fun _ _ _ _ => by simpa using hm) w.pa
  have b := damped_box (r := fun t x => k*w.c t x) hl hb w.cb w.tb w.ib nn a w.pb
  exact fun t ht x hx => ⟨a t ht x hx,b t ht x hx⟩

theorem cascade (hl : 0 < L) (ha : 0 ≤ Da) (hb : 0 ≤ Db) (hc : 0 ≤ Dc)
    (hk : 0 < k) (hg : 0 < g) (hm : 0 ≤ M)
    (ht : 0 < T) (half : ∀ x ∈ Icc 0 L, 1/2 ≤ w.c T x) :
    ∀ s, 0 < s → ∀ x ∈ Icc 0 L,
      |w.a (T+s) x-1| ≤ envelopeA k g M s ∧ |w.b (T+s) x-1| ≤ envelopeB k g M s ∧
      |1-w.c (T+s) x| ≤ exp (-g*s) := by
  have box := w.catalyst_box hl hc hg
  have floor := catalyst_after_half hl hc hg w.cc w.pc (fun t ht x hx => (box t ht x hx).1) ht half
  have ini := w.initial_box hl ha hb hc hk hg hm T ht
  let r := fun s x => k*w.c (T+s) x
  have nn (s) (hs : 0 < s) (x) (hx : x ∈ Icc 0 L) : 0 ≤ r s x :=
    mul_nonneg hk.le (box _ (add_pos ht hs) x hx).1
  have low (s) (hs : 0 < s) (x) (hx : x ∈ Icc 0 L) : k*halfFloor g s ≤ r s x :=
    mul_le_mul_of_nonneg_left (floor s hs x hx) hk.le
  have ap (s) : 0 ≤ envelopeA k g M s := mul_nonneg hm (exp_pos _).le
  have ac := continuous_iff_continuousAt.mpr fun s => (envelopeA_deriv hg k M s).continuousAt
  have bc := continuous_iff_continuousAt.mpr fun s => (envelopeB_deriv hg k M s).continuousAt
  have fc := continuous_iff_continuousAt.mpr fun s => (halfFloor_deriv g s).continuousAt
  have first : ∀ s, 0 < s → ∀ x ∈ Icc 0 L, |w.a (T+s) x-1| ≤ envelopeA k g M s := by
    refine damped_compare hl ha (w.ca.restart ht) (w.ca.restart_trace hl ht)
      (d := fun s => -k*halfFloor g s*envelopeA k g M s)
      (fun s _ => envelopeA_deriv hg k M s) (by fun_prop) ac.continuousAt ?_ nn ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [envelopeA_zero]
      exact (ini x (Ioc_subset_Icc_self hx)).1
    intro s hs x hx
    rw [w.pa _ (add_pos ht hs) x hx]
    change |r s x * _ + r s x * _| ≤ _
    rw [← mul_add,sub_add_sub_cancel,sub_self,mul_zero,abs_zero]
    linarith only [mul_le_mul_of_nonneg_right (low s hs x hx) (ap s)]
  have second : ∀ s, 0 < s → ∀ x ∈ Icc 0 L, |w.b (T+s) x-1| ≤ envelopeB k g M s := by
    refine damped_compare hl hb (w.cb.restart ht) (w.cb.restart_trace hl ht)
      (d := fun s => k*envelopeA k g M s - k*halfFloor g s*envelopeB k g M s)
      (fun s _ => envelopeB_deriv hg k M s) (by fun_prop) bc.continuousAt ?_ nn ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [envelopeB_zero]
      exact (ini x (Ioc_subset_Icc_self hx)).2
    intro s hs x hx
    rw [w.pb _ (add_pos ht hs) x hx]
    change |r s x * _ + r s x * _| ≤ _
    rw [← mul_add,sub_add_sub_cancel,abs_mul,abs_of_nonneg (nn s hs x hx)]
    have rk : r s x ≤ k := mul_le_of_le_one_right hk.le (box _ (add_pos ht hs) x hx).2
    have bp : 0 ≤ envelopeB k g M s := mul_nonneg (by positivity) (ap s)
    refine (mul_le_mul rk (first s hs x hx) (abs_nonneg _) hk.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (low s hs x hx) bp]
  intro s hs x hx
  refine ⟨first s hs x hx,second s hs x hx,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (box _ (add_pos ht hs) x hx).2)]
  exact (sub_le_sub_left (floor s hs x hx) 1).trans (halfFloor_error g s)

end IntervalSolution
end SpatialRDAttractor.Cycle

