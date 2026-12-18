module

public import SpatialRelaxation.WindowTail
public import SpatialRelaxation.PresenceGradLimit

/-! Uniform starting values and small-coordinate bounds for Lemma 4.1. -/

@[expose] public section

open MeasureTheory Real Filter Topology Set

namespace SpatialRDAttractor.Entry.PresenceFamily

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {hi : ℝ} (w : PresenceFamily N n hi i)

private theorem logMono (j : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    logPresence (w.K j) (w.δ j) x ≤ logPresence (w.K j) (w.δ j) y := by
  have hd := w.d j
  exact div_le_div_of_nonneg_right
    (log_le_log (by positivity : 0 < 1 + x/w.δ j)
      (add_le_add_right (div_le_div_of_nonneg_right h hd.le) _))
    (logLevel_pos (w.kpos j) hd).le

/-- One test index works for every profile and starting time obeying the
same entropy budget. Half of the error accounts for the discarded box and
the other half for approximation of the indicator on that box. -/
theorem windowStart (hw : w.coversBoxes) {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {q : S → ℝ} {B b η : ℝ}
    (hq : ∀ i, 0 < q i) (hB : 0 ≤ B) (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ v : Y → S → ℝ, Measurable v →
      (∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) → Integrable (fun x => entropy q (v x)) μ →
      (∫ x, entropy q (v x) ∂μ) ≤ B →
      μ.real {x | b < v x i} - η ≤ ∫ x, w.g j (v x) ∂μ := by
  obtain ⟨K,_,hbox⟩ := windowBox μ hq hB (half_pos hη)
  have hlim : Tendsto (fun j => logPresence (w.K j) (w.δ j) b) atTop (𝓝 1) := by
    simpa only [ite_eq_left hb] using w.lim (fun _ => b) (fun _ => hb.le)
  filter_upwards [hw K, hlim.eventually (lt_mem_nhds (sub_lt_self (1:ℝ) (half_pos hη)))]
    with j cover hlog
  intro v mv hn he bound
  have hg : ∀ᵐ x ∂μ, w.g j (v x) ∈ Icc (0:ℝ) 1 :=
    hn.mono fun x hx => (w.agree j (v x) hx).2.2.2
  have ig : Integrable (fun x => w.g j (v x)) μ := by
    refine (integrable_const (1:ℝ)).mono'
      ((w.sg j).continuous.measurable.comp mv).aestronglyMeasurable ?_
    filter_upwards [hg] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have est : 1 * (μ.real {x | b < v x i} - η/2) ≤ ∫ x, w.g j (v x) + η/2 ∂μ := by
    have me : MeasurableSet {x | b < v x i} := measurableSet_lt measurable_const ((measurable_pi_apply i).comp mv)
    refine windowEvent me (windowBox_measurable mv K) zero_le_one
      (hbox v mv hn he bound) (ig.add (integrable_const (η/2))) ?_ ?_
    · exact hg.mono fun x hx => add_nonneg hx.1 (half_pos hη).le
    filter_upwards [hn] with x hx hx' hK
    rw [(w.agree j (v x) hx).2.1.eq_of_nhds, cover (v x) hx hK, one_pow, one_mul]
    exact sub_le_iff_le_add.mp (le_trans (le_of_lt hlog)
      (w.logMono j hb.le (le_of_lt hx')))
  rw [one_mul, integral_add ig (integrable_const _), integral_const, probReal_univ, one_smul] at est
  linarith only [est]

/-- On concentrations at most the logarithmic shift, both tests are
uniformly small. The cutoff factors can only decrease the logarithm. -/
theorem windowSmall {a : ℝ} (ha : 0 < a) :
    ∀ᶠ j in atTop, ∀ z : S → ℝ, (∀ k, 0 ≤ z k) → z i ≤ w.δ j →
      w.f j z ≤ a ∧ w.g j z ≤ a := by
  have ht := w.level_top.const_div_atTop (log 2)
  filter_upwards [ht.eventually (gt_mem_nhds ha)] with j hj
  intro z hz hsmall
  have hlog : logPresence (w.K j) (w.δ j) (z i) ≤ a := by
    refine (w.logMono j (hz i) hsmall).trans ?_
    rw [logPresence, div_self (w.d j).ne', one_add_one_eq_two]
    exact le_of_lt hj
  have hX := (w.box j z hz).1
  rw [(w.agree j z hz).1.eq_of_nhds, (w.agree j z hz).2.1.eq_of_nhds]
  exact ⟨(mul_le_mul_of_nonneg_left hlog hX.1).trans (mul_le_of_le_one_left ha.le hX.2),
    (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)).trans
      (mul_le_of_le_one_left ha.le (pow_le_one₀ hX.1 hX.2))⟩

end SpatialRDAttractor.Entry.PresenceFamily

