module

public import SpatialRelaxation.WindowTrack
public import SpatialRelaxation.WindowStart

/-! Propagation of a marked fraction through a regular time window. -/

@[expose] public section

open Real Filter Topology Set MeasureTheory

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X]
    {N : Network S E} {hi : ℝ}

/-- A fixed positive starting fraction yields an arbitrarily small bad
space-time volume, uniformly over starting times and tracks. -/
theorem windowSpread (μ : Measure X) [IsProbabilityMeasure μ]
    {q : S → ℝ} {w : ∀ i, PresenceFamily N n hi i} {lo B : ℝ}
    (F : ℝ) {P : ℝ} (T : ℝ) (i : S) {b p η : ℝ}
    (hq : ∀ j, 0 < q j) (hw : (w i).coversBoxes) (hB : 0 ≤ B)
    (hl : 0 < lo) (hP : 0 ≤ P) (hb : 0 < b) (hp : 0 < p) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ {v R}, WindowTrack μ q w lo B F P T v R →
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t → t ≤ T → p ≤ μ.real {x | b < v a x i} →
        ((volume.restrict (Ioc a t)).prod μ).real {y | v y.1 y.2 i ≤ d} ≤ η := by
  have hp4 : 0 < p/4 := by positivity
  have hgrad : Tendsto (fun j => P * (w i).gradientCost lo T F j) atTop (𝓝 0) := by
    simpa only [mul_zero] using! ((w i).gradientCost_limit hl T F).const_mul P
  obtain ⟨j,start,drift,small,grad⟩ :=
    (((w i).windowStart hw μ hq hB hb hp4).and
      ((((w i).driftCost_limit lo T F).eventually (gt_mem_nhds hp4)).and
        (((w i).windowSmall hp4).and
          (hgrad.eventually (gt_mem_nhds (show 0 < (p/4)^2 * η by positivity)))))).exists
  refine ⟨(w i).δ j,(w i).d j,?_⟩
  intro v R h a ha t ht hat hT hmark
  have init := start (v a) (h.slice a) (h.nn a ha) (h.entropy_bound a ha).1
    (h.entropy_bound a ha).2
  have mean : ∀ᵐ r ∂volume.restrict (Ioc a t),
      2*(p/4) ≤ ∫ x, (w i).f j (v r x) ∂μ := by
    filter_upwards [ae_restrict_of_ae h.full,ae_restrict_mem measurableSet_Ioc] with r hr m
    have reg := hr ((h.nonneg a ha).trans m.1.le)
    have gain := h.gain a ha r reg m.1.le (m.2.trans hT) i j
    have cmp := ((w i).test_integrals (h.slice r) (h.nn r reg) j).2.2.2.2
    linarith only [gain,cmp,hmark,init,drift]
  obtain ⟨G,hG,var,cost⟩ := h.variance a ha t ht hat hT i j
  have cnn := h.cylinder (t := t) (h.nonneg a ha)
  let D := {y : ℝ × X | v y.1 y.2 i ≤ (w i).δ j}
  have hd : MeasurableSet D :=
    measurableSet_le ((measurable_pi_apply i).comp h.meas) measurable_const
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp4)
  have rhs := (mul_le_mul_of_nonneg_left cost hP).trans (le_of_lt grad)
  refine le_trans (windowChebyshev
    (F := fun y : ℝ × X => (w i).f j (v y.1 y.2))
    (((w i).sf j).continuous.measurable.comp h.meas)
    (cnn.mono fun y hy => ((w i).agree j _ hy).2.2.1) hG var mean hp4 hd ?_) rhs
  filter_upwards [ae_restrict_of_ae cnn,ae_restrict_mem hd] with y hy hm
  exact (small _ hy hm).1

/-- Once the marked fraction is close to one, every later regular slice has
small bad volume. Here only the drift estimate is needed. -/
theorem windowSpreadSlice (μ : Measure X) [IsProbabilityMeasure μ]
    {q : S → ℝ} {w : ∀ i, PresenceFamily N n hi i} {B : ℝ}
    (lo F P T : ℝ) (i : S) {b η : ℝ}
    (hq : ∀ j, 0 < q j) (hw : (w i).coversBoxes) (hB : 0 ≤ B) (hb : 0 < b) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ {v R}, WindowTrack μ q w lo B F P T v R →
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t → t ≤ T → 1-η/8 ≤ μ.real {x | b < v a x i} →
        μ.real {x | v t x i ≤ d} < η := by
  have he : 0 < η/8 := by positivity
  obtain ⟨j,start,drift,small⟩ :=
    (((w i).windowStart hw μ hq hB hb he).and
      ((((w i).driftCost_limit lo T F).eventually (gt_mem_nhds he)).and
        ((w i).windowSmall (show (0:ℝ) < 1/2 by norm_num)))).exists
  refine ⟨(w i).δ j,(w i).d j,?_⟩
  intro v R h a ha t ht hat hT hmark
  have init := start (v a) (h.slice a) (h.nn a ha) (h.entropy_bound a ha).1
    (h.entropy_bound a ha).2
  have gain := h.gain a ha t ht hat hT i j
  have nn := h.nn t ht
  have ig := ((w i).test_integrals (h.slice t) nn j).1
  have hd : MeasurableSet {x | v t x i ≤ (w i).δ j} :=
    measurableSet_le ((measurable_pi_apply i).comp (h.slice t)) measurable_const
  have check := sliceChebyshev (a := 1/2) ig
    (nn.mono fun x hx => ((w i).agree j _ hx).2.2.2.2) hd (by
      filter_upwards [ae_restrict_of_ae nn,ae_restrict_mem hd] with x hx hm
      exact (small _ hx hm).2)
  linarith only [check,init,drift,hmark,gain,hη]

end SpatialRDAttractor.Entry

