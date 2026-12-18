module

public import SpatialRelaxation.TensorRateCore
public import SpatialRelaxation.EntropyPhi
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removal of the entropy cutoff at a finite-entropy endpoint, including vacuum. -/

@[expose] public section

open Real MeasureTheory Filter Topology

namespace SpatialRDAttractor

open EntropyCutoff

/-- A positive shift of at most one costs at most another copy of the
entropy plus a reference-dependent constant. -/
theorem rel_shift_bound {q x ε : ℝ} (hq : 0 < q) (hx : 0 ≤ x)
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    rel q (x + ε) ≤ 2 * rel q x + (q * (exp 1 - 1) + |log q|) := by
  have hp := add_pos_of_nonneg_of_pos hx hε
  have hd := rel_dual hx hq (log ((x + ε)/q))
  rw [exp_log (div_pos hp hq), mul_sub, mul_div_cancel₀ _ hq.ne'] at hd
  have hlog : log ((x + ε)/q) ≤ x + |log q| := by
    rw [log_div hp.ne' hq.ne']
    linarith only [log_le_sub_one_of_pos hp, neg_le_abs (log q), h1]
  have he : ε * log ((x + ε)/q) ≤ x + |log q| :=
    (mul_le_mul_of_nonneg_left hlog hε.le).trans (mul_le_of_le_one_left (by positivity) h1)
  have hd' := rel_dual hx hq 1
  unfold rel at *
  linarith only [hd, he, hd']

/-- Relative entropy is continuous even at the origin, where it takes value q. -/
theorem continuous_rel {q : ℝ} (hq : 0 < q) : Continuous (rel q) := by
  have h : rel q = fun x => x * log x - x * log q - x + q := by
    funext x
    by_cases hx : x = 0
    · simp [rel, hx]
    · rw [rel, log_div hx hq.ne', mul_sub]
  rw [h]
  exact ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub
    continuous_id).add continuous_const

variable {S : Type*} [Fintype S] {q z : S → ℝ}

theorem continuous_entropy (hq : ∀ i, 0 < q i) : Continuous (entropy q) :=
  continuous_finsetSum _ fun i _ => (continuous_rel (hq i)).comp (continuous_apply i)

namespace Entry

/-- Majorant uniform in both cutoff parameters. -/
theorem endpoint_bound (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i) {M ε : ℝ}
    (hm : 0 < M) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ‖phi M (shiftedH q z ε)‖ ≤ 2 * entropy q z + ∑ i, (q i * (exp 1 - 1) + |log (q i)|) := by
  have hp : 0 ≤ shiftedH q z ε :=
    Finset.sum_nonneg fun i _ => rel_nonneg (add_nonneg (hz i) hε.le) (hq i)
  have hb := phi_bounds hm hp
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  refine hb.2.trans ?_
  unfold shiftedH entropy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => rel_shift_bound (hq i) (hz i) hε h1

variable {ι : Type*} {l : Filter ι} {M ε : ι → ℝ}

/-- The diagonal limit requires no comparison of the speeds of the two parameters. -/
theorem endpoint_tendsto (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i)
    (hm : Tendsto M l atTop) (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < ε n) :
    Tendsto (fun n => phi (M n) (shiftedH q z (ε n))) l (𝓝 (entropy q z)) := by
  have h : Tendsto (fun n => shiftedH q z (ε n)) l (𝓝 (entropy q z)) := by
    apply (continuous_entropy hq).continuousAt.tendsto.comp
      (f := fun n i => z i + ε n)
    exact tendsto_pi_nhds.mpr fun i => by simpa using (tendsto_const_nhds (x := z i)).add hε
  refine h.congr' ?_
  filter_upwards [hpos, hm.eventually (eventually_ge_atTop (entropy q z + 1)),
    h.eventually (Iio_mem_nhds (show entropy q z < entropy q z + 1 by linarith))] with n hp hM hh
  have hx : 0 ≤ shiftedH q z (ε n) :=
    Finset.sum_nonneg fun i _ => rel_nonneg (add_nonneg (hz i) hp.le) (hq i)
  exact (phi_identity hx (le_trans (le_of_lt hh) hM)).symm

/-- Dominated convergence for a finite-entropy slice. Finite measure suffices,
so in particular this applies to normalized spatial measure. -/
theorem endpoint_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [l.IsCountablyGenerated]
    (hq : ∀ i, 0 < q i) {u : Ω → S → ℝ} (hu : AEMeasurable u μ)
    (hz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i) (he : Integrable (fun x => entropy q (u x)) μ)
    (hm : Tendsto M l atTop) (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < ε n) :
    Tendsto (fun n => ∫ x, phi (M n) (shiftedH q (u x) (ε n)) ∂μ)
      l (𝓝 (∫ x, entropy q (u x) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * entropy q (u x) + ∑ i, (q i * (exp 1 - 1) + |log (q i)|)) ?_ ?_
    ((he.const_mul 2).add (integrable_const _)) ?_
  · filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
    have hc : Continuous (fun z => phi (M n) (shiftedH q z (ε n))) :=
      (phi_smooth hn).continuous.comp ((continuous_entropy hq).comp
        (continuous_pi fun i => (continuous_apply i).add continuous_const))
    exact (hc.measurable.comp_aemeasurable hu).aestronglyMeasurable
  · filter_upwards [hm.eventually (eventually_gt_atTop 0), hpos,
      hε.eventually (Iio_mem_nhds zero_lt_one)] with n hn hp h1
    filter_upwards [hz] with x hx
    exact endpoint_bound hq hx hn hp (le_of_lt h1)
  · filter_upwards [hz] with x hx
    exact endpoint_tendsto hq hx hm hε hpos

end Entry

end SpatialRDAttractor

