module

public import SpatialRelaxation.Equilibrium
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Uniform control of the reaction term at a positive shift of the entropy.
The original concentrations can vanish on arbitrary subsets of the species. -/

@[expose] public section

open Real Set Filter Topology

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

/-- Evaluate the logarithmic entropy gradient at u + ε, leaving the mass-action
field at the unshifted state. -/
noncomputable def shiftedReaction (q u : S → ℝ) (ε : ℝ) : ℝ :=
  ∑ i, log ((u i + ε) / q i) * N.field u i

theorem field_shift_bound (B : ℝ) (i : S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : S → ℝ), (∀ j, 0 ≤ u j) → (∀ j, u j ≤ B) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        |N.field u i - N.field (fun j => u j + ε) i| ≤ K * ε := by
  let box : Set (S → ℝ) := Icc 0 (fun _ => B+1)
  have hf : ContDiff ℝ 1 (fun u => N.field u i) := by
    unfold field flux monomial
    fun_prop
  obtain ⟨K, hk⟩ := (hf.contDiffOn (s := box)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro u hu hub ε hε hε'
  have hu' : u ∈ box :=
    ⟨hu, fun j => le_trans (hub j) (le_add_of_nonneg_right zero_le_one)⟩
  have hv : (fun j => u j + ε) ∈ box :=
    ⟨fun j => add_nonneg (hu j) hε.le, fun j => add_le_add (hub j) hε'⟩
  have hs : dist u (fun j => u j + ε) ≤ ε := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε.le]
    intro j
    simp [Real.norm_eq_abs, abs_of_pos hε]
  rw [← Real.dist_eq]
  exact (hk.dist_le_mul _ hu' _ hv).trans (mul_le_mul_of_nonneg_left hs K.coe_nonneg)

private theorem shift_log_bound {B x q ε : ℝ} (hx : 0 ≤ x) (hx' : x ≤ B)
    (hq : 0 < q) (he : 0 < ε) (he' : ε ≤ 1) :
    |log ((x + ε)/q)| ≤ (1 + |log (B+1)| + |log q|) * (1 + |log ε|) := by
  have hp := add_pos_of_nonneg_of_pos hx he
  have hl := log_le_log he (le_add_of_nonneg_left hx)
  have hu := log_le_log hp (add_le_add hx' he')
  rw [log_div hp.ne' hq.ne', abs_le]
  have h₁ := mul_nonneg (abs_nonneg (log (B+1))) (abs_nonneg (log ε))
  have h₂ := mul_nonneg (abs_nonneg (log q)) (abs_nonneg (log ε))
  constructor <;> linarith [neg_le_abs (log ε), le_abs_self (log (B+1)),
    abs_nonneg (log (B+1)), abs_nonneg (log ε), le_abs_self (log q), neg_le_abs (log q)]

/-- Section 2.2. The shift error is uniformly O(ε (1 + |log ε|)) on each
closed nonnegative box, including every boundary face. -/
theorem shiftedReaction_error (B : ℝ) {q : S → ℝ} (hq : N.Balanced q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S → ℝ), (∀ j, 0 ≤ u j) → (∀ j, u j ≤ B) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        |N.shiftedReaction q u ε + N.dissipation (fun j => u j + ε) q| ≤
        C * (ε * (1 + |log ε|)) := by
  choose K hK hk using N.field_shift_bound B
  refine ⟨∑ i, (1 + |log (B+1)| + |log (q i)|) * K i, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hK i)
  intro u hu hub ε hε hε'
  have hp : ∀ j, 0 < u j + ε := fun j => add_pos_of_nonneg_of_pos (hu j) hε
  rw [← sub_neg_eq_add, ← N.entropyProduction hp hq]
  unfold shiftedReaction
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul (shift_log_bound (hu i) (hub i) (hq.1 i) hε hε')
    (hk i u hu hub ε hε hε') (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- Uniform error control for every sufficiently small positive shift,
with no positive lower bound on the original concentrations. -/
theorem shiftedReaction_uniform (B : ℝ) {q : S → ℝ} (hq : N.Balanced q)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 ∧ ∀ (u : S → ℝ), (∀ j, 0 ≤ u j) → (∀ j, u j ≤ B) →
      |N.shiftedReaction q u ε + N.dissipation (fun j => u j + ε) q| < η := by
  obtain ⟨C, _, hc⟩ := N.shiftedReaction_error B hq
  have ht : Tendsto (fun ε : ℝ => C * (ε + |ε * log ε|)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun ε : ℝ => C * (ε + |ε * log ε|)) :=
      continuous_const.mul (continuous_id.add continuous_mul_log.abs)
    simpa using hh.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), ht.eventually (gt_mem_nhds hη)]
    with ε he he' hs
  have hp : 0 < ε := he
  have hl : ε < 1 := he'
  refine ⟨hl.le, fun u hu hub => (hc u hu hub ε hp hl.le).trans_lt ?_⟩
  simpa only [abs_mul, abs_of_pos hp, mul_add, mul_one, mul_assoc] using hs

/-- Choose a shift before selecting any state on the box. A decreasing
cutoff with derivative bounded below by −L then costs at most L. -/
theorem shiftedReaction_cutoff (B : ℝ) {q : S → ℝ} (hq : N.Balanced q)
    {H : ℝ} (hH : 0 < H) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ H⁻¹ ∧ ∀ (u : S → ℝ), (∀ j, 0 ≤ u j) →
      (∀ j, u j ≤ B) → ∀ L t : ℝ, -L ≤ t → t ≤ 0 →
      -L ≤ t * N.shiftedReaction q u ε := by
  obtain ⟨ε, he, hε, h⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (inv_pos.mpr hH)))).and
    (N.shiftedReaction_uniform B hq zero_lt_one)).exists
  have hp : 0 < ε := he.1
  have hl : ε < H⁻¹ := he.2
  refine ⟨ε, hp, hε, hl.le, ?_⟩
  intro u hu hub L t ht ht'
  have hd := (N.defectNonneg hq.1 (fun j => u j + ε)).trans
    (N.defectBound hq.1 (fun j => add_pos_of_nonneg_of_pos (hu j) hp))
  have hr := (le_abs_self _).trans (h u hu hub).le
  have hu' : N.shiftedReaction q u ε ≤ 1 := by linarith only [hd, hr]
  exact ht.trans (by simpa using mul_le_mul_of_nonpos_left hu' ht')

end SpatialRDAttractor.Network

