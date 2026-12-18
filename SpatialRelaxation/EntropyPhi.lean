module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Scalar entropy truncation for Proposition 2.1. -/

@[expose] public section

open Real MeasureTheory Filter Set Topology
open scoped ContDiff

namespace SpatialRDAttractor.EntropyCutoff

noncomputable section

/-- Smooth decreasing step, one through 1 and zero from 2. -/
def chi (s : ℝ) := smoothTransition (2-s)

theorem chi_smooth : ContDiff ℝ ∞ chi :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem chi_anti : Antitone chi :=
  fun _ _ h => smoothTransition.monotone (sub_le_sub_left h _)

theorem chi_one {s : ℝ} (hs : s ≤ 1) : chi s = 1 :=
  smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-s)

theorem chi_zero {s : ℝ} (hs : 2 ≤ s) : chi s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith : 2-s ≤ 0)

theorem chi_bound (s : ℝ) : chi s ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem chi_deriv_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv chi x| ≤ C := by
  have hc := (contDiff_infty_iff_deriv.mp chi_smooth).2.continuous.abs
  obtain ⟨t,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (1:ℝ) 2).Nonempty from ⟨1, le_rfl, by norm_num⟩) hc.continuousOn
  refine ⟨1 + |deriv chi t|, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (1:ℝ) 2
  · exact (hmax hx).trans (le_add_of_nonneg_left zero_le_one)
  have hz : HasDerivAt chi 0 x := by
    by_cases h : x < 1
    · exact (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y < 1 from Iio_mem_nhds h) fun _ hy => chi_one hy.le)
    have h2 : 2 < x := lt_of_not_ge fun h2 => hx ⟨le_of_not_gt h,h2⟩
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, 2 < y from Ioi_mem_nhds h2) fun _ hy => chi_zero hy.le)
  rw [hz.deriv, abs_zero]
  positivity

/-- The shifted double logarithm. -/
def L (s : ℝ) := log (log (exp 1 + s))

/-- Extension of the derivative by one on the negative half-line. -/
def slope (M s : ℝ) := if s ≤ 0 then 1 else chi (1 + L s - L M)

/-- The scalar primitive of Proposition 2.1. -/
def phi (M s : ℝ) := ∫ x in (0:ℝ)..s, slope M x

variable {M s : ℝ}

theorem log_pos_shift (hs : 0 ≤ s) : 0 < log (exp 1 + s) := by
  exact log_pos (lt_of_lt_of_le (one_lt_exp_iff.mpr zero_lt_one) (le_add_of_nonneg_right hs))

theorem slope_one (hs : s ≤ M) : slope M s = 1 := by
  unfold slope
  split
  · rfl
  next h =>
    have hp := le_of_not_ge h
    have hle : L s ≤ L M := log_le_log (log_pos_shift hp)
      (log_le_log (by positivity) (add_le_add_right hs _))
    exact chi_one (by linarith)

theorem slope_range (M s : ℝ) : slope M s ∈ Icc (0:ℝ) 1 := by
  unfold slope
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact chi_bound _

theorem slope_smooth (hm : 0 < M) : ContDiff ℝ ∞ (slope M) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x < M
  · exact (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y < M from Iio_mem_nhds h) fun _ hy => slope_one hy.le)
  have hx := hm.trans_le (le_of_not_gt h)
  have hL : ContDiffAt ℝ ∞ L x :=
    ((contDiffAt_const.add contDiffAt_id).log
      (show exp 1 + x ≠ 0 by positivity)).log (log_pos_shift hx.le).ne'
  have hc : ContDiffAt ℝ ∞ (fun y => chi (1 + L y - L M)) x :=
    chi_smooth.contDiffAt.comp x ((contDiffAt_const.add hL).sub contDiffAt_const)
  exact hc.congr_of_eventuallyEq
    (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, 0 < y from Ioi_mem_nhds hx) fun _ hy => ite_eq_right hy.not_ge)

theorem phi_deriv (hm : 0 < M) : deriv (phi M) = slope M := by
  have hc := (slope_smooth hm).continuous
  funext x
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).deriv

theorem phi_smooth (hm : 0 < M) : ContDiff ℝ ∞ (phi M) := by
  refine contDiff_infty_iff_deriv.mpr ⟨intervalIntegral.differentiable_integral_of_continuous
    (slope_smooth hm).continuous,?_⟩
  rw [phi_deriv hm]
  exact slope_smooth hm

theorem phi_deriv_formula (hm : 0 < M) (hs : 0 ≤ s) :
    deriv (phi M) s = chi (1 + L s - L M) := by
  rw [phi_deriv hm]
  rcases hs.eq_or_lt with h|h
  · subst s
    have hle : L 0 ≤ L M := log_le_log (log_pos_shift le_rfl)
      (log_le_log (by positivity) (add_le_add_right hm.le _))
    rw [slope_one hm.le, chi_one (by linarith)]
  · exact ite_eq_right h.not_ge

theorem phi_bounds (hm : 0 < M) (hs : 0 ≤ s) : 0 ≤ phi M s ∧ phi M s ≤ s := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall hs (fun x => (slope_range M x).1), ?_⟩
  have hc := (slope_smooth hm).continuous
  calc
    _ ≤ ∫ _x in (0:ℝ)..s, (1:ℝ) := intervalIntegral.integral_mono_on hs
      (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun x _ => (slope_range M x).2)
    _ = s := by simp

theorem phi_identity (hs : 0 ≤ s) (h : s ≤ M) : phi M s = s := by
  calc
    _ = ∫ _x in (0:ℝ)..s, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs]
      exact fun _ hx => slope_one (hx.2.trans h)
    _ = s := by simp

theorem phi_eventually (hs : 0 ≤ s) :
    ∀ᶠ M in atTop, phi M s = s ∧ deriv (phi M) s = 1 ∧ deriv (deriv (phi M)) s = 0 := by
  filter_upwards [eventually_gt_atTop s] with M hm
  have h := hs.trans_lt hm
  rw [phi_deriv h]
  refine ⟨phi_identity hs hm.le, slope_one hm.le, ?_⟩
  exact ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
    (show slope M =ᶠ[𝓝 s] fun _ => (1:ℝ) from
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 s, y < M from Iio_mem_nhds hm) fun _ hy => slope_one hy.le)).deriv

theorem phi_deriv_zero (hm : 0 < M) (hs : exp (exp (1 + L M)) ≤ s) :
    deriv (phi M) s = 0 := by
  have h := (exp_pos _).trans_le hs
  have h1 : exp (1 + L M) ≤ log (exp 1 + s) :=
    (le_log_iff_exp_le (by positivity)).mpr (hs.trans (le_add_of_nonneg_left (exp_pos _).le))
  have h2 : 1 + L M ≤ L s := (le_log_iff_exp_le (log_pos_shift h.le)).mpr h1
  rw [phi_deriv_formula hm h.le, chi_zero (by linarith)]

theorem slope_deriv_zero (h : s < M) : deriv (slope M) s = 0 :=
  ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
    (show slope M =ᶠ[𝓝 s] fun _ => (1:ℝ) from
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 s, y < M from Iio_mem_nhds h) fun _ hy => slope_one hy.le)).deriv

theorem slope_deriv (M : ℝ) (hs : 0 < s) :
    deriv (slope M) s = deriv chi (1 + L s - L M) / ((exp 1 + s) * log (exp 1 + s)) := by
  have hp : 0 < exp 1 + s := by positivity
  have hl := log_pos_shift hs.le
  have hL : HasDerivAt L (1/(exp 1+s)/log (exp 1+s)) s :=
    (((hasDerivAt_id' s).const_add (exp 1)).log hp.ne').log hl.ne'
  have hc := ((contDiff_infty_iff_deriv.mp chi_smooth).1 (1 + L s - L M)).hasDerivAt
  have h := (hc.comp s (h₂ := chi) ((hL.const_add 1).sub_const (L M))).congr_of_eventuallyEq
    (f₁ := slope M)
    (Filter.Eventually.mono (show ∀ᶠ y in 𝓝 s, 0 < y from Ioi_mem_nhds hs) fun _ hy => ite_eq_right hy.not_ge)
  rw [h.deriv]
  field_simp

/-- The same curvature coefficient works for every positive cutoff scale.
The curvature vanishes strictly below that scale. -/
theorem phi_curvature : ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ s : ℝ, 0 ≤ s →
    |deriv (deriv (phi M)) s| ≤ C / ((exp 1+s)*log (exp 1+s)) ∧
    (s < M → deriv (deriv (phi M)) s = 0) := by
  obtain ⟨C,hC,hb⟩ := chi_deriv_bound
  refine ⟨C,hC, fun M hm s hs => ?_⟩
  rw [phi_deriv hm]
  refine ⟨?_, fun h => slope_deriv_zero h⟩
  have hd := mul_pos (show 0 < exp 1+s by positivity) (log_pos_shift hs)
  rcases hs.eq_or_lt with h|h
  · subst s
    rw [slope_deriv_zero hm, abs_zero]
    exact (div_pos hC hd).le
  rw [slope_deriv M h, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (hb _) hd.le

/-- Fixed-scale truncation is bounded independently of the argument. -/
theorem phi_uniform (hm : 0 < M) (hs : 0 ≤ s) :
    phi M s ≤ exp (exp (1 + L M)) := by
  let B := exp (exp (1 + L M))
  have hb : 0 ≤ B := (exp_pos _).le
  rcases le_total s B with h|h
  · exact (phi_bounds hm hs).2.trans h
  have hc := (slope_smooth hm).continuous
  have hz : (∫ x in B..s, slope M x) = 0 := by
    calc
      _ = ∫ _x in B..s, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h]
        intro x hx
        rw [← phi_deriv hm, phi_deriv_zero hm hx.1]
      _ = 0 := by simp
  unfold phi
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 B) (hc.intervalIntegrable B s), hz, add_zero]
  exact (phi_bounds hm hb).2

end

end SpatialRDAttractor.EntropyCutoff

