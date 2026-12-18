module

public import SpatialRelaxation.HeatDamping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

noncomputable def halfFloor (g s : ℝ) := exp (g*s) / (1+exp (g*s))
noncomputable def dampingClock (g s : ℝ) := (log (1+exp (g*s)) - log 2) / g
noncomputable def envelopeA (k g M s : ℝ) := M * exp (-k*dampingClock g s)
noncomputable def envelopeB (k g M s : ℝ) := (1+k*s)*envelopeA k g M s

variable {L D T g k M t : ℝ}

theorem halfFloor_deriv (g t : ℝ) :
    HasDerivAt (halfFloor g) (g*halfFloor g t*(1-halfFloor g t)) t := by
  have e := ((hasDerivAt_id' t).const_mul g).exp
  have ne : 1+exp (g*t) ≠ 0 := by positivity
  convert! e.fun_div (e.const_add 1) ne using 1
  unfold halfFloor
  field_simp

theorem halfFloor_error (g t : ℝ) : 1 - halfFloor g t ≤ exp (-g*t) := by
  rw [halfFloor,neg_mul,exp_neg]
  have p := exp_pos (g*t)
  field_simp
  linarith

theorem dampingClock_deriv (hg : 0 < g) (t : ℝ) :
    HasDerivAt (dampingClock g) (halfFloor g t) t := by
  have e := (((hasDerivAt_id' t).const_mul g).exp.const_add 1).log (by positivity)
  convert! (e.sub_const (log 2)).div_const g using 1
  unfold halfFloor
  field_simp

theorem dampingClock_floor (hg : 0 < g) (t : ℝ) :
    t - log 2 / g ≤ dampingClock g t := by
  have b := log_le_log (exp_pos (g*t)) (le_add_of_nonneg_left zero_le_one)
  rw [log_exp] at b
  unfold dampingClock
  rw [sub_div]
  exact sub_le_sub (by rw [le_div_iff₀ hg,mul_comm]; exact b) le_rfl

theorem envelopeA_deriv (hg : 0 < g) (k M t : ℝ) :
    HasDerivAt (envelopeA k g M) (-k*halfFloor g t*envelopeA k g M t) t := by
  convert! (((dampingClock_deriv hg t).const_mul (-k)).exp.const_mul M) using 1
  unfold envelopeA
  ring

theorem envelopeB_deriv (hg : 0 < g) (k M t : ℝ) :
    HasDerivAt (envelopeB k g M)
      (k*envelopeA k g M t - k*halfFloor g t*envelopeB k g M t) t := by
  convert! (((hasDerivAt_id' t).const_mul k).const_add 1).mul
    (envelopeA_deriv hg k M t) using 1
  unfold envelopeB
  ring

theorem envelopeA_bound (hk : 0 < k) (hg : 0 < g) (hm : 0 ≤ M) (t : ℝ) :
    envelopeA k g M t ≤ M * (2:ℝ)^(k/g) * exp (-k*t) := by
  rw [envelopeA,mul_assoc,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),← exp_add]
  apply mul_le_mul_of_nonneg_left _ hm
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonpos_left (dampingClock_floor hg t) (neg_nonpos.mpr hk.le)).trans_eq ?_
  ring

theorem envelopeA_zero (k g M : ℝ) : envelopeA k g M 0 = M := by
  simp [envelopeA,dampingClock,one_add_one_eq_two]

theorem envelopeB_zero (k g M : ℝ) : envelopeB k g M 0 = M := by
  simp [envelopeB,envelopeA_zero]

theorem catalyst_after_half {c ct cx cxx : ℝ → ℝ → ℝ}
    (hl : 0 < L) (hd : 0 ≤ D) (hg : 0 < g)
    (h : Classical L c ct cx cxx)
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ct t x - D*cxx t x = g*c t x*(1-c t x))
    (nn : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 ≤ c t x)
    (ht : 0 < T) (ini : ∀ x ∈ Icc 0 L, 1/2 ≤ c T x) :
    ∀ s, 0 < s → ∀ x ∈ Icc 0 L, halfFloor g s ≤ c (T+s) x := by
  have cf := continuous_iff_continuousAt.mpr (fun t => (halfFloor_deriv g t).continuousAt)
  have scalar := scalar_classical L (f := halfFloor g) (d := fun t => g*halfFloor g t*(1-halfFloor g t))
    (fun t _ => halfFloor_deriv g t) (by fun_prop)
  refine heat_compare hl hd hg.le scalar (h.restart ht) (scalar_trace L cf.continuousAt)
    (h.restart_trace hl ht) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa [halfFloor,one_add_one_eq_two] using ini x (Ioc_subset_Icc_self hx)
  intro s hs x hx lt
  simp only [Pi.zero_apply,mul_zero,sub_zero,pde _ (add_pos ht hs) x hx]
  have fp : 0 ≤ halfFloor g s := by unfold halfFloor; positivity
  linarith only [mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr lt.le))
    (add_nonneg fp (nn _ (add_pos ht hs) x hx))]

end SpatialRDAttractor.Cycle

