module

public import SpatialRelaxation.Cycle
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace SpatialRDAttractor.Cycle

open Real

noncomputable section

/-- Denominator of the catalyst concentration in (6.2). -/
def scale (γ ε t : ℝ) := 1 + ε * (exp (γ * t) - 1)

/-- Time elapsed at the instantaneous catalytic rate. -/
def clock (γ ε t : ℝ) := γ⁻¹ * log (scale γ ε t)

/-- Homogeneous trajectory with initial state (1+α,1+β,ε). -/
def path (k γ α β ε t : ℝ) : Fin 3 → ℝ :=
  ![1 + α * exp (-k * clock γ ε t),
    1 + (β + α * k * clock γ ε t) * exp (-k * clock γ ε t),
    ε * exp (γ * t) / scale γ ε t]

variable {γ ε t k : ℝ}

theorem scale_pos (hg : 0 < γ) (he : 0 < ε) (ht : 0 ≤ t) : 0 < scale γ ε t := by
  have hu := Real.one_le_exp_iff.mpr (mul_nonneg hg.le ht)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg he.le (sub_nonneg.mpr hu))

theorem path_zero (k γ α β ε : ℝ) :
    path k γ α β ε 0 = ![1+α,1+β,ε] := by
  simp [path, clock, scale]

theorem scale_deriv (γ ε t : ℝ) : HasDerivAt (scale γ ε) (ε * (exp (γ*t) * γ)) t := by
  have hu : HasDerivAt (fun t => exp (γ*t)) (exp (γ*t) * γ) t := by
    simpa using ((hasDerivAt_id' t).const_mul γ).exp
  exact ((hu.sub_const 1).const_mul ε).const_add 1

theorem clock_deriv (hg : 0 < γ) (he : 0 < ε) (ht : 0 ≤ t) :
    HasDerivAt (clock γ ε) (ε * exp (γ*t) / scale γ ε t) t := by
  have h := ((scale_deriv γ ε t).log (scale_pos hg he ht).ne').const_mul γ⁻¹
  rw [show γ⁻¹ * (ε * (exp (γ*t) * γ) / scale γ ε t) = ε * exp (γ*t) / scale γ ε t
    by field_simp] at h
  exact h

/-- The explicit solution in (6.2) solves the five-arrow reaction ODE at every
nonnegative time, including the initial time. -/
theorem path_deriv (hk : 0 < k) (hg : 0 < γ) (he : 0 < ε) (ht : 0 ≤ t) (α β : ℝ) :
    HasDerivAt (path k γ α β ε) ((network hk hg).field (path k γ α β ε t)) t := by
  rw [field, hasDerivAt_pi]
  have hc := clock_deriv hg he ht
  have hx := (hc.const_mul (-k)).exp
  have hu : HasDerivAt (fun t => exp (γ*t)) (exp (γ*t) * γ) t := by
    simpa using ((hasDerivAt_id' t).const_mul γ).exp
  have hw := scale_pos hg he ht
  intro i
  fin_cases i
  · convert! (hx.const_mul α).const_add 1 using 1
    simp [path]
    ring
  · convert! ((((hc.const_mul (α*k)).const_add β).mul hx).const_add 1) using 1
    simp [path]
    ring
  · convert! ((hu.const_mul ε).fun_div (scale_deriv γ ε t) hw.ne') using 1
    simp [path]
    field_simp

/-- Time at which the homogeneous catalyst first reaches one half. -/
def halfTime (γ ε : ℝ) := γ⁻¹ * log ((1-ε)/ε)

/-- Before the half-time, the catalyst is strictly below one half. At and
after the half-time it is at least one half. -/
theorem catalyst_half_iff (hg : 0 < γ) (he : 0 < ε) (hb : ε < 1/2)
    (ht : 0 ≤ t) (k α β : ℝ) :
    1/2 ≤ path k γ α β ε t 2 ↔ halfTime γ ε ≤ t := by
  have hm : 0 < (1-ε)/ε := div_pos (by linarith) he
  change 1/2 ≤ ε * exp (γ*t) / scale γ ε t ↔ γ⁻¹ * log ((1-ε)/ε) ≤ t
  rw [le_div_iff₀ (scale_pos hg he ht), inv_mul_le_iff₀ hg, Real.log_le_iff_le_exp hm,
    div_le_iff₀ he]
  unfold scale
  constructor <;> intro h <;> linarith

theorem halfTime_pos (hg : 0 < γ) (he : 0 < ε) (hb : ε < 1/2) : 0 < halfTime γ ε :=
  mul_pos (inv_pos.mpr hg) (Real.log_pos ((lt_div_iff₀ he).mpr (by linarith)))

theorem catalyst_at_halfTime (hg : 0 < γ) (he : 0 < ε) (hb : ε < 1/2) (k α β : ℝ) :
    path k γ α β ε (halfTime γ ε) 2 = 1/2 := by
  have hm : 0 < (1-ε)/ε := div_pos (by linarith) he
  change ε * exp (γ * halfTime γ ε) / scale γ ε (halfTime γ ε) = 1/2
  rw [div_eq_iff (scale_pos hg he (halfTime_pos hg he hb).le).ne']
  unfold scale halfTime
  rw [mul_inv_cancel_left₀ hg.ne', Real.exp_log hm]
  field_simp
  ring

end

end SpatialRDAttractor.Cycle

