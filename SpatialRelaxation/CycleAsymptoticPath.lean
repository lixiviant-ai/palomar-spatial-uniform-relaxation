module

public import SpatialRelaxation.CyclePath
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Real Filter Topology

namespace SpatialRDAttractor.Cycle

variable {k γ ε : ℝ}

private theorem decay {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => exp (-a*t)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha

theorem linear_decay (hk : 0 < k) :
    Tendsto (fun t => t*exp (-k*t)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk

private theorem scale_ratio (hg : 0 < γ) (ε : ℝ) :
    Tendsto (fun t => scale γ ε t / exp (γ*t)) atTop (𝓝 ε) := by
  have h := ((decay hg).const_mul (1-ε)).const_add ε
  rw [mul_zero,add_zero] at h
  refine h.congr fun t => ?_
  rw [neg_mul,exp_neg,scale]
  field_simp
  ring

/-- The elapsed catalytic time has a finite offset from ordinary time. -/
theorem clock_offset (hg : 0 < γ) (he : 0 < ε) :
    Tendsto (fun t => clock γ ε t - t) atTop (𝓝 (γ⁻¹ * log ε)) := by
  refine (((scale_ratio hg ε).log he.ne').const_mul γ⁻¹).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [clock,log_div (scale_pos hg he ht).ne' (exp_pos _).ne',log_exp,mul_sub,
    inv_mul_cancel_left₀ hg.ne']

private theorem exp_ratio (hg : 0 < γ) (he : 0 < ε) (k : ℝ) :
    Tendsto (fun t => exp (-k*clock γ ε t) / exp (-k*t)) atTop (𝓝 (ε ^ (-k/γ))) := by
  have h := (Real.continuous_exp.tendsto _).comp ((clock_offset hg he).const_mul (-k))
  rw [Real.rpow_def_of_pos he,show log ε * (-k/γ) = -k*(γ⁻¹*log ε) by ring]
  exact h.congr fun t => by rw [Function.comp_apply,mul_sub,exp_sub]

theorem path_scaled (hk : 0 < k) (hγ : k < γ) (he : 0 < ε) (α β : ℝ) :
    let v := path k γ α β ε
    let u := fun t => t * exp (-k*t)
    Tendsto (fun t => (v t 0 - 1)/u t) atTop (𝓝 0) ∧
    Tendsto (fun t => (v t 1 - 1)/u t) atTop (𝓝 (α*k*ε ^ (-k/γ))) ∧
    Tendsto (fun t => (v t 2 - 1)/u t) atTop (𝓝 0) := by
  intro v u
  have hg := hk.trans hγ
  have r := exp_ratio hg he k
  have c : Tendsto (fun t => clock γ ε t / t) atTop (𝓝 1) := by
    have d := ((clock_offset hg he).div_atTop tendsto_id).add_const 1
    rw [zero_add] at d
    refine d.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [id_eq]
    field_simp
    ring
  have b : Tendsto (fun t : ℝ => β/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨?_,?_,?_⟩
  · have a : Tendsto (fun t : ℝ => α/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := a.mul r
    rw [zero_mul] at h
    exact h.congr fun t => by
      change _ = (1 + α * exp (-k * clock γ ε t) - 1) / (t * exp (-k*t))
      rw [add_sub_cancel_left,div_mul_div_comm]
  · have h := (b.add (c.const_mul (α*k))).mul r
    rw [mul_one,zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    change _ = (1 + (β + α*k*clock γ ε t) * exp (-k * clock γ ε t) - 1) / (t * exp (-k*t))
    rw [add_sub_cancel_left]
    field_simp
  · have h := (((decay (sub_pos.mpr hγ)).const_mul (ε-1)).div
      (scale_ratio hg ε) he.ne').div_atTop tendsto_id
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    change _ = (ε * exp (γ*t) / scale γ ε t - 1) / (t * exp (-k*t))
    simp only [Pi.div_apply,id_eq]
    rw [show -(γ-k)*t = -(γ*t) - (-k*t) by ring,exp_sub,exp_neg]
    have p := scale_pos hg he ht.le
    field_simp
    unfold scale
    ring

end SpatialRDAttractor.Cycle
