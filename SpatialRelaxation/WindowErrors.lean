module

public import SpatialRelaxation.PresenceGradLimit
public import SpatialRelaxation.PresenceCorrected

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

namespace PresenceFamily
variable (w : PresenceFamily N n hi i)

/-- The loss of the logarithmic test over any interval of length at most
T, with an integrated squared root-gradient budget of F. -/
noncomputable def driftCost (lo T F : ℝ) (j : ℕ) :=
  |w.allowance j| * T + |w.multiplier lo j| * F

noncomputable def shellCost (j : ℕ) :=
  w.C * (log (w.H j) / w.H j)

noncomputable def gradScale (lo : ℝ) (j : ℕ) :=
  4 / (lo * logLevel (w.K j) (w.δ j))

noncomputable def gradientCost (lo T F : ℝ) (j : ℕ) :=
  2 * (|w.shellCost j| * F) + w.gradScale lo j * (1 + w.driftCost lo T F j)

theorem driftCost_limit (lo T F : ℝ) :
    Tendsto (w.driftCost lo T F) atTop (𝓝 0) := by
  obtain ⟨ha,hb⟩ := presence_coefficients (L := fun j => logLevel (w.K j) (w.δ j))
    w.top w.D lo hi w.C n w.mpos w.cost
  simpa only [driftCost,allowance,multiplier,abs_zero,zero_mul,add_zero] using!
    (ha.abs.mul_const T).add (hb.abs.mul_const F)

theorem gradientCost_limit (hl : 0 < lo) (T F : ℝ) :
    Tendsto (w.gradientCost lo T F) atTop (𝓝 0) := by
  have c : Tendsto w.shellCost atTop (𝓝 0) := by
    have h : Tendsto (fun j => log (w.H j) / w.H j) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w.top
    simpa only [shellCost,mul_zero] using! h.const_mul w.C
  have d : Tendsto (w.gradScale lo) atTop (𝓝 0) :=
    (w.level_top.const_mul_atTop hl).const_div_atTop 4
  simpa only [gradientCost,abs_zero,zero_mul,mul_zero,add_zero] using!
    ((c.abs.mul_const F).const_mul 2).add (d.mul ((w.driftCost_limit lo T F).const_add 1))

/-- A uniform ceiling for the integrated corrected rate and the resulting
spatial gradient majorant. No rate coefficient is required to be positive. -/
theorem window_costs {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {T F a b : ℝ} (hl : 0 < lo) (j : ℕ) {r e : Y → ℝ}
    (hr : Integrable r ν) (he : Integrable e ν) (hne : ∀ᵐ y ∂ν, 0 ≤ e y)
    (len : ν.real univ ≤ T) (energy : (∫ y, e y ∂ν) ≤ F)
    (ha : 0 ≤ a) (hb : b ≤ 1) (eq : b = a + ∫ y, r y ∂ν)
    (pos : ∀ᵐ y ∂ν, 0 ≤ r y + w.allowance j + w.multiplier lo j * e y) :
    let R := fun y => r y + w.allowance j + w.multiplier lo j * e y
    let G := fun y => 2 * (w.shellCost j * e y) + w.gradScale lo j * R y
    a - w.driftCost lo T F j ≤ b ∧ Integrable R ν ∧
    (∫ y, R y ∂ν) ≤ 1 + w.driftCost lo T F j ∧ Integrable G ν ∧
    (∫ y, G y ∂ν) ≤ w.gradientCost lo T F j := by
  intro R G
  have ir : Integrable (fun y => r y + w.allowance j) ν := hr.add (integrable_const (w.allowance j))
  have iR : Integrable R ν := ir.add (he.const_mul _)
  have re : (∫ y, R y ∂ν) = (∫ y, r y ∂ν) + ν.real univ * w.allowance j +
      w.multiplier lo j * (∫ y, e y ∂ν) := by
    unfold R
    rw [integral_add ir (he.const_mul _),integral_add hr (integrable_const _),
      integral_const, smul_eq_mul,integral_const_mul]
  have t := mul_le_mul (le_abs_self (w.allowance j)) len measureReal_nonneg (abs_nonneg _)
  have u (x : ℝ) := mul_le_mul (le_abs_self x) energy (integral_nonneg_of_ae hne) (abs_nonneg _)
  have upper : (∫ y, R y ∂ν) ≤ b - a + w.driftCost lo T F j := by
    unfold driftCost
    linarith only [re,eq,t,u (w.multiplier lo j)]
  have bR : (∫ y, R y ∂ν) ≤ 1 + w.driftCost lo T F j := by linarith
  have nn : 0 ≤ ∫ y, R y ∂ν := integral_nonneg_of_ae pos
  have ig := (he.const_mul (w.shellCost j)).const_mul 2
  refine ⟨by linarith,iR,bR,ig.add (iR.const_mul _),?_⟩
  have hd : 0 ≤ w.gradScale lo j := div_nonneg (by norm_num)
    (mul_pos hl (logLevel_pos (w.kpos j) (w.d j))).le
  unfold G gradientCost
  rw [integral_add ig (iR.const_mul _)]
  simp only [integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (u _) (by norm_num))
    (mul_le_mul_of_nonneg_left bR hd)

end PresenceFamily
end SpatialRDAttractor.Entry

