module

public import SpatialRelaxation.HeatCosineEnvelope
public import SpatialRelaxation.HeatActivation
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

variable {l L g t ε : ℝ} {c : ℝ → ℝ}

theorem heatTerm_anti (hl : 0 < l) {s t : ℝ} (hst : s ≤ t) (n : ℕ) :
    heatTerm l t n ≤ heatTerm l s n :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sq_nonneg _)))

theorem heatSum_continuousOn (hl : 0 < l) : ContinuousOn (heatSum l) (Ioi 0) := by
  intro t ht
  have p : 0 < t := ht
  have ce : ContinuousOn (heatSum l) (Ioi (t/2)) :=
    continuousOn_tsum (f := fun n x => heatTerm l x (n+1))
      (by intro n; unfold heatTerm; fun_prop) (heatTerm_summable hl (half_pos p))
      (by intro n x hx; rw [Real.norm_of_nonneg (heatTerm_pos _ _ _).le]
          exact heatTerm_anti hl (le_of_lt hx) _)
  exact (ce.continuousAt (Ioi_mem_nhds (half_lt_self p))).continuousWithinAt

theorem heatEnvelope_continuousOn (hl : 0 < l) (g ε : ℝ) :
    ContinuousOn (heatEnvelope l g ε) (Ioi 0) := by
  have := heatSum_continuousOn hl
  unfold heatEnvelope
  fun_prop

theorem heatEnvelope_normalize (hl : 0 < l) (hg : 0 < g) (ht : 0 < t) (he : 0 < ε) :
    1 + g*(∫ s in Ioc 0 t, heatEnvelope l g ε s) =
      ε * exp (g*t) * activationDenom l g ε t := by
  rw [heatEnvelope_integral hl hg ht,activationDenom,neg_mul,exp_neg]
  field_simp
  ring

theorem cosineHeat_upper (hL : 0 < L) (hl : 0 < l) (ic : IntegrableOn c (Ioc 0 L))
    (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) (mean : cosineCoeff L c 0 = ε)
    (ht : 0 < t) (g x : ℝ) :
    exp (g*t) * cosineHeat L l c t x ≤ heatEnvelope l g ε t := by
  have b := (abs_le.mp (cosineHeat_error hL ic nc mean (heatTerm_summable hl ht) x)).2
  unfold heatEnvelope
  rw [mul_comm ε, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith

theorem cosineHeat_lower (hL : 0 < L) (hl : 0 < l) (hg : 0 < g)
    (ic : IntegrableOn c (Ioc 0 L))
    (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) (mean : cosineCoeff L c 0 = ε)
    (he : 0 < ε) (hu : ε ≤ 1) (ht : 0 < t) (x : ℝ) (hp : 0 ≤ cosineHeat L l c t x) :
    activationLower l g ε t ≤ exp (g*t) * cosineHeat L l c t x /
      (1 + g*(∫ s in Ioc 0 t, heatEnvelope l g ε s)) := by
  have b := (abs_le.mp (cosineHeat_error hL ic nc mean (heatTerm_summable hl ht) x)).1
  rw [activationLower,heatEnvelope_normalize hl hg ht he,← div_div]
  apply div_le_div_of_nonneg_right _ (activationDenom_pos l hg he hu ht.le).le
  rw [le_div_iff₀ (by positivity),mul_comm ε,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [max_mul_of_nonneg _ _ he.le,zero_mul]
  exact max_le (by linarith) hp

end SpatialRDAttractor.Cycle
