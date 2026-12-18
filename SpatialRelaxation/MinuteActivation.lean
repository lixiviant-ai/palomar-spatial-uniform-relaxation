module

public import SpatialRelaxation.HeatSeriesMono
public import SpatialRelaxation.HeatActivation
public import SpatialRelaxation.MinuteModes
public import SpatialRelaxation.MinuteDecay

@[expose] public section

open Real Set
namespace SpatialRDAttractor.Cycle

theorem minute_heat_sum :
    heatSum 0.000548 3450 < 0.151500862 := by
  refine (heatSum_tail (by norm_num : (0:ℝ) < 0.000548)
    (by norm_num : (0:ℝ) < 3450) 8).trans_lt ?_
  have a : exp (-0.000548 * (((8:ℕ):ℝ)+1)^2 * 3450) ≤ 0.0000000001 := by
    rw [show (((8:ℕ):ℝ)+1)^2 = ((81:ℕ):ℝ) by norm_num]
    exact (minute_heat_power 81).trans (by norm_num)
  have b : exp (-0.000548 * (2*((8:ℕ):ℝ)+3) * 3450) ≤ 0.5 := by
    rw [show 2*((8:ℕ):ℝ)+3 = ((19:ℕ):ℝ) by norm_num]
    exact (minute_heat_power 19).trans (by norm_num)
  refine (add_le_add minute_eight_heat.le
    (div_le_div₀ (by norm_num) a (by norm_num) (sub_le_sub_left b (1:ℝ)))).trans_lt ?_
  norm_num

theorem minute_conv_sum :
    convSum 0.000548 0.005 3450 < 34.098304 := by
  refine (convSum_tail (by norm_num : (0:ℝ) < 0.000548)
    (by norm_num : (0:ℝ) < 0.005) (by norm_num : (0:ℝ) ≤ 3450)
    (by decide : 0 < (8:ℕ)) (by norm_num)).trans_lt ?_
  refine (add_le_add minute_eight_conv.le
    (div_le_div_of_nonneg_right minute_growth.2 (by norm_num))).trans_lt ?_
  norm_num

/-- All frequencies above the rational floor work. The separate
numerator and denominator bounds leave a margin above one half. -/
theorem minute_activation {l : ℝ} (hl : 0.000548 ≤ l) :
    0.69699827 < 1 - 2*heatSum l 3450 ∧
    activationDenom l 0.005 0.000001 3450 < 1.373225 ∧
    0.50756 < activationLower l 0.005 0.000001 3450 := by
  have h := (heatSum_mono (by norm_num) hl (by norm_num : (0:ℝ) < 3450)).trans_lt minute_heat_sum
  have c := (convSum_mono (by norm_num) hl (by norm_num : (0:ℝ) < 0.005)
    (by norm_num : (0:ℝ) < 3450)).trans_lt minute_conv_sum
  have num : 0.69699827 < 1 - 2*heatSum l 3450 := by linarith only [h]
  have den : activationDenom l 0.005 0.000001 3450 < 1.373225 := by
    unfold activationDenom
    rw [show (0.000001:ℝ)⁻¹ = 1000000 by norm_num]
    linarith only [c,minute_growth.2]
  refine ⟨num,den,?_⟩
  unfold activationLower
  apply (lt_div_iff₀ (activationDenom_pos _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num))).mpr
  exact lt_of_lt_of_le (by linarith only [num,den]) (le_max_left _ _)

theorem minute_half :
    1/2 < activationLower (0.0000000005 * (π/0.003)^2) 0.005 0.000001 3450 :=
  lt_trans (by norm_num : (1:ℝ)/2 < 0.50756) (minute_activation minute_frequency.le).2.2

end SpatialRDAttractor.Cycle

