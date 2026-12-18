module

public import SpatialRelaxation.HeatSeries

@[expose] public section

open Real
namespace SpatialRDAttractor.Cycle

noncomputable def activationDenom (l g ε t : ℝ) :=
  1 + (ε⁻¹-1)*exp (-g*t) + 2*g*convSum l g t

noncomputable def activationLower (l g ε t : ℝ) :=
  max (1-2*heatSum l t) 0 / activationDenom l g ε t

theorem activationDenom_pos (l : ℝ) {g ε t : ℝ} (hg : 0 < g) (he : 0 < ε)
    (hu : ε ≤ 1) (ht : 0 ≤ t) : 0 < activationDenom l g ε t := by
  have a : 0 ≤ ε⁻¹-1 := sub_nonneg.mpr (one_le_inv₀ he |>.mpr hu)
  have b := convSum_nonneg l g ht
  unfold activationDenom
  positivity

end SpatialRDAttractor.Cycle

