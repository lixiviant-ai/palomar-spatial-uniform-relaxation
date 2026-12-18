module

public import SpatialRelaxation.HeatCosineBase
public import SpatialRelaxation.HeatSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace SpatialRDAttractor.Cycle

noncomputable section

/-- Nonconstant Neumann mode, including its Fourier coefficient. -/
def heatMode (L l : ℝ) (c : ℝ → ℝ) (t x : ℝ) (n : ℕ) :=
  2 * cosineCoeff L c n * heatTerm l t n * mode L n x

/-- Reflecting heat evolution on [0,L], with l = D(π/L)². -/
def cosineHeat (L l : ℝ) (c : ℝ → ℝ) (t x : ℝ) :=
  cosineCoeff L c 0 + ∑' n : ℕ, heatMode L l c t x (n+1)

/-- Upper envelope of the linearly amplified Neumann evolution. -/
def heatEnvelope (l g ε t : ℝ) := ε * exp (g*t) * (1+2*heatSum l t)

variable {L l t ε : ℝ} {c : ℝ → ℝ}

theorem heatMode_abs (hL : 0 < L) (ic : IntegrableOn c (Ioc 0 L))
    (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) (mean : cosineCoeff L c 0 = ε)
    (l t x : ℝ) (n : ℕ) :
    ‖heatMode L l c t x n‖ ≤ (2*ε) * heatTerm l t n := by
  have b := (cosineCoeff_bound hL ic nc n).trans_eq mean
  have p := heatTerm_pos l t n
  rw [heatMode,Real.norm_eq_abs,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (mode_le _ _ _)).trans ?_
  rw [abs_mul,abs_of_pos p,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) p.le

theorem cosineHeat_error (hL : 0 < L) (ic : IntegrableOn c (Ioc 0 L))
    (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) (mean : cosineCoeff L c 0 = ε)
    (hs : Summable (fun n : ℕ => heatTerm l t (n+1))) (x : ℝ) :
    |cosineHeat L l c t x - ε| ≤ (2*ε) * heatSum l t := by
  have maj := hs.mul_left (2*ε)
  have h (n : ℕ) := heatMode_abs hL ic nc mean l t x (n+1)
  have sum := Summable.of_norm_bounded maj h
  rw [cosineHeat,mean,add_sub_cancel_left,← Real.norm_eq_abs,heatSum,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm sum.norm).trans (sum.norm.tsum_le_tsum h maj)

end
end SpatialRDAttractor.Cycle
