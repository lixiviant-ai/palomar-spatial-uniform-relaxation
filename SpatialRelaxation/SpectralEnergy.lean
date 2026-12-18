module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SpatialRDAttractor.Bootstrap

/-- The weighted eigenfunction test. Here X is the integral of ζ²|∇φ|²,
P is the integral of |∇ζ|², Z is the integral of ζ², L bounds |φ|,
and the crossed term T is controlled by Cauchy–Schwarz. -/
theorem eigenfunction_weight {X P Z L μ T : ℝ}
    (h : X ≤ μ * L^2 * Z + 2*T) (hcs : T^2 ≤ X * (L^2 * P))
    (hX : 0 ≤ X) (hP : 0 ≤ P) :
    X ≤ 2 * μ * L^2 * Z + 4 * L^2 * P := by
  have h₁ : 4*T ≤ X + 4*(L^2*P) := by
    by_contra! hn
    have h₂ : 0 ≤ X + 4 * (L^2*P) := by positivity
    have h₃ := mul_self_lt_mul_self h₂ hn
    nlinarith only [h₃, hcs, sq_nonneg (X - 4 * (L^2 * P))]
  linarith only [h₁, h]

/-- The discrepancy is linear in entropy plus gradient dissipation, even
when the eigenfunction gradient is not essentially bounded. -/
theorem discrepancy_cost {E F T : ℝ} (he : 0 ≤ E) (hf : 0 ≤ F)
    (h : T^2 ≤ F * (E + F)) : T ≤ E + F := by
  by_contra! hn
  have h₂ := mul_self_lt_mul_self (add_nonneg he hf) hn
  nlinarith only [h, h₂, mul_nonneg he (add_nonneg he hf)]

/-- Estimate (5.9) on the low-dissipation branch. U,V,W are the squared
norms of the retained, omitted nonconstant and omitted constant parts of
the square-root displacement. The errors are supplied separately. -/
theorem high_low_branch {r D E Y B U V W B₀ e₁ e₂ e₃ e₄ e₅ : ℝ}
    (hr : 0 ≤ r) (he : E ≤ 2*(U+V+W) + e₁)
    (hd : 4*r*V - B₀ ≤ D + e₂)
    (hy : 4*U ≤ Y^2 + e₃) (hb : B₀ ≤ B + e₄) (hw : W ≤ e₅) :
    2*r*(E-Y^2/2) - B - (2*r*e₁ + e₂ + r*e₃ + e₄ + 4*r*e₅) ≤ D := by
  linarith only [mul_le_mul_of_nonneg_left he hr, hd,
    mul_le_mul_of_nonneg_left hy hr, hb, mul_le_mul_of_nonneg_left hw hr]

/-- Large dissipation dominates the projection estimate directly, using
−YᵀBY ≤ K|Y|² and the entropy control of |Y|². -/
theorem high_large_branch {r D E Y B K L err : ℝ}
    (hr : 0 ≤ r) (hk : 0 ≤ K) (he : 0 ≤ err)
    (hd : (2*r+K*L)*E ≤ D) (hy : Y^2 ≤ L*E) (hb : -B ≤ K*Y^2) :
    2*r*(E-Y^2/2) - B - err ≤ D := by
  linarith only [he, hd, hb, mul_le_mul_of_nonneg_left hy hk, mul_nonneg hr (sq_nonneg Y)]

/-- Absorb a small higher-order entropy remainder in the gap r − r′.
The entropy derivative can be negative, and H is not assumed nonnegative. -/
theorem absorb_gap {r r' D E E' Y B K err : ℝ}
    (hd : 2*r*(E-Y^2/2) - B - err ≤ D) (he : E' + D ≤ 0)
    (hb : B ≤ K * Y^2) (hs : err ≤ 2*(r-r')*E) :
    E' + 2*r'*E ≤ (r+K)*Y^2 := by
  linarith only [hd, he, hb, hs]

/-- Subtracting the derivative of |Y|²/2 cancels the possibly nonsymmetric
matrix pairing B. T denotes Y·e. -/
theorem high_cancellation {r D E' B H H' T err : ℝ}
    (hd : 2*r*H - B - err ≤ D) (he : E' + D ≤ 0)
    (hy : H' = E' - (B+T)) :
    H' + 2*r*H ≤ err + |T| := by
  linarith only [hd, he, hy, neg_le_abs T]

/-- Two-sided error in the quadratic entropy profile from the one-sided
estimate and nonnegativity of the relative entropy. -/
theorem entropy_profile {E Y A R H err tail : ℝ} (hh : H = E - Y^2/2)
    (hr : 0 ≤ R) (he : |R-H| ≤ err) (ht : H ≤ tail)
    (ha : |Y^2-A^2| ≤ tail) :
    |E - A^2/2| ≤ err + 3*tail/2 := by
  have hl := (abs_le.mp he).2
  have h₁ := (abs_le.mp ha).1
  have h₂ := (abs_le.mp ha).2
  have hc := (abs_nonneg _).trans he
  rw [abs_le]
  constructor <;> linarith

end SpatialRDAttractor.Bootstrap

