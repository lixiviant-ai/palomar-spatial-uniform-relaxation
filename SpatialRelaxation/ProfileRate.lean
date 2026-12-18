module

public import SpatialRelaxation.ProfileDual

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

/-- Balance the dual test against both the signed remainder and the
cubic cost, with one threshold independent of the tested profile. -/
theorem profile_rate {γ C K A R β σ : ℝ}
    (bp : 0 < β) (bs : β < σ) (sg : 2*σ < γ) (sb : 2*σ < 3*β)
    (cp : 0 < C) (kp : 0 < K) (ap : 0 < A) (rp : 0 < R) :
    ∃ T D : ℝ, 0 < T ∧ 0 < D ∧ ∀ t ≥ T,
      let a := exp (-σ*t)
      let h := (1+√A)*exp (-β*t)
      A*exp (-(2*β)*t) ≤ h^2 ∧ a ≤ h ∧ C*h ≤ 1 ∧
      ∀ X Z : ℝ, 0 ≤ X → a*X ≤ Z + K*(a^2+h^3) → Z ≤ R*exp (-γ*t) →
        X ≤ D*a ∧ |Z| ≤ D*a^2 := by
  let F := 1+√A
  have fp : 0 < F := by unfold F; positivity
  have tp : 0 < C*F/β := by positivity
  refine ⟨C*F/β,R+K*(1+F^3),tp,by positivity,?_⟩
  intro t ht
  have tn := (tp.trans_le ht).le
  let a := exp (-σ*t)
  let h := F*exp (-β*t)
  have pa : 0 < a := exp_pos _
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    rw [mul_assoc (2 : ℝ) β t]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_sqrt ap.le,sqrt_nonneg A]) (exp_pos _).le
  · refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg bs.le) tn)).trans ?_
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith [sqrt_nonneg A])
  · rw [← mul_assoc,neg_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact le_trans ((div_le_iff₀ bp).mp ht) (by linarith [Real.add_one_le_exp (β*t)])
  intro X Z xn lower upper
  have g : exp (-γ*t) ≤ a^2 := by
    unfold a
    rw [← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right sg.le tn]
  have cubic : h^3 ≤ F^3*a^2 := by
    unfold h a
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right sb.le tn]
  have u := upper.trans (mul_le_mul_of_nonneg_left g rp.le)
  have c := mul_le_mul_of_nonneg_left cubic kp.le
  change a*X ≤ Z + K*(a^2+h^3) at lower
  constructor
  · apply le_of_mul_le_mul_left _ pa
    change a*X ≤ a*((R+K*(1+F^3))*a)
    linarith only [lower,u,c]
  change |Z| ≤ (R+K*(1+F^3))*a^2
  have p : 0 ≤ K*(1+F^3)*a^2 := by positivity
  refine abs_le.mpr ⟨?_,by linarith only [u,p]⟩
  linarith only [mul_nonneg pa.le xn,lower,c,mul_nonneg rp.le (sq_nonneg a)]

end SpatialRDAttractor.Entry

