module

public import SpatialRelaxation.NeumannNashForm
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

/-- The Nash scale t/(B m) makes the gradient dominate both the
reaction and the derivative of the time weight above the indicated
moment threshold. The constants are independent of the power m. -/
theorem moser_scale (n : ℕ) {A C D : ℝ} (ap : 0 < A) (cp : 0 < C) (dp : 0 < D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m : ℕ), 0 < m → ∀ (t X Y V G : ℝ), 0 < t → t ≤ 1 →
      0 ≤ Y → 0 ≤ G → V ≤ C*m*Y-D*G →
      (∀ s : ℝ, 0 < s → s ≤ 1/2 → Y ≤ A*(s^2*G+((s^n)⁻¹)^2*X^2)) →
      K*(m:ℝ)^(2*n)*X^2 < t^(2*n)*Y →
      t*V+((2*n*(2*m-1) : ℕ):ℝ)*Y ≤ 0 := by
  let R := C+4*n
  have rp : 0 < R := by unfold R; positivity
  let B := 2+√(2*A*R/D)
  have bl : 2 ≤ B := le_add_of_nonneg_right (sqrt_nonneg _)
  have bp : 0 < B := by linarith
  have big : 2*A*R ≤ D*B^2 := by
    rw [mul_comm D,← div_le_iff₀ dp]
    rw [← sq_sqrt (show 0 ≤ 2*A*R/D by positivity)]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)) _
  let K := 1+2*A*B^(2*n)
  refine ⟨K,le_add_of_nonneg_right (by positivity),?_⟩
  intro m mp t X Y V G tp tu yn gn diff nash large
  have ml : 1 ≤ (m:ℝ) := by exact_mod_cast mp
  have pm : 0 < (m:ℝ) := by positivity
  let s := t/(B*m)
  have sp : 0 < s := by unfold s; positivity
  have su : s ≤ 1/2 := by
    unfold s
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [tu,bl,le_mul_of_one_le_right bp.le ml]
  have cost : 2*A*((s^n)⁻¹)^2*X^2 ≤ Y := by
    have eq : ((s^n)⁻¹)^2 = B^(2*n)*(m:ℝ)^(2*n)/t^(2*n) := by
      unfold s
      rw [← inv_pow,← pow_mul,Nat.mul_comm n 2,inv_div,div_pow,mul_pow]
    rw [eq]
    apply le_of_mul_le_mul_left _ (show 0 < t^(2*n) by positivity)
    refine le_trans (b := 2*A*B^(2*n)*(m:ℝ)^(2*n)*X^2) ?_ ?_
    · exact le_of_eq (by field_simp)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (by positivity)) (sq_nonneg X)).trans large.le
  have g : Y ≤ 2*A*s^2*G := by linarith only [cost,nash s sp su]
  have absorb : R*m*(2*A*s^2) ≤ t*D := by
    unfold s
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right big tp.le,
      mul_le_mul_of_nonneg_left (tu.trans ml) (show 0 ≤ D*B^2 by positivity)]
  have weight : ((2*n*(2*m-1) : ℕ):ℝ) ≤ 4*n*(m:ℝ) := by
    have a : 2*n*(2*m-1) ≤ 4*n*m := by
      exact (Nat.mul_le_mul_left _ (Nat.sub_le (2*m) 1)).trans_eq (by ring)
    exact_mod_cast a
  have a : R*m*Y ≤ t*D*G := (mul_le_mul_of_nonneg_left g (show 0 ≤ R*m by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right absorb gn)
  unfold R at a
  linarith only [a,mul_le_mul_of_nonneg_left diff tp.le,
    mul_le_mul_of_nonneg_right weight yn,
    mul_le_mul_of_nonneg_right tu (show 0 ≤ C*m*Y by positivity)]

end SpatialRDAttractor.Entry

