module

public import SpatialRelaxation.NeumannQuadratic

@[expose] public section

namespace SpatialRDAttractor.Entry

/-- An explicit entropy threshold absorbing the superlinear remainder
into any prescribed positive gap between the two rates. -/
theorem absorb_order {n : ℕ} {C r a : ℝ} (cp : 0 < C) (ar : a < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ H : ℝ, 0 ≤ H → H ≤ δ →
      C*H^rootOrder n ≤ 2*(r-a)*H := by
  let θ := 1/(2*((n:ℝ)+1))
  have tp : 0 < θ := by unfold θ; positivity
  have gap : 0 < 2*(r-a)/C := div_pos (mul_pos (by norm_num) (sub_pos.mpr ar)) cp
  refine ⟨min 1 ((2*(r-a)/C)^θ⁻¹),lt_min one_pos (Real.rpow_pos_of_pos gap _),min_le_left _ _,?_⟩
  intro H hp small
  have b := Real.rpow_le_rpow hp (small.trans (min_le_right _ _)) tp.le
  rw [Real.rpow_inv_rpow gap.le tp.ne',le_div_iff₀ cp] at b
  change C*H^((1:ℝ)+θ) ≤ _
  rw [Real.rpow_add_of_nonneg hp zero_le_one tp.le,Real.rpow_one,mul_comm H,
    ← mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_right b hp

end SpatialRDAttractor.Entry
