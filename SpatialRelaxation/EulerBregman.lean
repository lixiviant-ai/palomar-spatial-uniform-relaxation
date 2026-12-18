module

public import SpatialRelaxation.EulerGap

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

/-- The floor-one entropy increment is bounded by the full Bregman gap
of the shifted entropy. This keeps control of large upward jumps. -/
theorem euler_bregman {x y δ q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (dp : 0 < δ) (du : δ ≤ 1) (qp : 0 < q) :
    rel q (y+δ) + rel (y+1) (x+1) + x*log ((y+δ)/q) ≤
      rel q (x+δ) + y*log ((y+δ)/q) := by
  have xp := add_pos_of_nonneg_of_pos hx dp
  have yp := add_pos_of_nonneg_of_pos hy dp
  have x1 := add_pos_of_nonneg_of_pos hx one_pos
  have y1 := add_pos_of_nonneg_of_pos hy one_pos
  let a := log ((x+1)/(y+1))
  have gap := rel_dual xp.le yp a
  have extra := mul_le_mul_of_nonneg_left (add_one_le_exp a) (sub_nonneg.mpr du)
  have eq : (y+1)*exp a = x+1 := by
    unfold a
    rw [exp_log (div_pos x1 y1),mul_div_cancel₀ _ y1.ne']
  have bound : rel (y+1) (x+1) ≤ rel (y+δ) (x+δ) := by
    change (x+1)*a - (x+1) + (y+1) ≤ _
    linarith only [gap,extra,eq]
  unfold rel at bound ⊢
  rw [log_div xp.ne' yp.ne'] at bound
  rw [log_div xp.ne' qp.ne',log_div yp.ne' qp.ne']
  linarith only [bound]

end SpatialRDAttractor.Entry
