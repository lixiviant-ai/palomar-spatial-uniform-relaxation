module

public import SpatialRelaxation.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Real Set Filter Topology

namespace SpatialRDAttractor.Entry

noncomputable section

/-- The entropy remainder in the dimensionless square-root variable. -/
private def excess (x : ℝ) := x^2*(2*log x) - x^2 + 1 - 2*(x-1)^2

private theorem excess_deriv {x : ℝ} (h : 0 < x) :
    HasDerivAt excess (4*(x*log x-x+1)) x := by
  have a := (hasDerivAt_id' x).fun_pow 2
  have b := ((hasDerivAt_id' x).sub_const 1).fun_pow 2
  have d := (((a.fun_mul ((hasDerivAt_log h.ne').const_mul 2)).sub a).add_const 1).sub
    (b.const_mul 2)
  convert d using 1
  · rfl
  norm_num
  field_simp
  ring

private theorem excess_low {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : excess x ≤ 0 := by
  rcases hx.eq_or_lt with z|p
  · subst x
    norm_num [excess]
  have m : MonotoneOn excess (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun y hy => (excess_deriv hy).continuousAt.continuousWithinAt
    · exact fun y hy => (excess_deriv (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have t : 0 < y := interior_subset hy
    rw [(excess_deriv t).deriv]
    have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos t) t.le
    rw [mul_sub,mul_inv_cancel₀ t.ne'] at b
    linarith
  simpa [excess] using m p (show (1:ℝ) ∈ Ioi 0 from one_pos) h

private theorem excess_high {x : ℝ} (h : 1 ≤ x) : excess x ≤ 4/3*(x-1)^3 := by
  let F := fun t => excess t - 4/3*(t-1)^3
  have d (y) (p : 0 < y) : HasDerivAt F (4*(y*log y-y+1) - 4*(y-1)^2) y := by
    convert (excess_deriv p).sub ((((hasDerivAt_id' y).sub_const 1).fun_pow 3).const_mul (4/3)) using 1
    norm_num
    ring
  have m : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun y hy => (d y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have t : 0 < y := interior_subset hy
    rw [(d y t).deriv]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos t) t.le]
  have a := m (show (1:ℝ) ∈ Ioi 0 from one_pos) (one_pos.trans_le h) h
  rw [show F 1 = 0 by simp [F,excess]] at a
  exact sub_nonpos.mp a

private theorem excess_power {η : ℝ} (hp : 0 < η) (hu : η ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    excess x ≤ (4/3 + 2*2^((2:ℝ)+η)/η) * |x-1|^((2:ℝ)+η) := by
  rcases le_total x 1 with h|h
  · exact (excess_low hx h).trans (by positivity)
  have a := sub_nonneg.mpr h
  rw [abs_of_nonneg a,add_mul]
  rcases le_total x 2 with t|t
  · have p := rpow_le_rpow_of_exponent_ge' a (by linarith)
      (by positivity : 0 ≤ (2:ℝ)+η) (show (2:ℝ)+η ≤ (3:ℕ) by norm_num; linarith)
    rw [Real.rpow_natCast] at p
    exact (excess_high h).trans ((mul_le_mul_of_nonneg_left p (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity)))
  have b := log_le_rpow_div hx hp
  have xp := one_pos.trans_le h
  calc
    _ ≤ x^2*(2*(x^η/η)) := by
      unfold excess
      linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg x),one_le_pow₀ h (n := 2),sq_nonneg (x-1)]
    _ = 2/η*x^((2:ℝ)+η) := by rw [rpow_add xp,rpow_two]; ring
    _ ≤ 2/η*(2*(x-1))^((2:ℝ)+η) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hx (by linarith) (by positivity)) (by positivity)
    _ = 2*2^((2:ℝ)+η)/η*(x-1)^((2:ℝ)+η) := by
      rw [Real.mul_rpow (by norm_num) a]
      ring
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The exact quadratic coefficient holds on the entire nonnegative
half-line with a higher-power error. The low side needs no remainder. -/
theorem rel_quadratic_upper {q η : ℝ} (hq : 0 < q) (hp : 0 < η) (hu : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
      rel q u ≤ 2*(√u-√q)^2 + C*|√u-√q|^((2:ℝ)+η) := by
  let A : ℝ := 4/3 + 2*2^((2:ℝ)+η)/η
  refine ⟨q*A/(√q)^((2:ℝ)+η),by unfold A; positivity,?_⟩
  intro u nu
  have rq := sqrt_pos.mpr hq
  let x := √u / √q
  have eq : x^2 = u/q := by unfold x; rw [div_pow,sq_sqrt nu,sq_sqrt hq.le]
  have sub : x-1 = (√u-√q)/√q := by unfold x; rw [sub_div,div_self rq.ne']
  have logeq : log (u/q) = 2*log x := by rw [← eq,log_pow]; norm_num
  have norm : rel q u - 2*(√u-√q)^2 = q*excess x := by
    unfold rel excess
    rw [logeq,eq,sub,div_pow,sq_sqrt hq.le]
    field_simp
  rw [← sub_le_iff_le_add',norm]
  have d : q*excess x ≤ q*(A*|x-1|^((2:ℝ)+η)) :=
    mul_le_mul_of_nonneg_left (excess_power hp hu (div_nonneg (sqrt_nonneg _) rq.le)) hq.le
  rw [sub,abs_div,abs_of_pos rq,Real.div_rpow (abs_nonneg _) rq.le] at d
  exact d.trans_eq (by ring)

end

end SpatialRDAttractor.Entry
