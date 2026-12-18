module

public import SpatialRelaxation.HeatCompareLogistic

/-! The pointwise logistic evolution of a heat profile is a supersolution. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

noncomputable def logisticMap (γ t y : ℝ) := exp (γ*t)*y / (1+(exp (γ*t)-1)*y)

namespace Logistic

variable {L D K t : ℝ} {u ut ux uxx v vt vx vxx : ℝ → ℝ → ℝ}

variable {γ y : ℝ}

noncomputable def denom (γ t y : ℝ) := 1+(exp (γ*t)-1)*y
noncomputable def time (γ t y p : ℝ) :=
  exp (γ*t)*(γ*y*(1-y)+p)/(denom γ t y)^2
noncomputable def grad (γ t y p : ℝ) := exp (γ*t)*p/(denom γ t y)^2
noncomputable def lap (γ t y p q : ℝ) :=
  exp (γ*t)*q/(denom γ t y)^2 - 2*exp (γ*t)*(exp (γ*t)-1)*p^2/(denom γ t y)^3

theorem denom_ge (hg : 0 < γ) (ht : 0 < t) (hy : 0 ≤ y) :
    1 ≤ denom γ t y :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (mul_pos hg ht).le)) hy)

theorem denom_pos (hg : 0 < γ) (ht : 0 < t) (hy : 0 ≤ y) :
    0 < denom γ t y := lt_of_lt_of_le one_pos (denom_ge hg ht hy)

theorem time_deriv {f : ℝ → ℝ} {p : ℝ} (d : HasDerivAt f p t)
    (hp : 0 < denom γ t (f t)) :
    HasDerivAt (fun r => logisticMap γ r (f r)) (time γ t (f t) p) t := by
  have e := ((hasDerivAt_id' t).const_mul γ).exp
  have w := (((e.sub_const 1).fun_mul d).const_add 1)
  convert (e.fun_mul d).fun_div w hp.ne' using 1
  · rfl
  unfold time denom
  ring

theorem space_deriv {f : ℝ → ℝ} {x p : ℝ} (d : HasDerivAt f p x)
    (hp : 0 < denom γ t (f x)) :
    HasDerivAt (fun z => logisticMap γ t (f z)) (grad γ t (f x) p) x := by
  have w := (d.const_mul (exp (γ*t)-1)).const_add 1
  convert (d.const_mul (exp (γ*t))).fun_div w hp.ne' using 1
  · rfl
  unfold grad denom
  ring

theorem gradient_deriv {f g : ℝ → ℝ} {x q : ℝ} (d : HasDerivAt f (g x) x)
    (e : HasDerivAt g q x) (hp : 0 < denom γ t (f x)) :
    HasDerivAt (fun z => grad γ t (f z) (g z)) (lap γ t (f x) (g x) q) x := by
  have w := ((d.const_mul (exp (γ*t)-1)).const_add 1).fun_pow 2
  convert (e.const_mul (exp (γ*t))).fun_div w (pow_ne_zero 2 hp.ne') using 1
  · rfl
  unfold lap denom
  unfold denom at hp
  field_simp [hp.ne']
  ring

theorem classical (hg : 0 < γ) (h : Classical L u ut ux uxx)
    (nn : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 ≤ u t x) :
    Classical L (fun t x => logisticMap γ t (u t x))
      (fun t x => time γ t (u t x) (ut t x))
      (fun t x => grad γ t (u t x) (ux t x))
      (fun t x => lap γ t (u t x) (ux t x) (uxx t x)) := by
  have e : ContinuousOn (fun z : ℝ × ℝ => exp (γ*z.1)) (Ioi (0:ℝ) ×ˢ Icc 0 L) :=
    (show Continuous (fun z : ℝ × ℝ => exp (γ*z.1)) by fun_prop).continuousOn
  have w : ContinuousOn (fun z : ℝ × ℝ => denom γ z.1 (u z.1 z.2)) (Ioi (0:ℝ) ×ˢ Icc 0 L) :=
    continuousOn_const.add ((e.sub continuousOn_const).mul h.cu)
  have nz (z : ℝ × ℝ) (hz : z ∈ Ioi (0:ℝ) ×ˢ Icc 0 L) : denom γ z.1 (u z.1 z.2) ≠ 0 :=
    (denom_pos hg hz.1 (nn z.1 hz.1 z.2 hz.2)).ne'
  refine ⟨(e.mul h.cu).div w nz,
    (e.mul (((continuousOn_const.mul h.cu).mul
      (continuousOn_const.sub h.cu)).add h.ct)).div (w.pow 2) (fun z hz => pow_ne_zero _ (nz z hz)),
    (e.mul h.cx).div (w.pow 2) (fun z hz => pow_ne_zero _ (nz z hz)),
    ((e.mul h.cxx).div (w.pow 2) (fun z hz => pow_ne_zero _ (nz z hz))).sub
      ((((continuousOn_const.mul e).mul (e.sub continuousOn_const)).mul (h.cx.pow 2)).div
        (w.pow 3) (fun z hz => pow_ne_zero _ (nz z hz))),?_,?_,?_,?_⟩
  · exact fun t ht x hx => time_deriv (h.dt t ht x hx) (denom_pos hg ht (nn t ht x hx))
  · exact fun t ht x hx => space_deriv (h.dx t ht x hx) (denom_pos hg ht (nn t ht x hx))
  · exact fun t ht x hx => gradient_deriv (h.dx t ht x hx) (h.dxx t ht x hx)
      (denom_pos hg ht (nn t ht x hx))
  intro t ht
  simp [grad,(h.neumann t ht).1,(h.neumann t ht).2]

theorem residual (hg : 0 < γ) (ht : 0 < t) (hy : 0 ≤ y) (hd : 0 ≤ D) (p q : ℝ) :
    γ*logisticMap γ t y*(1-logisticMap γ t y) ≤
      time γ t y (D*q) - D*lap γ t y p q := by
  have hp := denom_pos hg ht hy
  have e : γ*logisticMap γ t y*(1-logisticMap γ t y) =
      exp (γ*t)*(γ*y*(1-y))/(denom γ t y)^2 := by
    change γ*(exp (γ*t)*y/denom γ t y)*(1-exp (γ*t)*y/denom γ t y) = _
    rw [one_sub_div hp.ne',← mul_div_assoc γ,div_mul_div_comm,← sq]
    congr 1
    unfold denom
    ring
  rw [e,time,lap]
  have z := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_pos hg ht).le)
  have n : 0 ≤ D*(2*exp (γ*t)*(exp (γ*t)-1)*p^2/(denom γ t y)^3) := by positivity
  simp only [div_eq_mul_inv] at n ⊢
  linarith only [n]

end Logistic
end SpatialRDAttractor.Cycle

