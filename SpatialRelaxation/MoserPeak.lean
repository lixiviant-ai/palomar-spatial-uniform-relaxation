module

public import SpatialRelaxation.TimeLaw
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- The time weight erases the initial value. On the component following
the last sublevel time the weighted quantity can only decrease. -/
theorem moser_peak {y : ℝ → ℝ} {m : ℕ} {D : ℝ}
    (ac : AbsolutelyContinuousOnInterval y 0 1) (mp : 0 < m) (dn : 0 ≤ D)
    (step : ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 → D < t^m*y t →
      t*deriv y t + (m:ℝ)*y t ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, t^m*y t ≤ D := by
  let w := fun t : ℝ => t^m
  let f := w*y
  have cw : ContDiffOn ℝ 1 w (uIcc 0 1) := contDiffOn_id.pow _
  have af : AbsolutelyContinuousOnInterval f 0 1 :=
    cw.absolutelyContinuousOnInterval.mul ac
  let g := fun t : ℝ => f (max 0 (min t 1))
  have cg : Continuous g := by
    have c := af.continuousOn
    rw [uIcc_of_le zero_le_one] at c
    exact c.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun t => ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩)
  have geq (s) (hs : s ∈ Icc (0:ℝ) 1) : g s = f s := by
    unfold g
    rw [min_eq_left hs.2,max_eq_right hs.1]
  intro t ht
  let A := Icc 0 t ∩ {s | g s ≤ D}
  have k : IsCompact A := isCompact_Icc.inter_right (isClosed_le cg continuous_const)
  have init : g 0 ≤ D := by
    rw [geq _ ⟨le_rfl,zero_le_one⟩]
    simpa [f,w,zero_pow mp.ne'] using dn
  obtain ⟨s,hs,last⟩ := k.exists_isMaxOn ⟨0,⟨le_rfl,ht.1⟩,init⟩ continuousOn_id
  have st := hs.1.2
  have hs0 := hs.1.1
  have low : f s ≤ D := by
    rw [← geq s ⟨hs0,st.trans ht.2⟩]
    exact hs.2
  have sub : Icc s t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs0 ht.2
  have loc := af.mono (c := s) (d := t) (by
    rw [uIcc_of_le st,uIcc_of_le zero_le_one]
    exact sub)
  change f t ≤ D
  refine le_trans (sub_nonpos.mp ?_) low
  rw [← loc.integral_deriv_eq_sub,intervalIntegral.integral_of_le st]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae step,
    ae_restrict_of_ae ac.ae_differentiableAt] with r hr h dr
  have rr := sub (Ioc_subset_Icc_self hr)
  have pr := hs0.trans_lt hr.1
  have high : D < f r := by
    by_contra! bad
    have ar : r ∈ A := ⟨⟨pr.le,hr.2⟩,show g r ≤ D by rw [geq r rr]; exact bad⟩
    exact hr.1.not_ge (last ar)
  rw [uIcc_of_le zero_le_one] at dr
  have neg := h ⟨pr,rr.2⟩ high
  have dw : HasDerivAt w ((m:ℝ)*r^(m-1)) r := by
    simpa only [w,mul_one] using (hasDerivAt_id' r).fun_pow m
  unfold f
  rw [(dw.mul (dr rr).hasDerivAt).deriv]
  have eq : w r = r^(m-1)*r := by
    unfold w
    rw [← pow_succ,Nat.sub_add_cancel mp]
  rw [eq,Pi.zero_apply]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg pr.le (m-1)) neg]

end SpatialRDAttractor.Entry

