module

public import SpatialRelaxation.TimeLaw

@[expose] public section
open MeasureTheory Set Real Filter
namespace SpatialRDAttractor.Entry

/-- Compare with an absolutely continuous lower envelope propagated backwards
from the final value. This allows downward jumps and signed energies. -/
theorem backward_compare {a t k A T : ℝ} {V g : ℝ → ℝ}
    (at' : a ≤ t)
    (iv : IntegrableOn V (Ioc a t)) (ig : IntegrableOn g (Ioc a t))
    (start : T + (∫ s in Ioc a t, V s) ≤ A)
    (tail : ∀ᵐ s ∂volume.restrict (Ioc a t),
      k*(T + ∫ v in Ioc s t, V v) ≤ V s + g s) :
    exp (k*t)*T ≤ exp (k*a)*A + ∫ s in Ioc a t, exp (k*s)*g s := by
  have v := (intervalIntegrable_iff_integrableOn_Ioc_of_le at').mpr iv
  have j := (intervalIntegrable_iff_integrableOn_Ioc_of_le at').mpr ig
  let F := fun s => T - ∫ u in t..s, V u
  let w := fun s => exp (k*s)
  have f (s) (hs : s ≤ t) : F s = T + ∫ u in Ioc s t, V u := by
    unfold F
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hs,sub_neg_eq_add]
  have ac : AbsolutelyContinuousOnInterval F a t := by
    have c : ContDiffOn ℝ 1 (fun _ : ℝ => T) (uIcc a t) := contDiffOn_const
    exact c.absolutelyContinuousOnInterval.sub
      (v.absolutelyContinuousOnInterval_intervalIntegral (c := t) (by simp))
  have cw : ContDiffOn ℝ 1 w (uIcc a t) :=
    (contDiffOn_const.mul contDiffOn_id).exp
  have p := cw.absolutelyContinuousOnInterval.mul ac
  have upper : w t * F t - w a * F a ≤ ∫ s in Ioc a t, w s*g s := by
    change (w * F) t - (w * F) a ≤ _
    rw [← p.integral_deriv_eq_sub,intervalIntegral.integral_of_le at']
    refine integral_mono_ae p.intervalIntegrable_deriv.1
      (j.continuousOn_mul cw.continuousOn).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,tail,
      ae_restrict_of_ae v.ae_hasDerivAt_integral] with s hs h ds
    have sm : s ∈ uIcc a t := by rw [uIcc_of_le at']; exact Ioc_subset_Icc_self hs
    have df : HasDerivAt F (-V s) s := by
      simpa only [zero_sub] using (ds sm t (by simp)).const_sub T
    have dw : HasDerivAt w (w s*k) s := by
      simpa only [mul_one,w] using ((hasDerivAt_id' s).const_mul k).exp
    rw [(dw.mul df).deriv,f s hs.2]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ w s from (exp_pos _).le)]
  rw [show F t = T by simp [F],f a at'] at upper
  exact (sub_le_iff_le_add'.mp upper).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left start (exp_pos _).le) _)

end SpatialRDAttractor.Entry

