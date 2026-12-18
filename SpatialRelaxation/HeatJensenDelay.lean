module

public import SpatialRelaxation.HeatJensen
public import SpatialRelaxation.CyclePath

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace SpatialRDAttractor.Cycle

private theorem from_trace {m : ℝ → ℝ} {a t : ℝ} (lim : Tendsto m (𝓝[>] 0) (𝓝 a))
    (dm : ∀ r, 0 < r → DifferentiableAt ℝ m r ∧ 0 ≤ deriv m r) (ht : 0 < t) : a ≤ m t := by
  have mono : MonotoneOn m (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun r hr => (dm r hr).1.continuousAt.continuousWithinAt)
      (fun r hr => (dm r (interior_subset hr)).1.differentiableWithinAt)
      (fun r hr => (dm r (interior_subset hr)).2)
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr lt
  exact mono hr ht (le_of_lt lt)

variable {L D γ ε t : ℝ} {u ut ux uxx : ℝ → ℝ → ℝ} {f : ℝ → ℝ}

/-- Among data of the same positive mean, the spatially constant solution
is an upper bound for the mean at every later time. -/
theorem catalyst_mean_upper (hl : 0 < L) (hg : 0 < γ)
    (h : Classical L u ut ux uxx) (tr : Trace L u f)
    (bounds : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ∈ Icc (0:ℝ) 1)
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x - D*uxx t x = γ*u t x*(1-u t x))
    (mass : cosineCoeff L f 0 = ε) (he : 0 < ε) (ht : 0 < t) :
    cosineCoeff L (u t) 0 ≤ ε * exp (γ*t) / scale γ ε t := by
  let m := fun s => cosineCoeff L (u s) 0
  have lim : Tendsto m (𝓝[>] 0) (𝓝 ε) := mass ▸ catalyst_mean_trace hl h tr
  have dm (r) (hr : 0 < r) : HasDerivAt m (deriv m r) r ∧
      0 ≤ deriv m r ∧ deriv m r ≤ γ*m r*(1-m r) := catalyst_mean_deriv hl hg h bounds pde hr
  have pos (r) (hr : 0 < r) : 0 < m r :=
    he.trans_le (from_trace lim (fun s hs => ⟨(dm s hs).1.differentiableAt,(dm s hs).2.1⟩) hr)
  let F := fun r => ((m r)⁻¹-1)*exp (γ*r)
  have lf : Tendsto F (𝓝[>] 0) (𝓝 (ε⁻¹-1)) := by
    have e : Tendsto (fun r => exp (γ*r)) (𝓝[>] 0) (𝓝 (exp (γ*0))) :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
    simpa only [mul_zero,exp_zero,mul_one] using ((lim.inv₀ he.ne').sub_const 1).mul e
  have df (r) (hr : 0 < r) : DifferentiableAt ℝ F r ∧ 0 ≤ deriv F r := by
    have p := pos r hr
    have d := (((dm r hr).1.inv p.ne').sub_const 1).fun_mul (((hasDerivAt_id' r).const_mul γ).exp)
    refine ⟨d.differentiableAt,?_⟩
    change 0 ≤ deriv (fun i => (m⁻¹ i - 1) * exp (γ * i)) r
    rw [d.deriv, Pi.inv_apply]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (dm r hr).2.2 (exp_pos (γ*r)).le]
  have b := from_trace lf df ht
  have pt := pos t ht
  unfold F at b
  field_simp at b
  rw [le_div_iff₀ (scale_pos hg he ht.le)]
  change m t * scale γ ε t ≤ _
  unfold scale
  linarith only [b]

theorem catalyst_minimum_delay (hl : 0 < L) (hg : 0 < γ)
    (h : Classical L u ut ux uxx) (tr : Trace L u f)
    (bounds : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ∈ Icc (0:ℝ) 1)
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x - D*uxx t x = γ*u t x*(1-u t x))
    (mass : cosineCoeff L f 0 = ε) (he : 0 < ε) (hb : ε < 1/2) (ht : 0 < t)
    (hit : ∀ x ∈ Icc 0 L, 1/2 ≤ u t x) : halfTime γ ε ≤ t := by
  apply (catalyst_half_iff hg he hb ht.le 1 0 0).mp
  refine le_trans ?_ (catalyst_mean_upper hl hg h tr bounds pde mass he ht)
  rw [cosineCoeff_zero,le_div_iff₀ hl]
  have b : (∫ _x in Ioc (0:ℝ) L, (1:ℝ)/2) ≤ ∫ x in Ioc 0 L, u t x := by
    apply integral_mono_ae (integrable_const _) ((h.memLp_slice hl ht).integrable (by norm_num))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hit x (Ioc_subset_Icc_self hx)
  simpa [Measure.real, Real.volume_Ioc, hl.le,mul_comm] using b

end SpatialRDAttractor.Cycle
