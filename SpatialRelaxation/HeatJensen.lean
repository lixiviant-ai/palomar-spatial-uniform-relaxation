module

public import SpatialRelaxation.HeatCompareLogistic
public import SpatialRelaxation.HeatCosineBase

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace SpatialRDAttractor.Cycle

variable {L D γ t : ℝ} {u ut ux uxx : ℝ → ℝ → ℝ} {f : ℝ → ℝ}

private theorem square_mean (hl : 0 < L) (m : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    (cosineCoeff L f 0)^2 ≤ (∫ x in Ioc 0 L, (f x)^2)/L := by
  let μ := volume.restrict (Ioc (0:ℝ) L)
  let a := cosineCoeff L f 0
  have mass : μ.real univ = L := by simp [μ,Measure.real,Real.volume_Ioc,hl.le]
  have eq : (∫ x, f x ∂μ) = a*L := by
    unfold a
    rw [cosineCoeff_zero,div_mul_cancel₀ _ hl.ne']
  have i := m.integrable (by norm_num)
  have k := m.integrable_sq
  have j := i.const_mul (2*a)
  have h : (∫ x, 2*a*f x ∂μ) ≤ ∫ x, (f x)^2 + a^2 ∂μ :=
    integral_mono j (k.add (integrable_const _)) (fun x => by
      change 2*a*f x ≤ (f x)^2 + a^2
      linarith only [sq_nonneg (f x-a)])
  rw [integral_add k (integrable_const _),integral_const_mul,integral_const,mass,
    smul_eq_mul,eq] at h
  rw [le_div_iff₀ hl]
  change a^2 * L ≤ ∫ x, (f x)^2 ∂μ
  linarith

theorem catalyst_mean_trace (hl : 0 < L) (h : Classical L u ut ux uxx)
    (tr : Trace L u f) :
    Tendsto (fun t => cosineCoeff L (u t) 0) (𝓝[>] 0) (𝓝 (cosineCoeff L f 0)) := by
  have lim := (tr.2.div_const L).sqrt
  rw [zero_div,sqrt_zero] at lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have m := h.memLp_slice hl ht
  have e := square_mean hl (m.sub tr.1)
  rw [cosineCoeff_zero,integral_sub' (m.integrable (by norm_num)) (tr.1.integrable (by norm_num)),
    sub_div] at e
  rw [Real.dist_eq,cosineCoeff_zero,cosineCoeff_zero]
  apply le_sqrt_of_sq_le
  rw [sq_abs,intervalIntegral.integral_of_le hl.le]
  exact e

/-- The Neumann term integrates to zero. The deficit between the
logistic rate of the mean and the mean reaction rate is γ times the
spatial variance. -/
theorem catalyst_mean_deriv (hl : 0 < L) (hg : 0 < γ)
    (h : Classical L u ut ux uxx)
    (bounds : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ∈ Icc (0:ℝ) 1)
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x - D*uxx t x = γ*u t x*(1-u t x))
    (ht : 0 < t) :
    let m := fun s => cosineCoeff L (u s) 0
    HasDerivAt m (deriv m t) t ∧ 0 ≤ deriv m t ∧ deriv m t ≤ γ*m t*(1-m t) := by
  intro m
  let μ := volume.restrict (Ioc (0:ℝ) L)
  have ixx := (continuous_slice h.cxx ht).intervalIntegrable_of_Icc (μ := volume) hl.le
  have zero : (∫ x, uxx t x ∂μ) = 0 := by
    have d (x) (hx : x ∈ uIcc 0 L) := h.dxx t ht x (by rwa [uIcc_of_le hl.le] at hx)
    unfold μ
    rw [← intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt d ixx,
      (h.neumann t ht).1,(h.neumann t ht).2,sub_self]
  have dm : HasDerivAt m ((∫ x, ut t x ∂μ)/L) t := by
    have a := (Comparison.time_integral hl ht h.cu h.ct h.dt).div_const L
    simpa only [intervalIntegral.integral_of_le hl.le,cosineCoeff_zero,m,μ] using a
  rw [dm.deriv]
  refine ⟨dm,?_⟩
  have iu := h.memLp_slice hl ht
  have iv := iu.integrable (by norm_num)
  have isq := iu.integrable_sq
  have it := ((continuous_slice h.ct ht).intervalIntegrable_of_Icc (μ := volume) hl.le).1
  have eq : (∫ x, ut t x ∂μ) = γ*((∫ x, u t x ∂μ)-(∫ x, (u t x)^2 ∂μ)) := by
    have diff : (∫ x, ut t x - D*uxx t x ∂μ) = ∫ x, γ*(u t x-(u t x)^2) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [pde t ht x (Ioc_subset_Icc_self hx)]
      ring
    rw [integral_sub it (ixx.1.const_mul D),integral_const_mul,zero,mul_zero,sub_zero,
      integral_const_mul,integral_sub iv isq] at diff
    exact diff
  rw [eq]
  constructor
  · refine div_nonneg (mul_nonneg hg.le (sub_nonneg.mpr (integral_mono_ae isq iv ?_))) hl.le
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨a,b⟩ := bounds t ht x (Ioc_subset_Icc_self hx)
    exact pow_le_of_le_one a b (by decide)
  have cmp := mul_le_mul_of_nonneg_left (square_mean hl iu) hg.le
  unfold m μ
  rw [mul_div_assoc,sub_div,← cosineCoeff_zero]
  linarith only [cmp]

end SpatialRDAttractor.Cycle
