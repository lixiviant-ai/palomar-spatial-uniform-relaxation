module

public import SpatialRelaxation.HeatCosineDissipative
public import SpatialRelaxation.HeatDensity

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

variable {L l : ℝ} {c : ℝ → ℝ}

/-- At the initial time all finite cosine moments attain the prescribed data. -/
theorem cosineHeat_moments (hL : 0 < L) (hl : 0 < l)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x)
    (n : ℕ) (a : ℕ → ℝ) :
    Tendsto (fun t => ∫ x in Ioc 0 L, (cosineHeat L l c t x - c x) *
      (∑ k ∈ Finset.range n, a k * mode L k x)) (𝓝[>] 0) (𝓝 0) := by
  let F (t : ℝ) := ∑ k ∈ Finset.range n, a k * ((heatTerm l t k - 1) *
    (∫ x in Ioc 0 L, c x * mode L k x))
  have cf : Continuous F := by unfold F heatTerm; fun_prop
  have eq : F 0 = 0 := by simp [F,heatTerm]
  have tf : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [eq] using (show Tendsto F (𝓝[>] 0) (𝓝 (F 0)) from cf.continuousWithinAt)
  refine tf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have i : IntegrableOn (cosineHeat L l c t) (Ioc 0 L) :=
    (cosineHeat_cont hL hl ht ic nc).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (fun x => cosineHeat L l c t x - c x) (Ioc 0 L) := i.sub ic
  have e (x) (k : ℕ) : (cosineHeat L l c t x - c x) * (a k * mode L k x) =
      a k * ((cosineHeat L l c t x - c x) * mode L k x) := mul_left_comm _ _ _
  simp_rw [Finset.mul_sum,e]
  rw [integral_finsetSum _ (fun k _ => (cosine_pair_integrable j k).const_mul (a k))]
  simp_rw [integral_const_mul,cosineHeat_pair_diff hL hl ht ic nc]
  rfl

/-- Strong L² initial trace, from moment convergence and the sign of
the pairing with the evolving profile. -/
theorem cosineHeat_trace (hL : 0 < L) (hl : 0 < l)
    (mc : MemLp c 2 (volume.restrict (Ioc 0 L)))
    (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) :
    Trace L (cosineHeat L l c) c := by
  refine ⟨mc,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  obtain ⟨n,a,err⟩ := heat_density hL mc (half_pos ep)
  let p (x : ℝ) := ∑ k ∈ Finset.range n, a k * mode L k x
  have cp : Continuous p := by unfold p mode; fun_prop
  have tm := cosineHeat_moments hL hl (mc.integrable (by norm_num)) nc n a
  filter_upwards [self_mem_nhdsWithin,tm.eventually (Ioi_mem_nhds
    (show -(ε/4) < 0 by linarith))] with t ht bound
  rw [Real.dist_eq,sub_zero,intervalIntegral.integral_of_le hL.le,
    abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  refine (cosineHeat_error_control hL hl ht mc nc cp).trans_lt ?_
  change -(ε/4) < (∫ x in Ioc 0 L, (cosineHeat L l c t x - c x) * p x) at bound
  change (∫ x in Ioc 0 L, (p x - c x)^2) ≤ ε/2 at err
  linarith

end SpatialRDAttractor.Cycle
