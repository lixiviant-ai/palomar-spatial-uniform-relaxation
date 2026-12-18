module

public import SpatialRelaxation.HeatCompareCost

/-! The positive-part energy inequality on a reflecting interval. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

namespace Comparison

variable {L D K t : ℝ} {u ut ux uxx v vt vx vxx : ℝ → ℝ → ℝ}

noncomputable def energy (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0:ℝ)..L, cost (u t x)

theorem time_integral (hl : 0 < L) (ht : 0 < t)
    (c : ContinuousOn (Function.uncurry u) (Ioi (0:ℝ) ×ˢ Icc 0 L))
    (d : ContinuousOn (Function.uncurry ut) (Ioi (0:ℝ) ×ˢ Icc 0 L))
    (der : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, HasDerivAt (fun s => u s x) (ut t x) t) :
    HasDerivAt (fun s => ∫ x in (0:ℝ)..L, u s x) (∫ x in (0:ℝ)..L, ut t x) t := by
  let J := Icc (t/2) (t+1)
  have j : J ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (lt_add_one _)
  have jp {r} (hr : r ∈ J) := lt_of_lt_of_le (half_pos ht) hr.1
  obtain ⟨M,b⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := J ×ˢ Icc 0 L) (d.mono fun z hz => ⟨jp hz.1,hz.2⟩)
  have i (s) (hs : 0 < s) : IntervalIntegrable (u s) volume 0 L :=
    (continuous_slice c hs).intervalIntegrable_of_Icc hl.le
  have a : IntervalIntegrable (ut t) volume 0 L :=
    (continuous_slice d ht).intervalIntegrable_of_Icc hl.le
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := u) (F' := ut) (bound := fun _ => M) j ?_ (i t ht)
    (intervalIntegrable_iff.mp a).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards [j] with r hr
    exact (intervalIntegrable_iff.mp (i r (jp hr))).aestronglyMeasurable
  · refine Eventually.of_forall fun x hx r hr => b (r,x) ⟨hr,?_⟩
    rw [uIoc_of_le hl.le] at hx
    exact Ioc_subset_Icc_self hx
  refine Eventually.of_forall fun x hx r hr => der r (jp hr) x ?_
  rw [uIoc_of_le hl.le] at hx
  exact Ioc_subset_Icc_self hx

theorem energy_deriv (hl : 0 < L) (h : Classical L u ut ux uxx) (ht : 0 < t) :
    HasDerivAt (energy L u) (∫ x in (0:ℝ)..L, slopeCost (u t x) * ut t x) t :=
  time_integral (u := fun r x => cost (u r x)) (ut := fun r x => slopeCost (u r x) * ut r x)
    hl ht (continuous_cost.comp_continuousOn h.cu)
    ((continuous_slope.comp_continuousOn h.cu).mul h.ct)
    fun r hr x hx => (cost_deriv _).comp r (h.dt r hr x hx)

theorem energy_bound (hl : 0 < L) (hd : 0 ≤ D) (hk : 0 ≤ K)
    (h : Classical L u ut ux uxx) (ht : 0 < t)
    (ineq : ∀ x ∈ Icc 0 L, 0 < u t x → ut t x - D * uxx t x ≤ K * u t x) :
    (∫ x in (0:ℝ)..L, slopeCost (u t x) * ut t x) ≤ 3*K*energy L u t := by
  let J := fun x => weight (u t x) * ux t x * ux t x + slopeCost (u t x) * uxx t x
  have c := continuous_slice h.cu ht
  have cs := continuous_slope.comp_continuousOn c
  have cx := continuous_slice h.cx ht
  have iJ : IntervalIntegrable J volume 0 L :=
    ((((continuous_weight.comp_continuousOn c).mul cx).mul cx).add
      (cs.mul (continuous_slice h.cxx ht))).intervalIntegrable_of_Icc hl.le
  have e : (∫ x in (0:ℝ)..L, J x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => slopeCost (u t x) * ux t x) _ iJ]
    · simp [(h.neumann t ht).1,(h.neumann t ht).2]
    intro x hx
    rw [uIcc_of_le hl.le] at hx
    exact ((slope_deriv _).comp x (h.dx t ht x hx)).mul (h.dxx t ht x hx)
  have iF : IntervalIntegrable (fun x => cost (u t x)) volume 0 L :=
    (continuous_cost.comp_continuousOn c).intervalIntegrable_of_Icc hl.le
  refine (intervalIntegral.integral_mono_on hl.le
    ((cs.mul (continuous_slice h.ct ht)).intervalIntegrable_of_Icc hl.le)
    ((iF.const_mul (3*K)).add (iJ.const_mul D)) ?_).trans ?_
  · intro x hx
    have q := cost_estimate hk (ineq x hx)
    have a := mul_nonneg hd (mul_nonneg (weight_nn (u t x)) (sq_nonneg (ux t x)))
    change slopeCost (u t x) * ut t x ≤ 3*K*cost (u t x) + D*J x
    unfold J
    linarith only [q,a]
  rw [intervalIntegral.integral_add (iF.const_mul _) (iJ.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,e,mul_zero,add_zero]
  exact le_rfl

end Comparison
end SpatialRDAttractor.Cycle

