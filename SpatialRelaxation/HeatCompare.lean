module

public import SpatialRelaxation.HeatCompareEnergy
public import Mathlib.MeasureTheory.Function.L2Space

/-! Comparison from L² initial ordering for classical positive-time
Neumann equations on an interval. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

variable {L D K t : ℝ} {u ut ux uxx v vt vx vxx : ℝ → ℝ → ℝ}

variable {f g : ℝ → ℝ}

theorem Classical.memLp_slice (hl : 0 < L) (h : Classical L u ut ux uxx) (ht : 0 < t) :
    MemLp (u t) 2 (volume.restrict (Ioc 0 L)) := by
  have c := continuous_slice h.cu ht
  exact (memLp_two_iff_integrable_sq (c.intervalIntegrable_of_Icc
    (μ := volume) hl.le).1.aestronglyMeasurable).mpr ((c.pow 2).intervalIntegrable_of_Icc hl.le).1

namespace Comparison

private theorem initial_point {a b c d : ℝ} (h : c ≤ d) :
    cost (a-b) ≤ 2 * ((a-c)^2+(b-d)^2) := by
  refine (cost_sq _).trans ?_
  rcases le_total (a-b) 0 with e|e
  · rw [max_eq_right e,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left e]
  refine (pow_le_pow_left₀ e (show a-b ≤ a-c-(b-d) by linarith) 2).trans ?_
  linarith [sq_nonneg (a-c+(b-d))]

theorem initial_energy (hl : 0 < L) (h : Classical L u ut ux uxx)
    (j : Classical L v vt vx vxx) (a : Trace L u f) (b : Trace L v g)
    (order : f ≤ᵐ[volume.restrict (Ioc 0 L)] g) :
    Tendsto (energy L (u-v)) (𝓝[>] 0) (𝓝 0) := by
  have lim := (a.2.add b.2).const_mul 2
  rw [add_zero,mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds lim (Eventually.of_forall fun _ =>
      intervalIntegral.integral_nonneg hl.le fun _ _ => cost_nn _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have i := ((h.memLp_slice hl ht).sub a.1).integrable_sq
  have l := ((j.memLp_slice hl ht).sub b.1).integrable_sq
  simp only [Pi.sub_apply] at i l
  have q : Integrable (fun x => cost ((u-v) t x)) (volume.restrict (Ioc 0 L)) :=
    ((continuous_cost.comp_continuousOn
      (continuous_slice (h.sub j).cu ht)).intervalIntegrable_of_Icc hl.le).1
  simp only [energy,intervalIntegral.integral_of_le hl.le]
  refine (integral_mono_ae q ((i.add l).const_mul 2) ?_).trans ?_
  · filter_upwards [order] with x hx
    exact initial_point hx
  simp only [Pi.add_apply,integral_const_mul,integral_add i l,le_refl]

theorem vanishing (hl : 0 < L) (hd : 0 ≤ D) (hk : 0 ≤ K)
    (h : Classical L u ut ux uxx) (init : Tendsto (energy L u) (𝓝[>] 0) (𝓝 0))
    (ineq : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 < u t x → ut t x - D*uxx t x ≤ K*u t x)
    (ht : 0 < t) : ∀ x ∈ Icc 0 L, u t x ≤ 0 := by
  let F := fun t => exp (-(3*K)*t) * energy L u t
  have neg (r : ℝ) (hr : 0 < r) : DifferentiableAt ℝ F r ∧ deriv F r ≤ 0 := by
    have b := energy_bound hl hd hk h hr (ineq r hr)
    have d := (((hasDerivAt_id' r).const_mul (-(3*K))).exp).fun_mul (energy_deriv hl h hr)
    refine ⟨d.differentiableAt,?_⟩
    unfold F
    rw [d.deriv]
    linarith only [mul_le_mul_of_nonneg_left b (exp_pos (-(3*K)*r)).le]
  have anti : AntitoneOn F (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi _)
      (fun r hr => (neg r hr).1.continuousAt.continuousWithinAt)
      (fun r hr => (neg r (interior_subset hr)).1.differentiableWithinAt)
      (fun r hr => (neg r (interior_subset hr)).2)
  have z : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => exp (-(3*K)*r)) := by fun_prop
    simpa only [mul_zero] using (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul init
  have ne : F t ≤ 0 := by
    apply ge_of_tendsto z
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr lt
    exact anti hr ht lt.le
  intro x hx
  by_contra! pos
  have p : 0 < energy L u t :=
    intervalIntegral.integral_pos hl (continuous_cost.comp_continuousOn (continuous_slice h.cu ht))
      (fun _ _ => cost_nn _) ⟨x,hx,cost_pos pos⟩
  exact (mul_pos (exp_pos _) p).not_ge ne

end Comparison

/-- Comparison principle allowing merely measurable ordered initial data.
Only the sign of the residual where the proposed order fails is used. -/
theorem heat_compare (hl : 0 < L) (hd : 0 ≤ D) (hk : 0 ≤ K)
    (h : Classical L u ut ux uxx) (j : Classical L v vt vx vxx)
    (a : Trace L u f) (b : Trace L v g)
    (order : f ≤ᵐ[volume.restrict (Ioc 0 L)] g)
    (ineq : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, v t x < u t x →
      (ut t x - D*uxx t x) - (vt t x - D*vxx t x) ≤ K*(u t x - v t x)) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ≤ v t x := by
  intro t ht x hx
  apply sub_nonpos.mp
  refine Comparison.vanishing hl hd hk (h.sub j) (Comparison.initial_energy hl h j a b order)
    ?_ ht x hx
  intro r hr y hy p
  simp only [Pi.sub_apply]
  linarith only [ineq r hr y hy (sub_pos.mp p)]

end SpatialRDAttractor.Cycle

