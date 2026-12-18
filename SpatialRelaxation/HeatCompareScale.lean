module

public import SpatialRelaxation.HeatCompare

/-! Time-dependent scaling of a classical profile with an L² trace. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

variable {L D K t : ℝ} {u ut ux uxx v vt vx vxx : ℝ → ℝ → ℝ}

variable {f : ℝ → ℝ} {a da : ℝ → ℝ}

theorem heat_nonnegative (hl : 0 < L) (hd : 0 ≤ D)
    (h : Classical L u ut ux uxx) (tr : Trace L u f)
    (order : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ f x)
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x = D*uxx t x) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 ≤ u t x := by
  refine heat_compare hl hd (le_refl 0) (classical_constant L 0) h (trace_constant L 0) tr order ?_
  intro t ht x hx _
  simp [pde t ht x hx]

theorem heat_le_one (hl : 0 < L) (hd : 0 ≤ D)
    (h : Classical L u ut ux uxx) (tr : Trace L u f)
    (order : ∀ᵐ x ∂volume.restrict (Ioc 0 L), f x ≤ 1)
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x = D*uxx t x) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ≤ 1 := by
  refine heat_compare hl hd (le_refl 0) h (classical_constant L 1) tr (trace_constant L 1) order ?_
  intro t ht x hx _
  simp [pde t ht x hx]

theorem Classical.time_mul (h : Classical L u ut ux uxx)
    (d : ∀ t, 0 < t → HasDerivAt a (da t) t) (c : ContinuousOn da (Ioi 0)) :
    Classical L (fun t x => a t * u t x) (fun t x => da t * u t x + a t * ut t x)
      (fun t x => a t * ux t x) (fun t x => a t * uxx t x) := by
  have ca : ContinuousOn a (Ioi 0) := fun t ht =>
    (d t ht).continuousAt.continuousWithinAt
  have fst : MapsTo Prod.fst (Ioi (0:ℝ) ×ˢ Icc 0 L) (Ioi 0) := fun _ hz => hz.1
  have p := ca.comp continuousOn_fst fst
  have q := c.comp continuousOn_fst fst
  refine ⟨p.mul h.cu,(q.mul h.cu).add (p.mul h.ct),p.mul h.cx,p.mul h.cxx,
    fun t ht x hx => (d t ht).fun_mul (h.dt t ht x hx),
    fun t ht x hx => (h.dx t ht x hx).const_mul _,
    fun t ht x hx => (h.dxx t ht x hx).const_mul _,?_⟩
  intro t ht
  simp [(h.neumann t ht).1,(h.neumann t ht).2]

theorem Trace.time_mul (tr : Trace L u f) (hl : 0 < L)
    (h : Classical L u ut ux uxx) (lim : Tendsto a (𝓝[>] 0) (𝓝 1)) :
    Trace L (fun t x => a t * u t x) f := by
  refine ⟨tr.1,?_⟩
  let F := ∫ x in Ioc 0 L, (f x)^2
  have z := (((lim.pow 2).mul tr.2).add (((lim.sub_const 1).pow 2).mul_const F)).const_mul 2
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg hl.le fun _ _ => sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have i := ((h.memLp_slice hl ht).sub tr.1).integrable_sq
  have j := tr.1.integrable_sq
  simp only [Pi.sub_apply] at i
  simp only [intervalIntegral.integral_of_le hl.le]
  have i' := i.const_mul (a t ^ 2)
  have j' := j.const_mul ((a t - 1)^2)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((i'.add j').const_mul 2) ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    change (a t * u t x - f x)^2 ≤
      2 * (a t ^ 2 * (u t x - f x)^2 + (a t - 1)^2 * (f x)^2)
    linarith only [sq_nonneg (a t * (u t x - f x) - (a t - 1) * f x)]
  simp only [Pi.add_apply,integral_const_mul,integral_add i' j',F,le_refl]

end SpatialRDAttractor.Cycle

