module

public import SpatialRelaxation.HeatCompare

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

variable {L T : ℝ} {u ut ux uxx : ℝ → ℝ → ℝ}

theorem Classical.restart (h : Classical L u ut ux uxx) (ht : 0 < T) :
    Classical L (fun t => u (T+t)) (fun t => ut (T+t))
      (fun t => ux (T+t)) (fun t => uxx (T+t)) := by
  have m : MapsTo (fun z : ℝ × ℝ => (T+z.1,z.2)) (Ioi (0:ℝ) ×ˢ Icc 0 L)
      (Ioi (0:ℝ) ×ˢ Icc 0 L) := fun _ hz => ⟨add_pos ht hz.1,hz.2⟩
  have c : Continuous (fun z : ℝ × ℝ => (T+z.1,z.2)) := by fun_prop
  refine ⟨h.cu.comp c.continuousOn m,h.ct.comp c.continuousOn m,
    h.cx.comp c.continuousOn m,h.cxx.comp c.continuousOn m,?_,
    fun t tp => h.dx _ (add_pos ht tp),fun t tp => h.dxx _ (add_pos ht tp),
    fun t tp => h.neumann _ (add_pos ht tp)⟩
  intro t tp x hx
  simpa only [Function.comp_def,mul_one] using
    (h.dt _ (add_pos ht tp) x hx).comp t ((hasDerivAt_id' t).const_add T)

theorem Classical.restart_trace (h : Classical L u ut ux uxx) (hl : 0 < L) (ht : 0 < T) :
    Trace L (fun t => u (T+t)) (u T) := by
  let v := fun t x => (u t x-u T x)^2
  let w := fun t x => 2*(u t x-u T x)*ut t x
  have cv := h.cu.sub ((continuous_slice h.cu ht).comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (Ioi (0:ℝ) ×ˢ Icc 0 L) (Icc 0 L) from fun _ hx => hx.2))
  have d := Comparison.time_integral (u := v) (ut := w) hl ht (cv.pow 2)
    ((continuousOn_const.mul cv).mul h.ct) (by
      intro t tp x hx
      simpa only [v,w,Nat.cast_ofNat, Nat.reduceSub,pow_one] using
        ((h.dt t tp x hx).sub_const (u T x)).fun_pow 2)
  refine ⟨h.memLp_slice hl ht,?_⟩
  have a : Tendsto (fun t : ℝ => T+t) (𝓝[>] 0) (𝓝 T) := by
    have p : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using p.const_add T
  have b := d.continuousAt.tendsto.comp a
  have z : (∫ x in (0:ℝ)..L, v T x) = 0 := by simp [v]
  rw [z] at b
  exact b

/-- Spatially constant comparison functions need only a right trace. -/
theorem scalar_classical (L : ℝ) {f d : ℝ → ℝ}
    (a : ∀ t, 0 < t → HasDerivAt f (d t) t)
    (b : ContinuousOn d (Ioi 0)) :
    Classical L (fun t _ => f t) (fun t _ => d t) 0 0 := by
  have m : MapsTo Prod.fst (Ioi (0:ℝ) ×ˢ Icc 0 L) (Ioi 0) := fun _ hz => hz.1
  have c : ContinuousOn f (Ioi 0) := fun t ht => (a t ht).continuousAt.continuousWithinAt
  exact ⟨c.comp continuous_fst.continuousOn m,b.comp continuous_fst.continuousOn m,
    continuousOn_const,continuousOn_const,fun t ht _ _ => a t ht,
    fun _ _ _ _ => hasDerivAt_const _ _,fun _ _ _ _ => hasDerivAt_const _ _,fun _ _ => ⟨rfl,rfl⟩⟩

theorem scalar_trace (L : ℝ) {f : ℝ → ℝ} (c : ContinuousAt f 0) :
    Trace L (fun t _ => f t) (fun _ => f 0) := by
  refine ⟨memLp_const _,?_⟩
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  simpa using (((c.tendsto.sub (tendsto_const_nhds (x := f 0))).pow 2).const_mul L).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

end SpatialRDAttractor.Cycle

