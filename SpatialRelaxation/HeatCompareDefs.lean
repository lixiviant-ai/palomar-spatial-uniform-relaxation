module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Positive-time classical Neumann solutions and the initial L² trace. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

/-- A scalar function with continuous classical derivatives and zero
Neumann data on each positive-time slice of the reflecting interval. -/
structure Classical (L : ℝ) (u ut ux uxx : ℝ → ℝ → ℝ) : Prop where
  cu : ContinuousOn (Function.uncurry u) (Ioi (0:ℝ) ×ˢ Icc 0 L)
  ct : ContinuousOn (Function.uncurry ut) (Ioi (0:ℝ) ×ˢ Icc 0 L)
  cx : ContinuousOn (Function.uncurry ux) (Ioi (0:ℝ) ×ˢ Icc 0 L)
  cxx : ContinuousOn (Function.uncurry uxx) (Ioi (0:ℝ) ×ˢ Icc 0 L)
  dt : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, HasDerivAt (fun s => u s x) (ut t x) t
  dx : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, HasDerivAt (u t) (ux t x) x
  dxx : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, HasDerivAt (ux t) (uxx t x) x
  neumann : ∀ t, 0 < t → ux t 0 = 0 ∧ ux t L = 0

def Trace (L : ℝ) (u : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioc 0 L)) ∧
    Tendsto (fun t => ∫ x in (0:ℝ)..L, (u t x - f x)^2) (𝓝[>] 0) (𝓝 0)

variable {L D K t : ℝ} {u ut ux uxx v vt vx vxx : ℝ → ℝ → ℝ}

theorem continuous_slice (c : ContinuousOn (Function.uncurry u) (Ioi (0:ℝ) ×ˢ Icc 0 L))
    (ht : 0 < t) : ContinuousOn (u t) (Icc 0 L) :=
  c.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx => ⟨ht,hx⟩

theorem Classical.sub (h : Classical L u ut ux uxx) (g : Classical L v vt vx vxx) :
    Classical L (u-v) (ut-vt) (ux-vx) (uxx-vxx) := by
  refine ⟨h.cu.sub g.cu,h.ct.sub g.ct,h.cx.sub g.cx,h.cxx.sub g.cxx,
    fun t ht x hx => (h.dt t ht x hx).sub (g.dt t ht x hx),
    fun t ht x hx => (h.dx t ht x hx).sub (g.dx t ht x hx),
    fun t ht x hx => (h.dxx t ht x hx).sub (g.dxx t ht x hx),?_⟩
  intro t ht
  simp [(h.neumann t ht).1,(h.neumann t ht).2,(g.neumann t ht).1,(g.neumann t ht).2]

theorem classical_constant (L a : ℝ) : Classical L (fun _ _ => a) 0 0 0 :=
  ⟨continuousOn_const,continuousOn_const,continuousOn_const,continuousOn_const,
    fun _ _ _ _ => hasDerivAt_const _ _,fun _ _ _ _ => hasDerivAt_const _ _,
    fun _ _ _ _ => hasDerivAt_const _ _,fun _ _ => ⟨rfl,rfl⟩⟩

theorem trace_constant (L a : ℝ) : Trace L (fun _ _ => a) (fun _ => a) :=
  ⟨memLp_const _,by simp⟩

end SpatialRDAttractor.Cycle

