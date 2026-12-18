module

public import SpatialRelaxation.HeatEnvelope
public import SpatialRelaxation.HeatCosineTrace
public import SpatialRelaxation.HeatMinimum
public import SpatialRelaxation.HeatJensenDelay

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle.IntervalSolution

variable {L Da Db Dc k g M ε : ℝ} (w : IntervalSolution L Da Db Dc k g M ε)

/-- Both spatial envelopes, with the heat evolution constructed from
the prescribed measurable catalyst trace. -/
theorem activation (hl : 0 < L) (hc : 0 < Dc) (hg : 0 < g) (he : 0 < ε) :
    ∀ t > (0:ℝ), ∀ x ∈ Icc 0 L,
      activationLower (Dc*(π/L)^2) g ε t ≤ w.c t x ∧
      w.c t x ≤ activationUpper (Dc*(π/L)^2) g ε t :=
  w.activation_of_trace hl hc hg he
    (cosineHeat_trace hl (by positivity) w.tc.1 (w.ic.mono fun _ hx => hx.1))

/-- Neither the time nor the seed threshold depends on seed placement. -/
theorem uniform_shape (hl : 0 < L) (hc : 0 < Dc) (hg : 0 < g)
    (s η : ℝ) (ep : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < activationTime g e s ∧
      ∀ (Da Db k M : ℝ) (v : IntervalSolution L Da Db Dc k g M e), ∀ x ∈ Icc 0 L,
        |v.c (activationTime g e s) x - (1+exp (-g*s))⁻¹| < η := by
  have p : 0 < Dc*(π/L)^2 := by positivity
  filter_upwards [activation_shape p hg s η ep,self_mem_nhdsWithin] with e h he
  refine ⟨h.1,?_⟩
  intro Da Db k M v x hx
  obtain ⟨a,b⟩ := v.activation hl hc hg he _ h.1 x hx
  exact h.2 _ a b

/-- Existence and location of every crossing of the spatial minimum.
Jensen's inequality also gives the exact homogeneous lower bound. -/
theorem uniform_half (hl : 0 < L) (hc : 0 < Dc) (hg : 0 < g)
    (η : ℝ) (ep : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (Da Db k M : ℝ) (v : IntervalSolution L Da Db Dc k g M e),
      (∃ t > (0:ℝ), spatialMin L v.c t = 1/2) ∧
      ∀ t > (0:ℝ), spatialMin L v.c t = 1/2 →
        halfTime g e ≤ t ∧ |t-g⁻¹*log (1/e)| < η := by
  have p : 0 < Dc*(π/L)^2 := by positivity
  filter_upwards [activation_half p hg η ep,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with e h he small Da Db k M v
  have box := v.catalyst_box hl hc.le hg
  have mono := spatialMin_monotone hl hc.le hg v.cc box v.pc
  obtain ⟨hit,all⟩ := h _ (spatialMin_continuous hl v.cc) mono
    (fun t ht => spatialMin_bounds hl v.cc ht (v.activation hl hc hg he t ht))
  refine ⟨hit,?_⟩
  intro t ht eq
  refine ⟨catalyst_minimum_delay hl hg v.cc v.tc box v.pc v.seed he small ht ?_,all t ht eq⟩
  exact fun x hx => eq.ge.trans (spatialMin_le hl v.cc ht hx)

end SpatialRDAttractor.Cycle.IntervalSolution

