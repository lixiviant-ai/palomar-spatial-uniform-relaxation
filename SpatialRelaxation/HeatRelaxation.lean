module

public import SpatialRelaxation.HeatCascade

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle.IntervalSolution

variable {L Da Db Dc k g M ε T : ℝ} (w : IntervalSolution L Da Db Dc k g M ε)

/-- Uniform relaxation from a common half-activation time, including
the starting instant. No relation between the three diffusivities is used. -/
theorem relaxation (hl : 0 < L) (ha : 0 ≤ Da) (hb : 0 ≤ Db) (hc : 0 ≤ Dc)
    (hk : 0 < k) (hg : 0 < g) (hm : 0 ≤ M)
    (ht : 0 < T) (half : ∀ x ∈ Icc 0 L, 1/2 ≤ w.c T x) :
    ∀ s ≥ (0:ℝ), ∀ x ∈ Icc 0 L,
      |w.a (T+s) x-1| ≤ M*2^(k/g)*exp (-k*s) ∧
      |w.b (T+s) x-1| ≤ M*2^(k/g)*(1+k*s)*exp (-k*s) ∧
      |1-w.c (T+s) x| ≤ exp (-g*s) := by
  intro s hs x hx
  have step : |w.a (T+s) x-1| ≤ envelopeA k g M s ∧
      |w.b (T+s) x-1| ≤ envelopeB k g M s ∧ |1-w.c (T+s) x| ≤ exp (-g*s) := by
    rcases hs.eq_or_lt with e|p
    · subst s
      rw [add_zero,envelopeA_zero,envelopeB_zero,mul_zero,exp_zero]
      obtain ⟨a,b⟩ := w.initial_box hl ha hb hc hk hg hm T ht x hx
      obtain ⟨lo,hi⟩ := w.catalyst_box hl hc hg T ht x hx
      exact ⟨a,b,by rw [abs_of_nonneg (sub_nonneg.mpr hi)]; exact sub_le_self _ lo⟩
    exact w.cascade hl ha hb hc hk hg hm ht half s p x hx
  have e := envelopeA_bound hk hg hm s
  refine ⟨step.1.trans e,step.2.1.trans ?_,step.2.2⟩
  unfold envelopeB
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+k*s)).trans_eq ?_
  ring

end SpatialRDAttractor.Cycle.IntervalSolution

