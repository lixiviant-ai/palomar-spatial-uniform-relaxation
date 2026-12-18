module

public import SpatialRelaxation.HeatCascade
public import SpatialRelaxation.HeatCosineBound
public import SpatialRelaxation.HeatCosinePDE
public import SpatialRelaxation.HeatCompareUpper
public import SpatialRelaxation.HeatShape

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle.IntervalSolution

variable {L Da Db Dc k g M ε : ℝ} (w : IntervalSolution L Da Db Dc k g M ε)

include w in
theorem seed_le_one (hl : 0 < L) : ε ≤ 1 := by
  rw [← w.seed,cosineCoeff_zero,div_le_iff₀ hl,one_mul]
  have i : IntegrableOn w.c₀ (Ioc 0 L) := w.tc.1.integrable (by norm_num)
  have z := integral_mono_ae i (integrable_const (1:ℝ)) (w.ic.mono fun _ hx => hx.2)
  simpa [Measure.real,Real.volume_Ioc,hl.le] using z

theorem activation_of_trace (hl : 0 < L) (hc : 0 < Dc) (hg : 0 < g) (he : 0 < ε)
    (tr : Trace L (cosineHeat L (Dc*(π/L)^2) w.c₀) w.c₀) :
    ∀ t > (0:ℝ), ∀ x ∈ Icc 0 L,
      activationLower (Dc*(π/L)^2) g ε t ≤ w.c t x ∧
      w.c t x ≤ activationUpper (Dc*(π/L)^2) g ε t := by
  let l := Dc*(π/L)^2
  have p : 0 < l := by unfold l; positivity
  have ini := w.ic.mono fun _ hx => hx.1
  have i : IntegrableOn w.c₀ (Ioc 0 L) := w.tc.1.integrable (by norm_num)
  obtain ⟨ut,ux,uxx,h,eq⟩ := cosineHeat_classical hl p i ini (D := Dc) rfl
  have pos := heat_nonnegative hl hc.le h tr ini eq
  have b := w.catalyst_box hl hc.le hg
  have lower := logistic_lower hl hc.le hg h w.cc tr w.tc eq w.pc ini
    (fun t ht x hx => (b t ht x hx).1) (E := heatEnvelope l g ε)
    (fun _ ht => heatEnvelope_integrable p hg ht ε) (heatEnvelope_continuousOn p _ _)
    (fun _ ht x _ => cosineHeat_upper hl p i ini w.seed ht g x)
  have upper := logistic_upper hl hc.le hg h w.cc tr w.tc eq w.pc w.ic
  intro t ht x hx
  constructor
  · have lo := cosineHeat_lower hl p hg i ini w.seed he (w.seed_le_one hl) ht x (pos t ht x hx)
    have y := lower t ht x hx
    rw [denominator,intervalIntegral.integral_of_le ht.le] at y
    exact lo.trans y
  have step : cosineHeat L l w.c₀ t x ≤ ε*(1+2*heatSum l t) := by
    have d := (abs_le.mp (cosineHeat_error hl i ini w.seed (heatTerm_summable p ht) x)).2
    linarith only [d]
  refine (upper t ht x hx).trans ((logisticMap_mono hg ht.le (pos t ht x hx) step).trans_eq ?_)
  unfold activationUpper logisticMap
  dsimp only [l]
  ring

end SpatialRDAttractor.Cycle.IntervalSolution

