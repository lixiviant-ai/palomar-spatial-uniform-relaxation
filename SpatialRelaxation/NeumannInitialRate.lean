module

public import SpatialRelaxation.NeumannGrid

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- An initial rate from the static estimate. The threshold and rate are
uniform in the initial entropy bound and the admitted solution. -/
theorem initial_entropy_rate [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
    ∃ R : Set ℝ, f.EnergyTimes U N q B R ∧
      ∀ a ∈ insert (0:ℝ) R, ∀ t ∈ R, a ≤ t → f.traceEnergy U q a ≤ δ →
        exp (k*t)*f.energy U q t ≤ exp (k*a)*f.traceEnergy U q a := by
  obtain ⟨_,_,l,C,_,_,lp,cp,_,_,_,est⟩ := static_entropy_lower hn op bd conn lip hq hl hd
  obtain ⟨δ,dp,du,ab⟩ := absorb_order (n := n) cp (show l/4 < l/2 by linarith)
  let k := l/2
  have kp : 0 < k := by unfold k; positivity
  refine ⟨δ,k,dp,kp,?_⟩
  intro B hb f h ha
  obtain ⟨R,reg,win⟩ := h.small_window op bd conn.nonempty hq hh hb ha
  refine ⟨R,reg,?_⟩
  intro a ar t tr at' small
  have ap : 0 ≤ a := by
    rcases ar with rfl|ar
    · exact le_rfl
    exact (reg.positive a ar).le
  have bounds := h.trace_bounds op bd conn.nonempty hq hh reg a ar
  have lb : ∀ᵐ v : ℝ, 0 < v → f.energy U q v ≤ 1 →
      ENNReal.ofReal (l*f.energy U q v - (0:ℝ) - C*f.energy U q v^rootOrder n) ≤
        sliceLoss U N q d (f.u v) (f.p v) := by
    filter_upwards [reg.full,(ae_restrict_iff' measurableSet_Ioi).mp h.grad] with v rv gv vp vu
    have vr := rv vp
    rw [sub_zero]
    exact est _ _ (reg.nn _ vr) (gv vp) (reg.fin _ vr) (reg.cls _ vr) vu
  have step (u) (ur : u ∈ insert (0:ℝ) R) (ut : u ≤ t) (su : f.traceEnergy U q u ≤ δ) :=
    (win u ur t tr ut (su.trans du)).2 l C (fun _ => (0:ℝ)) continuousOn_const lb
  have ie := h.energy_interval op bd conn.nonempty hq reg (t := t) ap
  let _ := domainProbability op bd conn.nonempty
  have z : IntegrableOn (fun _ => (0:ℝ)) (Ioc a t) volume := integrable_const _
  have ip : IntegrableOn (fun v => f.energy U q v^rootOrder n) (Ioc a t) volume := by
    have c : IntegrableOn (fun _ => (1:ℝ)) (Ioc a t) volume := integrable_const _
    refine c.mono' ((h.energy_measurable hq).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae bounds] with v hv hv'
    obtain ⟨ep,eu⟩ := hv' hv.1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ep _)]
    exact Real.rpow_le_one ep (eu.trans (small.trans du)) (by linarith [(rootOrder_bounds n).1])
  suffices exp (k*t)*f.energy U q t ≤ exp (k*a)*f.traceEnergy U q a +
      ∫ v in Ioc a t, exp (k*v)*(0:ℝ) by simpa using this
  refine backward_compare at' (((ie.const_mul l).sub z).sub (ip.const_mul C)) z
    (step a ar at' small) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae bounds,
    ae_restrict_of_ae reg.full] with v hv hv' rv
  have vp := ap.trans_lt hv.1
  obtain ⟨ep,eu⟩ := hv' hv.1
  have tv : f.traceEnergy U q v = f.energy U q v := ite_eq_right vp.ne'
  have w := step v (mem_insert_of_mem _ (rv vp)) hv.2 (tv.le.trans (eu.trans small))
  rw [tv] at w
  dsimp only [Pi.sub_apply,Pi.mul_apply]
  have m := mul_le_mul_of_nonneg_left w kp.le
  unfold k at m ⊢
  linarith only [m,ab _ ep (eu.trans small)]

end SpatialRDAttractor.Entry

