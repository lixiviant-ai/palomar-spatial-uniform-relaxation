module

public import SpatialRelaxation.SlowCancel
public import SpatialRelaxation.SlowPowers
public import SpatialRelaxation.SlowInput

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {B γ C lo hi P K A β : ℝ}
    {b : NeumannBasis U} {s : Finset b.ι}

theorem signed_decay {f : SpatialFlow S n} {y : b.ι → ModePath S} {R : Set ℝ}
    (reg : f.EnergyTimes U N q B R) (hb : 0 ≤ B) (gp : 0 < γ) (cp : 0 < C)
    (ap : 0 < A) (bp : 0 < β) (pp : 0 < P) (kp : 0 < K)
    (me : Measurable (f.energy U q))
    (bd : ∀ᵐ u : ℝ, 0 < u → 0 ≤ f.energy U q u ∧ f.energy U q u ≤ A*exp (-β*u))
    (powI : IntegrableOn (fun u => exp (γ*u)*f.energy U q u^rootOrder n) (Ioi 0))
    (powB : (∫ u in Ioi 0, exp (γ*u)*f.energy U q u^rootOrder n) ≤ P)
    (forceI : IntegrableOn (fun u => exp (γ*u)*|bandForce N q d b s y u|) (Ioi 0))
    (forceB : (∫ u in Ioi 0, exp (γ*u)*|bandForce N q d b s y u|) ≤ K)
    (step : ∀ a ∈ insert (0:ℝ) R, ∀ t ∈ R, a ≤ t → f.traceEnergy U q a ≤ 1 →
      f.energy U q t + (∫ u in Ioc a t,
        2*(γ/2)*f.energy U q u - modalPair N q d b s (γ/2) y u -
          C*f.energy U q u^rootOrder n) ≤ f.traceEnergy U q a) :
    ∀ᵐ t : ℝ, 0 < t → f.energy U q t - bandSq s y t/2 ≤
      (exp (γ*(A/β+1))*B+C*P+K)*exp (-γ*t) := by
  let T := A/β
  have tp : 0 < T := by unfold T; positivity
  have late : ∀ᵐ u : ℝ, T ≤ u → u ∈ R ∧ 0 ≤ f.energy U q u ∧ f.energy U q u ≤ 1 := by
    filter_upwards [reg.full,bd] with u ru e hu
    obtain ⟨pos,up⟩ := e (tp.trans_le hu)
    refine ⟨ru (tp.trans_le hu),pos,up.trans ?_⟩
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    have au := (div_le_iff₀ bp).mp hu
    linarith only [au,add_one_le_exp (β*u)]
  obtain ⟨a,ha,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((Measure.measure_Ioo_pos volume).mpr (lt_add_one T)).ne' (ae_restrict_of_ae late)
  obtain ⟨ar,_,au⟩ := good ha.1.le
  have az := tp.trans ha.1
  filter_upwards [reg.full] with t rt pos
  have tr := rt pos
  have bound (u) (ur : u ∈ R) : f.energy U q u - bandSq s y u/2 ≤ B := by
    refine (sub_le_self _ (div_nonneg ?_ (by norm_num))).trans (reg.bound u ur)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  have early (u) (ur : u ∈ R) (hu : u ≤ T+1) :
      exp (γ*u)*(f.energy U q u - bandSq s y u/2) ≤ exp (γ*(A/β+1))*B :=
    (mul_le_mul_of_nonneg_left (bound u ur) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu gp.le)) hb)
  by_cases at' : a ≤ t
  case neg =>
    exact (early t tr ((not_le.mp at').trans ha.2).le).trans
      ((le_add_of_nonneg_right (mul_nonneg cp.le pp.le)).trans (le_add_of_nonneg_right kp.le))
  let Q := {u | u ∈ R ∧ 0 ≤ f.energy U q u ∧ f.energy U q u ≤ 1}
  have full : ∀ᵐ u ∂volume.restrict (Ioc a t), u ∈ Q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae late] with u hu h
    exact h (ha.1.trans hu.1).le
  have one : IntegrableOn (fun _ => (1:ℝ)) (Ioc a t) volume := integrable_const _
  have ih : IntegrableOn (f.energy U q) (Ioc a t) :=
    one.mono' me.aestronglyMeasurable (full.mono fun _ e => by
      rw [Real.norm_of_nonneg e.2.1]; exact e.2.2)
  have ip : IntegrableOn (fun u => f.energy U q u^rootOrder n) (Ioc a t) := by
    refine one.mono' (me.pow_const _).aestronglyMeasurable ?_
    filter_upwards [full] with u h
    rw [Real.norm_of_nonneg (rpow_nonneg h.2.1 _)]
    exact rpow_le_one h.2.1 h.2.2 (by linarith [(rootOrder_bounds n).1])
  have eq (u) (hu : u ∈ Q) : f.traceEnergy U q u = f.energy U q u :=
    ite_eq_right (reg.positive _ hu.1).ne'
  have st (u) (hu : u ∈ Q) (ut : u ∈ Icc a t) :=
    (step u (mem_insert_of_mem _ hu.1) t tr ut.2 ((eq u hu).le.trans hu.2.2)).trans (eq u hu).le
  have x := band_cancel b s y (f.energy U q) az.le at' pos ih ip gp (good ha.1.le) full st
  refine x.trans ?_
  have sub : Ioc a t ⊆ Ioi 0 := fun _ hu => az.trans hu.1
  have lim := (powI.const_mul C).add forceI
  have sign : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ C*(exp (γ*u)*f.energy U q u^rootOrder n) +
      exp (γ*u)*|bandForce N q d b s y u| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae bd] with u hu h
    have he := (h hu).1
    positivity
  have up := setIntegral_mono_set lim sign (ae_of_all _ fun _ h => sub h)
  simp only [Pi.add_apply] at up
  rw [integral_add (powI.const_mul C) forceI,integral_const_mul] at up
  simp_rw [mul_add (exp _) (C*_),mul_left_comm (exp _) C]
  linarith only [up,early a ar ha.2.le,mul_le_mul_of_nonneg_left powB cp.le,forceB]

end SpatialRDAttractor.Entry

