module

public import SpatialRelaxation.NeumannAbsorb
public import SpatialRelaxation.NeumannRegular
public import SpatialRelaxation.NeumannCompare
public import SpatialRelaxation.NeumannPairBound

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi r l : ℝ}

/-- Uniform small-entropy comparison at every regular endpoint. Both the
threshold and the coefficient precede the choice of trajectory. -/
theorem damped_entropy
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi)
    (hd : ∀ i, lo ≤ d i) (lp : 0 < l) (lr : l < r) (b : NeumannBasis U)
    (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
    ∀ y : b.ι → ModePath S, (∀ j, ∀ᵐ t : ℝ, 0 < t → CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) →
    ∃ R : Set ℝ, f.EnergyTimes U N q B R ∧
      ∀ a ∈ insert (0:ℝ) R, ∀ t ∈ R, a ≤ t → f.traceEnergy U q a ≤ δ →
        exp (2*l*t)*f.energy U q t ≤ exp (2*l*a)*f.traceEnergy U q a +
          ∫ v in Ioc a t, exp (2*l*v)*(K*(∑ j ∈ s, ∑ i, (y j).value v i^2)) := by
  let _ := domainProbability op bd ne
  obtain ⟨C,cp,law⟩ := integrated_gap_uniform op bd ne lip hq hl hh hd (lp.trans lr) b s hz high M mp
  obtain ⟨δ,dp,du,absorb⟩ := absorb_order (n := n) cp lr
  obtain ⟨K,kp,pair⟩ := modalPair_bound N q d b s r
  refine ⟨δ,K,dp,du,kp,?_⟩
  intro B hb f h ha y ctl
  obtain ⟨R,reg,step⟩ := law B hb f h ha y ctl
  refine ⟨R,reg,?_⟩
  intro a ar t tr at' small
  have ap : 0 ≤ a := by
    rcases ar with rfl|ar
    · exact le_rfl
    exact (reg.positive a ar).le
  have tp := reg.positive t tr
  have sub : Ioc a t ⊆ Icc 0 t := fun _ hx => ⟨ap.trans hx.1.le,hx.2⟩
  have ie := h.energy_interval op bd ne hq reg (t := t) ap
  have bounds := h.trace_bounds op bd ne hq hh reg a ar
  have ip : IntegrableOn (fun v => f.energy U q v^rootOrder n) (Ioc a t) volume := by
    have z : IntegrableOn (fun _ => (1:ℝ)) (Ioc a t) volume := integrable_const _
    refine z.mono' ((h.energy_measurable hq).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae bounds] with v hv hv'
    obtain ⟨ep,eu⟩ := hv' hv.1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ep _)]
    exact Real.rpow_le_one ep (eu.trans (small.trans du)) (by linarith [(rootOrder_bounds n).1])
  have im : IntegrableOn (modalPair N q d b s r y) (Ioc a t) volume :=
    (modalPair_continuous N q d b s r y tp).integrableOn_Icc.mono_set sub
  have cg : ContinuousOn (fun v => K*(∑ j ∈ s, ∑ i, (y j).value v i^2)) (Icc 0 t) := by
    rw [← uIcc_of_le tp.le]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun i _ => ((y j).ac i t tp).continuousOn.pow 2)
  refine backward_compare at' (((ie.const_mul (2*r)).sub im).sub (ip.const_mul C))
    (cg.integrableOn_Icc.mono_set sub) (step a ar t tr at' (small.trans du)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae bounds,
    ae_restrict_of_ae reg.full] with v hv hv' rv
  have vp := ap.trans_lt hv.1
  obtain ⟨ep,eu⟩ := hv' hv.1
  have vu := eu.trans small
  have tv : f.traceEnergy U q v = f.energy U q v := ite_eq_right vp.ne'
  have w := step v (mem_insert_of_mem _ (rv vp)) t tr hv.2 (tv.le.trans (vu.trans du))
  rw [tv] at w
  dsimp only [Pi.sub_apply,Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ 2*l by positivity),
    absorb _ ep vu,pair y v]

end SpatialRDAttractor.Entry

