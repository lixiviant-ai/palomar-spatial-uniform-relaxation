module

public import SpatialRelaxation.NeumannInterval
public import SpatialRelaxation.NeumannGap

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

/-- Include the prescribed trace as a starting point, independently of the
representative chosen at time zero. -/
noncomputable def traceEnergy (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (a : ℝ) := if a = 0 then ∫ x, entropy q (f.initial x) ∂domainMeasure U else f.energy U q a

theorem Admitted.small_window (h : f.Admitted U N q lo hi B) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) (hq : N.Balanced q)
    (hh : 0 < hi) (hb : 0 ≤ B) (ha : f.A = fun _ _ => spatialDiagonal n d) :
    ∃ R, f.EnergyTimes U N q B R ∧
      ∀ a ∈ insert (0:ℝ) R, ∀ t ∈ R, a ≤ t → f.traceEnergy U q a ≤ 1 →
      (∀ᵐ s ∂volume.restrict (Ioc a t), 0 ≤ f.energy U q s ∧ f.energy U q s ≤ 1) ∧
      ∀ (k C : ℝ) (g : ℝ → ℝ), ContinuousOn g (Icc 0 t) →
        (∀ᵐ s : ℝ, 0 < s → f.energy U q s ≤ 1 →
          ENNReal.ofReal (k*f.energy U q s - g s - C*f.energy U q s^rootOrder n) ≤
            sliceLoss U N q d (f.u s) (f.p s)) →
        f.energy U q t + (∫ s in Ioc a t,
          k*f.energy U q s - g s - C*f.energy U q s^rootOrder n) ≤ f.traceEnergy U q a := by
  let _ := domainProbability op bd ne
  obtain ⟨R,reg,start,step⟩ := h.intervalEntropy op bd ne hq hh hb ha
  refine ⟨R,reg,?_⟩
  intro a ar t tr at' small
  have ap : 0 ≤ a := by
    rcases ar with rfl|ar
    · exact le_rfl
    exact (reg.positive a ar).le
  have ep : 0 ≤ f.traceEnergy U q a := by
    unfold traceEnergy
    split
    · exact integral_nonneg_of_ae (h.ini.mono fun _ hx =>
        Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i))
    next h0 =>
      exact integral_nonneg_of_ae ((reg.nn a ((mem_insert_iff.mp ar).resolve_left h0)).mono
        fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i))
  have loss (s) (sr : s ∈ R) (as' : a ≤ s) :
      ENNReal.ofReal (f.energy U q s) +
        (∫⁻ v in Ioc a s, sliceLoss U N q d (f.u v) (f.p v)) ≤
        ENNReal.ofReal (f.traceEnergy U q a) := by
    unfold traceEnergy
    split
    next e => subst a; exact start s sr
    next h0 => exact step a ((mem_insert_iff.mp ar).resolve_left h0) s sr as'
  have bounds : ∀ᵐ s ∂volume.restrict (Ioc a t), 0 ≤ f.energy U q s ∧ f.energy U q s ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae reg.full] with s hs rs
    have sr := rs (ap.trans_lt hs.1)
    exact ⟨integral_nonneg_of_ae ((reg.nn s sr).mono fun _ hx =>
      Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)),
      ((ENNReal.ofReal_le_ofReal_iff ep).mp (le_trans le_self_add (loss s sr hs.1.le))).trans small⟩
  refine ⟨bounds,?_⟩
  intro k C g cg lb
  have z : IntegrableOn (fun _ => (1:ℝ)) (Ioc a t) volume :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  have ie : IntegrableOn (f.energy U q) (Ioc a t) volume :=
    z.mono' (h.energy_measurable hq).aestronglyMeasurable
      (bounds.mono fun _ hs => by simpa only [Real.norm_eq_abs,abs_of_nonneg hs.1] using hs.2)
  have ip : IntegrableOn (fun s => f.energy U q s^rootOrder n) (Ioc a t) volume := by
    refine z.mono' ((h.energy_measurable hq).pow_const _).aestronglyMeasurable ?_
    filter_upwards [bounds] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
    exact Real.rpow_le_one hs.1 hs.2 (by linarith [(rootOrder_bounds n).1])
  have ig : IntegrableOn g (Ioc a t) volume := cg.integrableOn_Icc.mono_set (show Ioc a t ⊆ Icc 0 t from
    fun _ hx => ⟨ap.trans hx.1.le,hx.2⟩)
  refine interval_lower ep (loss t tr at') (((ie.const_mul k).sub ig).sub (ip.const_mul C)) ?_
  filter_upwards [bounds,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae lb] with s hs hst l
  exact l (ap.trans_lt hst.1) hs.2

end SpatialRDAttractor.Entry.SpatialFlow

