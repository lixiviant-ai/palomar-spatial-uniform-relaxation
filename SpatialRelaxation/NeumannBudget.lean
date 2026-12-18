module

public import SpatialRelaxation.SpatialFlow

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

noncomputable def modeCost (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ) (s : ℝ) :=
  f.energy U q s + ∫ x, ‖f.p s x‖^2 ∂domainMeasure U

theorem Admitted.modeCost_nonneg (h : f.Admitted U N q lo hi B) (hq : N.Balanced q) :
    ∀ᵐ t : ℝ, 0 < t → 0 ≤ f.modeCost U q t := by
  filter_upwards [h.nn] with t nn ht
  exact add_nonneg (integral_nonneg_of_ae ((nn ht.le).mono fun _ hx =>
    Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)))
    (integral_nonneg fun _ => sq_nonneg _)

/-- At almost every start time, the current entropy pays for both
the integrated entropy and the square-root gradient on the next unit interval. -/
theorem Admitted.modeBudget (h : f.Admitted U N q lo hi B) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) :
    ∀ᵐ t : ℝ, 0 < t → IntegrableOn (f.modeCost U q) (Ioc t (t+1)) ∧
      (∀ᵐ s ∂volume.restrict (Ioc t (t+1)), 0 ≤ f.modeCost U q s) ∧
      (∫ s in Ioc t (t+1), f.modeCost U q s) ≤ (1+1/(4*lo))*f.energy U q t := by
  let μ := domainMeasure U
  let _ := domainProbability op bd ne
  obtain ⟨D,_,full,integ,loss⟩ :=
    spatialEnergy op bd ne h.data hq hh h.mi h.ini h.fin h.nn h.grad
  have pos (t) (nt : ∀ᵐ x ∂μ, ∀ i, 0 ≤ f.u t x i) :
      ∀ᵐ x ∂μ, 0 ≤ entropy q (f.u t x) := nt.mono fun _ hx =>
    Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
  have meas : StronglyMeasurable (f.energy U q) :=
    ((continuous_entropy hq.1).measurable.comp h.data.mu).stronglyMeasurable.integral_prod_right'
  filter_upwards [full,h.nn] with t reg nn ht
  have tp := ht.trans (lt_add_one t)
  have ep : 0 ≤ f.energy U q t := integral_nonneg_of_ae (pos t (nn ht.le))
  have lt (s) (hs : s ∈ D) (ts : t ≤ s) :=
    loss t (reg ht.le) s hs ts
  have m : ∀ᵐ s ∂volume.restrict (Ioc t (t+1)),
      0 ≤ f.energy U q s ∧ f.energy U q s ≤ f.energy U q t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae full,
      ae_restrict_of_ae h.nn] with s hs rs ns
    have sp := ht.trans hs.1
    have is' := (integ s (rs sp.le)).1
    have l := lt s (rs sp.le) hs.1.le
    simp only [traceAt,ite_eq_right sp.ne',ite_eq_right ht.ne'] at is' l
    refine ⟨integral_nonneg_of_ae (pos s (ns sp.le)),(ENNReal.ofReal_le_ofReal_iff ep).mp ?_⟩
    rw [energy,ofReal_integral_eq_lintegral_ofReal is' (pos s (ns sp.le))]
    exact (le_add_of_nonneg_right bot_le).trans l
  have c : IntegrableOn (fun _ => f.energy U q t) (Ioc t (t+1)) := integrable_const _
  have ie : IntegrableOn (f.energy U q) (Ioc t (t+1)) := by
    refine c.mono' meas.aestronglyMeasurable ?_
    filter_upwards [m] with s hs
    rw [Real.norm_of_nonneg hs.1]
    exact hs.2
  have eb := integral_mono_ae ie c (m.mono fun _ hs => hs.2)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (lt_add_one t).le,
    add_sub_cancel_left,one_mul] at eb
  let ν := (volume.restrict (Ioc t (t+1))).prod μ
  have sub : ν ≤ (volume.restrict (Ioc 0 (t+1))).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ht.le le_rfl) le_rfl) le_rfl
  have ig : Integrable (fun z => ‖f.p z.1 z.2‖^2) ν :=
    (h.data.energy (t+1) tp).mono_measure sub
  have gb : (∫ z, ‖f.p z.1 z.2‖^2 ∂ν) ≤ f.energy U q t / (4*lo) := by
    refine integral_gradient_le (p := Function.uncurry f.p) (u := Function.uncurry f.u)
      (A := Function.uncurry f.A) (N := N) (q := q) ig
      (ae_mono sub (h.data.ell (t+1) tp)) hl ep ?_
    obtain ⟨T,hT,rT⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_one (t+1))).ne' (ae_restrict_of_ae full)
    have l := lt T (rT (tp.trans hT.1).le) ((lt_add_one t).trans hT.1).le
    simp only [traceAt,ite_eq_right ht.ne'] at l
    have e : ν ≤ (volume.restrict (Ioc t T)).prod μ :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hT.1.le) le_rfl) le_rfl
    exact (lintegral_mono' e (le_refl _)).trans ((le_add_of_nonneg_left bot_le).trans l)
  refine ⟨ie.add ig.integral_prod_left,?_,?_⟩
  · filter_upwards [m] with s hs
    exact add_nonneg hs.1 (integral_nonneg fun _ => sq_nonneg _)
  rw [integral_prod _ ig] at gb
  unfold modeCost
  rw [integral_add ie ig.integral_prod_left]
  exact (add_le_add eb gb).trans_eq (by ring)

end SpatialRDAttractor.Entry.SpatialFlow
