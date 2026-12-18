module

public import SpatialRelaxation.StrongRepresentative

@[expose] public section

open MeasureTheory Set Filter

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {S E : Type*} {U : Set (Fin n → ℝ)}
    {f : SpatialFlow S n} {a : ℝ}

/-- Retain the time-dependent coefficients and use the slice at the
new origin for the initial datum. -/
noncomputable def restart (f : SpatialFlow S n) (a : ℝ) : SpatialFlow S n where
  A t := f.A (a+t)
  b t := f.b (a+t)
  initial := f.u a
  u t := f.u (a+t)
  p t := f.p (a+t)

/-- The time translation takes the entire half-open sampling interval
onto the corresponding interval along the original trajectory. -/
theorem restart_map {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a T : ℝ) :
    MeasurePreserving (fun z : ℝ × X => (a+z.1,z.2))
      ((volume.restrict (Ioc 0 T)).prod μ) ((volume.restrict (Ioc a (a+T))).prod μ) := by
  have shift : MeasurePreserving (fun t : ℝ => a+t) volume volume :=
    measurePreserving_add_left volume a
  have move : MeasurePreserving (fun t : ℝ => a+t) (volume.restrict (Ioc 0 T))
      (volume.restrict (Ioc a (a+T))) := by
    refine ⟨shift.measurable,?_⟩
    have pre : (fun t : ℝ => a+t) ⁻¹' Ioc a (a+T) = Ioc 0 T := by
      ext t
      simp
    rw [← pre,← Measure.restrict_map shift.measurable measurableSet_Ioc,shift.map_eq]
  exact move.prod (MeasurePreserving.id μ)

theorem restart_nn
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i) (ha : 0 < a) :
    ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ (f.restart a).u t x i := by
  filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae nn]
    with t ht tp
  exact ht (add_nonneg ha.le tp)

theorem restart_grad
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p) (ha : 0 < a) :
    RootGradientLaw (SobolevGradient (domainMeasure U)) (f.restart a).u (f.restart a).p := by
  have g := (ae_restrict_iff' measurableSet_Ioi).mp grad
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae g]
    with t ht tp
  exact ht (add_pos ha tp)

variable [IsFiniteMeasure (domainMeasure U)]

private theorem restart_sub (ha : 0 < a) (T : ℝ) :
    (volume.restrict (Ioc a (a+T))).prod (domainMeasure U) ≤
      (volume.restrict (Ioc 0 (a+T))).prod (domainMeasure U) :=
  Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha.le le_rfl) le_rfl) le_rfl

theorem restart_drift (dr : f.DriftBound U) (ha : 0 < a) : (f.restart a).DriftBound U := by
  refine ⟨dr.1.comp ((measurable_const.add measurable_fst).prodMk measurable_snd),?_⟩
  intro T tp
  obtain ⟨L,hL⟩ := dr.2 _ (add_pos ha tp)
  exact ⟨L,(restart_map (domainMeasure U) a T).quasiMeasurePreserving.ae
    (ae_mono (restart_sub ha T) hL)⟩

variable [Fintype S] [Fintype E] {N : Network S E} {lo hi : ℝ}

theorem restart_data
    (h : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi) (ha : 0 < a)
    (weak : WeakIdentity (domainMeasure U) N (f.restart a).A (f.restart a).b
      (f.restart a).initial (f.restart a).u (f.restart a).p) :
    AverageData (domainMeasure U) N (f.restart a).A (f.restart a).b
      (f.restart a).initial (f.restart a).u (f.restart a).p lo hi := by
  have m : Measurable (fun z : ℝ × (Fin n → ℝ) => (a+z.1,z.2)) :=
    (measurable_const.add measurable_fst).prodMk measurable_snd
  refine ⟨weak,h.bounded,h.mu.comp m,h.mp.comp m,h.ma.comp m,?_,?_⟩
  · intro T tp
    exact (restart_map (domainMeasure U) a T).quasiMeasurePreserving.ae
      (ae_mono (restart_sub ha T) (h.ell _ (add_pos ha tp)))
  · intro T tp
    exact (restart_map (domainMeasure U) a T).integrable_comp_of_integrable
      ((h.energy _ (add_pos ha tp)).mono_measure (restart_sub ha T))

end SpatialRDAttractor.Entry.SpatialFlow
