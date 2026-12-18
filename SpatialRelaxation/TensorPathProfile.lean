module

public import SpatialRelaxation.EulerTestsAE
public import SpatialRelaxation.TensorVariation

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {H lo hi R : ℝ} {q : S → ℝ}

noncomputable def TensorPath.sliceAt {τ : ℝ} (p : TensorPath U N q lo hi R τ H) (t : ℝ) :=
  p.w (⌊t/τ⌋₊+1)

theorem TensorPath.slice_measurable {τ : ℝ} (p : TensorPath U N q lo hi R τ H) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => (p.sliceAt z.1).val z.2) := by
  have h : Measurable (fun z : ℝ × (Fin n → ℝ) => ⌊z.1/τ⌋₊+1) :=
    (Nat.floor_mono.measurable.comp (measurable_fst.div_const τ)).add_const 1
  have m : Measurable (fun z : (Fin n → ℝ) × ℕ => (p.w z.2).val z.1) :=
    measurable_from_prod_countable_left fun j => (p.w j).meas
  exact m.comp (measurable_snd.prodMk h)

variable {τ : ℝ}
noncomputable def TensorPath.profile (p : TensorPath U N q lo hi R τ H) (z : ℝ × (Fin n → ℝ)) :=
  (p.sliceAt z.1).val z.2

theorem TensorPath.cyl_nn (p : TensorPath U N q lo hi R τ H)
    [IsProbabilityMeasure (domainMeasure U)] (T : ℝ) :
    ∀ᵐ z ∂cylMeasure U T, ∀ i, 0 ≤ p.profile z i := by
  have h : MeasurableSet {z | ∀ i, 0 ≤ p.profile z i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).comp p.slice_measurable)
  unfold cylMeasure
  apply (Measure.ae_prod_iff_ae_ae h).mpr
  exact ae_of_all _ fun t => (p.sliceAt t).box.choose_spec.mono fun _ hx i => (hx i).1

theorem TensorPath.cyl_energy (p : TensorPath U N q lo hi R τ H)
    [IsProbabilityMeasure (domainMeasure U)] (hq : N.Balanced q) (lp : 0 < lo)
    (T : ℝ) : Integrable (fun z => entropy q (p.profile z)) (cylMeasure U T) ∧
    (∫ z, entropy q (p.profile z) ∂cylMeasure U T) ≤ ∫ _t in Ico (0:ℝ) T, H := by
  let _ : IsFiniteMeasure (volume.restrict (Ico (0:ℝ) T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ico])
  unfold cylMeasure
  refine SpatialBarrier.Entry.sliceTotal _ ((continuous_entropy hq.1).measurable.comp
    p.slice_measurable) (fun _ => H) (integrable_const _) ?_
  filter_upwards with t
  refine ⟨((p.sliceAt t).parts hq.1).1,?_,?_⟩
  · filter_upwards [(p.sliceAt t).box.choose_spec] with x hx
    exact Finset.sum_nonneg fun i _ => rel_nonneg (hx i).1 (hq.1 i)
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    (p.pair j).loss_nonneg lp p.tp one_pos)).trans (p.budget 1 one_pos (⌊t/τ⌋₊+1))

variable [IsProbabilityMeasure (domainMeasure U)]
theorem TensorPath.test_mem (p : TensorPath U N q lo hi R τ H) (T : ℝ) {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    MemLp (fun z => φ ((p.sliceAt z.1).val z.2)) 2 (cylMeasure U T) := by
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  exact MemLp.of_bound (sm.continuous.measurable.comp p.slice_measurable).aestronglyMeasurable
    A (ae_of_all _ fun _ => ha _)

theorem TensorPath.cyl_square (p : TensorPath U N q lo hi R τ H) {τ' : ℝ}
    (p' : TensorPath U N q lo hi R τ' H) (T : ℝ) {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    (∫ z, (φ ((p.sliceAt z.1).val z.2) - φ ((p'.sliceAt z.1).val z.2))^2 ∂cylMeasure U T) =
      ∫ t in Ico (0:ℝ) T, ∫ x, (φ ((p.sliceAt t).val x) - φ ((p'.sliceAt t).val x))^2
        ∂domainMeasure U := by
  have hi := ((p.test_mem T sm kg).sub (p'.test_mem T sm kg)).integrable_sq
  unfold cylMeasure at hi ⊢
  exact integral_prod _ hi

end SpatialRDAttractor.Entry
