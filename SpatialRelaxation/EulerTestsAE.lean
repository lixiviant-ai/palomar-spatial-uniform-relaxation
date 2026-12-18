module

public import SpatialRelaxation.EulerCauchy
public import SpatialRelaxation.EulerFast
public import SpatialRelaxation.SelectorOrbit

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {τ H lo : ℝ} {q d : S → ℝ}

noncomputable def EulerPath.profile (p : EulerPath U N q d τ H) (z : ℝ × (Fin n → ℝ)) :=
  (p.sliceAt z.1).val z.2

theorem EulerPath.cyl_nn (p : EulerPath U N q d τ H)
    [IsProbabilityMeasure (domainMeasure U)] (T : ℝ) :
    ∀ᵐ z ∂cylMeasure U T, ∀ i, 0 ≤ p.profile z i := by
  have h : MeasurableSet {z | ∀ i, 0 ≤ p.profile z i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const ((measurable_pi_apply i).comp p.slice_measurable)
  unfold cylMeasure
  apply (Measure.ae_prod_iff_ae_ae h).mpr
  exact ae_of_all _ fun t => (p.sliceAt t).box.choose_spec.mono fun _ hx i => (hx i).1

theorem EulerPath.cyl_energy (p : EulerPath U N q d τ H)
    [IsProbabilityMeasure (domainMeasure U)] (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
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
    (p.pair j).loss_nonneg hd p.tp one_pos)).trans (p.budget 1 one_pos (⌊t/τ⌋₊+1))

theorem euler_tests_ae {I : Type*} [Countable I] {h : ℕ → ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i)
    (φ : I → (S → ℝ) → ℝ) (sm : ∀ l, ContDiff ℝ ∞ (φ l))
    (kg : ∀ l, HasCompactSupport (φ l)) (hn : 0 ≤ H)
    (p : ∀ m, EulerPath U N q d (h m) H) (tu : ∀ m, h m ≤ 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k : ℕ, ∀ᵐ z ∂cylMeasure U k, ∀ i,
      ∃ y : ℝ, Tendsto (fun j => φ i ((p (σ j)).profile z)) atTop (𝓝 y) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨b⟩ := neumann_basis op bd conn lip
  obtain ⟨s,inc,limit⟩ := euler_modes_select op bd conn.nonempty lip hq
    (fun i => lp.trans_le (hd i)) φ sm kg hn b p tu
  let μ := fun a : ℕ × I => cylMeasure U a.1
  let f := fun a : ℕ × I => fun j z => φ a.2 ((p (s j)).profile z)
  obtain ⟨r,ir,ae⟩ := euler_fast μ f
    (fun a j => (p (s j)).test_mem a.1 (sm a.2) (kg a.2))
    (fun a => euler_test_cauchy op bd conn.nonempty lip hq lp hd (sm a.2) (kg a.2)
      hn b (τ := fun j => h (s j)) (fun j => p (s j)) (limit a.2) a.1)
  exact ⟨s ∘ r,inc.comp ir,fun k => ae_all_iff.mpr fun i => ae (k,i)⟩

end SpatialRDAttractor.Entry
