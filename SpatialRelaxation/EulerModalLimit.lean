module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry

/-- Almost everywhere convergence of bounded modal coefficients gives
a two-index Cauchy estimate for each finite spectral band. -/
theorem euler_modal_limit {I : Type*} (s : Finset I) (f : I → ℕ → ℝ → ℝ)
    (mf : ∀ i m, Measurable (f i m)) (bd : ∀ i, ∃ B : ℝ, ∀ m t, |f i m t| ≤ B)
    (conv : ∀ i, ∀ᵐ t : ℝ, ∃ y : ℝ, Tendsto (fun j => f i j t) atTop (𝓝 y))
    (T : ℝ) :
    Tendsto (fun z : ℕ × ℕ => ∫ t in Ico (0:ℝ) T, ∑ i ∈ s,
      (f i z.1 t - f i z.2 t)^2) atTop (𝓝 0) := by
  choose B bound using bd
  have fst : Tendsto (fun z : ℕ × ℕ => z.1) atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop (j,j)).mono fun _ h => h.1
  have snd : Tendsto (fun z : ℕ × ℕ => z.2) atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop (j,j)).mono fun _ h => h.2
  let μ := volume.restrict (Ico (0:ℝ) T)
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ico])
  suffices h : Tendsto (fun z : ℕ × ℕ => ∫ t, ∑ i ∈ s,
      (f i z.1 t - f i z.2 t)^2 ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) by
    simpa only [integral_zero,μ] using h
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ => ∑ i ∈ s, (B i+B i)^2) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun z =>
      (Finset.measurable_fun_sum _ fun i _ => ((mf i z.1).sub (mf i z.2)).pow_const
        (2:ℕ)).aestronglyMeasurable
  · refine Eventually.of_forall fun z => Eventually.of_forall fun t => ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (bound i z.1 t) (bound i z.2 t))) 2
  unfold μ
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr (fun i : s => conv i))] with t ht
  have step (i : I) (hi : i ∈ s) : Tendsto
      (fun z : ℕ × ℕ => (f i z.1 t - f i z.2 t)^2) atTop (𝓝 0) := by
    obtain ⟨y,hy⟩ := ht ⟨i,hi⟩
    simpa using ((hy.comp fst).sub (hy.comp snd)).pow 2
  simpa using tendsto_finsetSum s step

end SpatialRDAttractor.Entry

