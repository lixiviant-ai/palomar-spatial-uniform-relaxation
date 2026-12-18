module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

/-- Extract once from the scalar sum of squared errors so that all
components converge along the same subsequence on the same full set. -/
theorem euler_sample_ae {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {u : ℕ → I → X → ℝ} {v : I → X → ℝ}
    (mu : ∀ j i, MemLp (u j i) 2 μ) (mv : ∀ i, MemLp (v i) 2 μ)
    (lim : ∀ i, Tendsto (fun j => ∫ z, (u j i z-v i z)^2 ∂μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂μ, ∀ i,
      Tendsto (fun j => u (σ j) i z) atTop (𝓝 (v i z)) := by
  let d := fun j z => ∑ i, (u j i z-v i z)^2
  have nn (j z) : 0 ≤ d j z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi (j i) : Integrable (fun z => (u j i z-v i z)^2) μ :=
    ((mu j i).sub (mv i)).integrable_sq
  have hd (j) : Integrable (d j) μ := integrable_finsetSum _ fun i _ => hi j i
  have l : Tendsto (fun j => ∫ z, d j z ∂μ) atTop (𝓝 0) := by
    have s : Tendsto (fun j => ∑ i, ∫ z, (u j i z-v i z)^2 ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => lim i)
    exact s.congr' (Eventually.of_forall fun j =>
      (integral_finsetSum Finset.univ (fun i _ => hi j i)).symm)
  have e : Tendsto (fun j => eLpNorm (d j - (0 : X → ℝ)) 1 μ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal l
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [sub_zero,eLpNorm_one_eq_lintegral_enorm (hd j).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hd j)]
    simp only [Real.norm_eq_abs,abs_of_nonneg (nn j _)]
  obtain ⟨σ,mono,ha⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero e).exists_seq_tendsto_ae
  refine ⟨σ,mono,?_⟩
  filter_upwards [ha] with z hz i
  have sq : Tendsto (fun j => (u (σ j) i z-v i z)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun j =>
      Finset.single_le_sum (f := fun k => (u (σ j) k z-v k z)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hz
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using sq.sqrt

end SpatialRDAttractor.Entry
