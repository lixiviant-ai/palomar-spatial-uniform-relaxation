module

public import SpatialRelaxation.DissipationLimit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Identification of the reaction equilibria selected by low-dissipation slices. -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SpatialRDAttractor.Entry

variable {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {N : Network S E}
    {q z : S → ℝ} {u : ℕ → X → S → ℝ}

/-- Extract a single subsequence of spatial profiles converging pointwise
almost everywhere in every coordinate, including the zero coordinates. -/
theorem slice_constant_subseq
    (iu : ∀ j i, Integrable (fun x => u j x i) μ)
    (l : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun j => u (σ j) x) atTop (𝓝 z) := by
  let d := fun j x => ∑ i, |u j x i - z i|
  have hn (j x) : 0 ≤ d j x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h (j i) : Integrable (fun x => |u j x i - z i|) μ :=
    ((iu j i).sub (integrable_const _)).abs
  have hi (j) : Integrable (d j) μ := integrable_finsetSum _ fun i _ => h j i
  have hd : Tendsto (fun j => ∫ x, d j x ∂μ) atTop (𝓝 0) := by
    have hs : Tendsto (fun j => ∑ i, ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => l i)
    exact hs.congr' (Eventually.of_forall fun j =>
      (integral_finsetSum Finset.univ (fun i _ => h j i)).symm)
  have he : Tendsto (fun j => eLpNorm (d j - (0 : X → ℝ)) 1 μ) atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_ofReal hd
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (hi j).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hi j)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn j _)]
  obtain ⟨σ,mono,ha⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero he).exists_seq_tendsto_ae
  refine ⟨σ,mono,?_⟩
  filter_upwards [ha] with x hx
  apply tendsto_pi_nhds.mpr
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun j => abs_nonneg _) (fun j =>
    Finset.single_le_sum (f := fun k => |u (σ j) x k - z k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ i)) hx

/-- Vanishing integrated dissipation and convergence in spatial L¹ to a
nonnegative constant force equality of the normalized activities on every
reaction. Lower semicontinuity allows the constant to lie on a proper face. -/
theorem edge_limit (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i)
    (mu : ∀ j, Measurable (u j)) (iu : ∀ j i, Integrable (fun x => u j x i) μ)
    (l : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0))
    (loss : Tendsto (fun j => ∫⁻ x, N.extendedDissipation q (u j x) ∂μ) atTop (𝓝 0)) :
    N.EdgeEqual z q := by
  obtain ⟨σ,mono,ha⟩ := slice_constant_subseq iu l
  have hc := N.extendedDissipation_lsc hq
  let f := fun j x => N.extendedDissipation q (u (σ j) x)
  have hm (j) : AEMeasurable (f j) μ := (hc.measurable.comp (mu _)).aemeasurable
  have h : (∫⁻ _x : X, N.extendedDissipation q z ∂μ) ≤ 0 := by
    refine (lintegral_mono_ae ?_).trans
      ((lintegral_liminf_le' (u := atTop) hm).trans (loss.comp mono.tendsto_atTop).liminf_eq.le)
    filter_upwards [ha] with x hx
    exact (hc.le_liminf z).trans hx.liminf_le_liminf_comp
  rw [lintegral_const, measure_univ, mul_one] at h
  exact N.defectEdge hq hz (ENNReal.ofReal_eq_zero.mp
    (le_antisymm ((N.extendedDissipation_root hq hz).trans h) (by simp)))

end SpatialRDAttractor.Entry

