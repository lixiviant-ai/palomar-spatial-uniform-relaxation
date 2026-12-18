module

public import SpatialRelaxation.CapUniform
public import SpatialRelaxation.CapIntegral
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory Real Filter Topology Set

namespace SpatialRDAttractor.Entry

variable {L X : Type*} [Fintype L]

/-- Label probabilities may depend on the samples. Only normalization
and nonnegativity are needed to transfer the uniform estimate. -/
theorem weighted_cap_uniform [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (H w : L → X → ℝ) (hc : ∀ i, ContinuousOn (H i) K)
    (hp : ∀ i, ∀ x ∈ K, 0 < H i x) (nn : ∀ i, ∀ x ∈ K, 0 ≤ w i x)
    (one : ∀ x ∈ K, ∑ i, w i x = 1) :
    TendstoUniformlyOn (fun δ x => ∑ i, w i x * capValue δ (H i x))
      (fun _ => 1) (𝓝[>] 0) K := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε he
  have all := eventually_all.mpr fun i =>
    Metric.tendstoUniformlyOn_iff.mp (cap_uniform hk (hc i) (hp i)) (ε/2) (half_pos he)
  filter_upwards [all] with δ hd x hx
  have b (i) : |1 - capValue δ (H i x)| ≤ ε/2 := by
    have a := hd i x hx
    rw [Real.dist_eq] at a
    exact a.le
  rw [Real.dist_eq,← one x hx,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i => w i x * (ε/2)) fun i _ => ?_)) ?_
  · rw [show w i x - w i x * capValue δ (H i x) =
      w i x * (1 - capValue δ (H i x)) by ring, abs_mul, abs_of_nonneg (nn i x hx)]
    exact mul_le_mul_of_nonneg_left (b i) (nn i x hx)
  · rw [← Finset.sum_mul, one x hx,one_mul]
    exact half_lt_self he

/-- The start limit for all positive real cap scales. Each weight
includes the product cutoff and its share of the label probabilities.
The correction is not multiplied by the other samples' cutoffs. -/
theorem weighted_cap_limit [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {k : ℕ} (θ : X → ℝ) (H w : L → (Fin k → X) → ℝ) (U : ℝ)
    (mh : ∀ i, Measurable (H i))
    (iw : ∀ i, Integrable (w i) (Measure.pi (fun _ : Fin k => μ)))
    (pos : ∀ i, ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ),
      w i x ≠ 0 → 0 < H i x ∧ H i x ≤ 1)
    (total : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), ∑ i, w i x = ∏ a, θ (x a)) :
    Tendsto (fun δ => (∑ i, ∫ x, w i x * capValue δ (H i x) ∂Measure.pi (fun _ : Fin k => μ))
      - U / (1+|log δ|)) (𝓝[>] 0) (𝓝 ((∫ x, θ x ∂μ)^k)) := by
  let ν := Measure.pi (fun _ : Fin k => μ)
  have step (i) : Tendsto (fun δ => ∫ x, w i x * capValue δ (H i x) ∂ν)
      (𝓝[>] 0) (𝓝 (∫ x, w i x ∂ν)) := by
    simpa only [zero_div,sub_zero] using cap_integral_limit ν (H i) (w i) 0
      (mh i) (iw i) (pos i)
  have mass : (∑ i, ∫ x, w i x ∂ν) = (∫ x, θ x ∂μ)^k := by
    rw [← integral_finsetSum _ (fun i _ => iw i),integral_congr_ae total,
      integral_fintype_prod_eq_prod (μ := fun _ : Fin k => μ) (fun _ => θ)]
    simp
  have h := tendsto_finsetSum Finset.univ fun i _ => step i
  rw [mass] at h
  simpa only [sub_zero] using h.sub ((tendsto_const_nhds (x := U)).div_atTop cap_normalizer_top)

end SpatialRDAttractor.Entry
