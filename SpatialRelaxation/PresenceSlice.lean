module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SpatialRDAttractor.Entry

/-- A summable subsequence of nonnegative space-time costs vanishes on almost
every time slice after integration in space. The same full-measure time set
supports all integrable slices, including indices outside the subsequence. -/
theorem presence_slice {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {μ : Measure T} {ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {g : ℕ → T × X → ℝ} {s : ℕ → ℕ}
    (hg : ∀ j, Integrable (g j) (μ.prod ν))
    (hn : ∀ j, ∀ᵐ z ∂μ.prod ν, 0 ≤ g j z)
    (hs : Summable (fun j => ∫ z, g (s j) z ∂μ.prod ν)) :
    ∀ᵐ t ∂μ, Tendsto (fun j => ∫ x, g (s j) (t, x) ∂ν) atTop (𝓝 0) ∧
      ∀ j, Integrable (fun x => g j (t, x)) ν := by
  let f (j : ℕ) (t : T) := ∫ x, g (s j) (t, x) ∂ν
  have eq (j : ℕ) :
      eLpNorm (f j) 1 μ = ENNReal.ofReal (∫ z, g (s j) z ∂μ.prod ν) := by
    have hf : Integrable (f j) μ := (hg (s j)).integral_prod_left
    rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hf, integral_prod _ (hg (s j))]
    apply congrArg ENNReal.ofReal
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod (hn (s j))] with t ht
    exact Real.norm_of_nonneg (integral_nonneg_of_ae ht)
  have finite : ∑' j, eLpNorm (f j) 1 μ ≠ ∞ := by
    simp_rw [eq]
    exact hs.tsum_ofReal_ne_top
  have slices : ∀ᵐ t ∂μ, ∀ j, Integrable (fun x => g j (t, x)) ν :=
    ae_all_iff.mpr fun j => (hg j).prod_right_ae
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl finite, slices] with t ht hslice
  exact ⟨ht.of_norm.tendsto_atTop_zero, hslice⟩

end SpatialRDAttractor.Entry
