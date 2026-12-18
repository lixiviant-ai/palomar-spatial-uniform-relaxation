module

public import SpatialRelaxation.EntropyEndpoint

@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace SpatialRDAttractor.Entry

theorem euler_entropy_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Type*} [Fintype S] {u : ℕ → X → S → ℝ} {v : X → S → ℝ} {q : S → ℝ} {B : ℝ}
    (hq : ∀ i, 0 < q i) (mu : ∀ j, Measurable (u j))
    (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (fin : ∀ j, Integrable (fun x => entropy q (u j x)) μ)
    (bd : ∀ j, (∫ x, entropy q (u j x) ∂μ) ≤ B)
    (mv : Measurable v) (nv : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i)
    (cv : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Integrable (fun x => entropy q (v x)) μ ∧ (∫ x, entropy q (v x) ∂μ) ≤ B := by
  let g := fun j x => ENNReal.ofReal (entropy q (u j x))
  have c := continuous_entropy hq
  have mg : ∀ j, Measurable (g j) :=
    fun j => (c.measurable.comp (mu j)).ennreal_ofReal
  have pos (y : S → ℝ) (hy : ∀ i, 0 ≤ y i) : 0 ≤ entropy q y :=
    Finset.sum_nonneg fun i _ => rel_nonneg (hy i) (hq i)
  have bp := (integral_nonneg_of_ae (f := fun x => entropy q (u 0 x)) ((nn 0).mono fun _ h => pos _ h)).trans (bd 0)
  have bound : (∫⁻ x, ENNReal.ofReal (entropy q (v x)) ∂μ) ≤ ENNReal.ofReal B := by
    refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) mg).trans ?_)
    · filter_upwards [cv] with x hx
      exact (ENNReal.tendsto_ofReal ((c.tendsto _).comp hx)).liminf_eq.symm.le
    · refine liminf_le_of_frequently_le' (Eventually.of_forall fun j => ?_).frequently
      unfold g
      rw [← ofReal_integral_eq_lintegral_ofReal (fin j) ((nn j).mono fun _ h => pos _ h)]
      exact ENNReal.ofReal_le_ofReal (bd j)
  have a := integrable_toReal_of_lintegral_ne_top
    (c.measurable.comp mv).ennreal_ofReal.aemeasurable (bound.trans_lt ENNReal.ofReal_lt_top).ne
  have i : Integrable (fun x => entropy q (v x)) μ :=
    a.congr (nv.mono fun _ h => ENNReal.toReal_ofReal (pos _ h))
  refine ⟨i,(ENNReal.ofReal_le_ofReal_iff bp).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal i (nv.mono fun _ h => pos _ h)]
  exact bound

end SpatialRDAttractor.Entry
