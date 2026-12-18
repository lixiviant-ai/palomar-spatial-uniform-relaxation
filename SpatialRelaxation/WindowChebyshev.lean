module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set

namespace SpatialRDAttractor.Entry

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {τ : Measure T} {μ : Measure X} [IsProbabilityMeasure μ]

/-- If a test bounded above by one has a mean close to one, the set on
which it is at most a has small measure when a is strictly less than one. -/
theorem sliceChebyshev {F : X → ℝ} {D : Set X} {a : ℝ}
    (hf : Integrable F μ) (upper : ∀ᵐ x ∂μ, F x ≤ 1)
    (hd : MeasurableSet D) (small : ∀ᵐ x ∂μ.restrict D, F x ≤ a) :
    (1 - a) * μ.real D ≤ 1 - ∫ x, F x ∂μ := by
  have bound : (∫ x, D.indicator (fun _ => 1 - a) x ∂μ) ≤ ∫ x, 1 - F x ∂μ := by
    refine integral_mono_ae ((integrable_const _).indicator hd) ((integrable_const _).sub hf) ?_
    filter_upwards [upper, ae_imp_of_ae_restrict small] with x hx hs
    by_cases h : x ∈ D
    · rw [Set.indicator_of_mem h]
      exact sub_le_sub_left (hs h) _
    · rw [Set.indicator_of_notMem h]
      exact sub_nonneg.mpr hx
  rw [integral_indicator_const _ hd, smul_eq_mul, mul_comm, integral_sub (integrable_const _) hf]
    at bound
  simpa using bound

/-- Window version of Chebyshev's inequality. Apply the variance estimate
slice by slice and then use Fubini on the bad set and on its majorant. -/
theorem windowChebyshev [IsFiniteMeasure τ] {F g : T × X → ℝ}
    {D : Set (T × X)} {a C : ℝ}
    (hf : Measurable F) (range : ∀ᵐ z ∂τ.prod μ, F z ∈ Icc 0 1)
    (hg : Integrable g (τ.prod μ))
    (var : ∀ᵐ t ∂τ, (∫ x, (F (t,x) - ∫ y, F (t,y) ∂μ)^2 ∂μ) ≤ C * ∫ x, g (t,x) ∂μ)
    (mean : ∀ᵐ t ∂τ, 2*a ≤ ∫ x, F (t,x) ∂μ) (ha : 0 < a)
    (hd : MeasurableSet D) (small : ∀ᵐ z ∂(τ.prod μ).restrict D, F z ≤ a) :
    a^2 * (τ.prod μ).real D ≤ C * ∫ z, g z ∂τ.prod μ := by
  let W : T × X → ℝ := D.indicator (fun _ => a^2)
  have iw : Integrable W (τ.prod μ) := (integrable_const _).indicator hd
  have left : (∫ z, W z ∂τ.prod μ) = a^2 * (τ.prod μ).real D := by
    unfold W
    rw [integral_indicator_const _ hd, smul_eq_mul, mul_comm]
  rw [← left, integral_prod _ iw, integral_prod _ hg, ← integral_const_mul]
  refine integral_mono_ae iw.integral_prod_left (hg.integral_prod_left.const_mul _) ?_
  filter_upwards [var, mean, Measure.ae_ae_of_ae_prod range, iw.prod_right_ae,
    Measure.ae_ae_of_ae_prod (ae_imp_of_ae_restrict small)] with t hv hm hr hw hs
  let m := ∫ y, F (t,y) ∂μ
  have im : Integrable (fun x => (F (t,x) - m)^2) μ := by
    have hF : Measurable (fun x => F (t,x)) := hf.comp (measurable_const.prodMk measurable_id)
    refine (integrable_const ((1 + |m|)^2)).mono'
      ((hF.sub measurable_const).pow_const _).aestronglyMeasurable ?_
    filter_upwards [hr] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add_left (by rw [abs_of_nonneg hx.1]; exact hx.2) _)
  refine le_trans (integral_mono_ae hw im ?_) hv
  filter_upwards [hs] with x hx
  change W (t,x) ≤ (F (t,x) - m)^2
  unfold W
  by_cases h : (t,x) ∈ D
  · rw [Set.indicator_of_mem h]
    have hm' : 2*a ≤ m := hm
    have hle : a ≤ m - F (t,x) := by linarith [hx h]
    rw [← neg_sub (m), neg_sq]
    exact pow_le_pow_left₀ ha.le hle _
  · rw [Set.indicator_of_notMem h]
    exact sq_nonneg _

end SpatialRDAttractor.Entry
