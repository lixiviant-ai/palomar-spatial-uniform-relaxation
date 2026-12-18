module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Filter Topology MeasureTheory

namespace SpatialRDAttractor.Entry

/-- Adding a vanishing constant and a vanishing multiple of an integrable
function preserves the limit of the integrals on a finite cylinder. -/
theorem presence_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {r : ℕ → Y → ℝ} {F : Y → ℝ} {a b : ℕ → ℝ} {L : ℝ}
    (hr : ∀ j, Integrable (r j) μ) (hf : Integrable F μ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hl : Tendsto (fun j => ∫ y, r j y ∂μ) atTop (𝓝 L)) :
    (∀ j, Integrable (fun y => r j y + a j + b j * F y) μ) ∧
      Tendsto (fun j => ∫ y, r j y + a j + b j * F y ∂μ) atTop (𝓝 L) := by
  have h (j : ℕ) : Integrable (fun y => r j y + a j) μ := (hr j).add (integrable_const (a j))
  refine ⟨fun j => (h j).add (hf.const_mul _), ?_⟩
  have t := (hl.add (ha.const_mul (μ.real Set.univ))).add (hb.mul_const (∫ y, F y ∂μ))
  rw [mul_zero, zero_mul, add_zero, add_zero] at t
  apply t.congr'
  filter_upwards with j
  rw [integral_add (h j) (hf.const_mul _), integral_add (hr j) (integrable_const _),
    integral_const, integral_const_mul, smul_eq_mul]

/-- Decay of the two error coefficients when the logarithmic scale dominates
the fixed-cutoff cost by a diverging factor. -/
theorem presence_coefficients {H K L : ℕ → ℝ} (hH : Tendsto H atTop atTop)
    (D lo hi C : ℝ) (n : ℕ) (hK : ∀ j, 1 ≤ K j)
    (hL : ∀ j : ℕ, ((j : ℝ) + 1) * K j ≤ L j) :
    Tendsto (fun j => K j / L j + 2 * (D / H j)) atTop (𝓝 0) ∧
    Tendsto (fun j => (3 + 2 / (lo * L j) * (2 * (1 + (n : ℝ)^2 * hi^2))) *
      (C * (Real.log (H j) / H j))) atTop (𝓝 0) := by
  have lower (j : ℕ) : (j : ℝ) + 1 ≤ L j :=
    (le_mul_of_one_le_right (by positivity) (hK j)).trans (hL j)
  have pos (j : ℕ) : 0 < L j := lt_of_lt_of_le (by positivity) (lower j)
  have tL : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun j => (le_add_of_nonneg_right zero_le_one).trans (lower j)) tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun j => K j / L j) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun j => div_nonneg (zero_le_one.trans (hK j)) (pos j).le) ?_
    intro j
    rw [div_le_div_iff₀ (pos j) (by positivity), one_mul, mul_comm]
    exact hL j
  constructor
  · simpa only [mul_zero, add_zero] using ratio.add
      (((tendsto_const_nhds (x := D)).div_atTop hH).const_mul 2)
  · have t := ((tendsto_const_nhds (x := 2 / lo)).div_atTop tL).mul_const
      (2 * (1 + (n : ℝ)^2 * hi^2))
    have s := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hH).const_mul C
    simpa only [Function.comp_def, id_eq, div_div, zero_mul, mul_zero, add_zero] using
      ((t.const_add 3).mul s)

end SpatialRDAttractor.Entry
