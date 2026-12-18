module

public import SpatialRelaxation.SobolevPass

/-! Moving the distributional presence identity between normalized
domain volume and the ambient space. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}

/-- Zero extension is integrable and retains the vanishing distributional
derivative against every interior test. No statement is made across the boundary. -/
theorem presence_extend (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (fi : Integrable f (domainMeasure U))
    (ht : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∀ k, (∫ x, coordGradient ψ x k * f x ∂domainMeasure U) = 0) :
    Integrable (U.indicator f) volume ∧
    ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∀ k, (∫ x, coordGradient ψ x k * U.indicator f x ∂volume) = 0 := by
  have h₁ := (op.measure_pos volume ne).ne'
  have h₂ : volume U ≠ ⊤ := bd.measure_lt_top.ne
  constructor
  · exact (integrable_indicator_iff op.measurableSet).mpr
      ((integrable_inv_smul_measure h₁ h₂).mp fi)
  intro ψ hs hk sub k
  have hh := ht ψ hs hk sub k
  rw [domainMeasure, integral_smul_measure, smul_eq_mul] at hh
  have hp := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr h₂) (ENNReal.inv_ne_top.mpr h₁)
  have eq : (fun x => coordGradient ψ x k * U.indicator f x) =
      U.indicator (fun x => coordGradient ψ x k * f x) := by
    funext x
    by_cases hx : x ∈ U <;> simp [indicator, hx]
  rw [eq, integral_indicator op.measurableSet]
  exact (mul_eq_zero.mp hh).resolve_left hp.ne'

/-- Constancy of the zero extension within the domain implies constancy
of the original profile for normalized volume. -/
theorem presence_restrict_constant (op : IsOpen U)
    (h : ∃ c : ℝ, ∀ᵐ x ∂volume.restrict U, U.indicator f x = c) :
    ∃ c : ℝ, ∀ᵐ x ∂domainMeasure U, f x = c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [domainSupport op, Measure.ae_smul_measure hc (volume U)⁻¹] with x hx he
  exact (indicator_of_mem hx f).symm.trans he

end SpatialRDAttractor.Entry

