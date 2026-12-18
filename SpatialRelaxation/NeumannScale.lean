module

public import SpatialRelaxation.NeumannSobolev

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- Uniform gain at any positive upper bound for the two L² norms. -/
theorem sobolev_gain (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U) :
    ∃ C : ℝ, 0 < C ∧ ∀ v a, SobolevGradient (domainMeasure U) v a →
      ∀ R : ℝ, 0 < R → (∫ x, (v x)^2 ∂domainMeasure U) ≤ R^2 →
      (∫ x, ∑ i, (a x i)^2 ∂domainMeasure U) ≤ R^2 →
      Integrable (fun x => |v x| ^ gainPower n) (domainMeasure U) ∧
      (∫ x, |v x| ^ gainPower n ∂domainMeasure U) ≤ C * R ^ gainPower n := by
  obtain ⟨C,hC,t⟩ := unit_sobolev_gain op bd ne lip
  refine ⟨C,hC,?_⟩
  intro v a h R hp m g
  have aux {x : ℝ} (hx : x ≤ R^2) : (R⁻¹)^2*x ≤ 1 := by
    rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hx
  have mass : (∫ x, (R⁻¹*v x)^2 ∂domainMeasure U) ≤ 1 := by
    simp only [mul_pow,integral_const_mul]
    exact aux m
  have grad : (∫ x, ∑ i, (R⁻¹*a x i)^2 ∂domainMeasure U) ≤ 1 := by
    simp only [mul_pow,← Finset.mul_sum,integral_const_mul]
    exact aux g
  obtain ⟨i,b⟩ := t _ _ (h.scale R⁻¹) mass grad
  have eq : (fun x => |v x| ^ gainPower n) =
      fun x => R ^ gainPower n * |R⁻¹*v x| ^ gainPower n := by
    funext x
    rw [← Real.mul_rpow hp.le (abs_nonneg _),abs_mul,abs_of_pos (inv_pos.mpr hp),
      mul_inv_cancel_left₀ hp.ne']
  rw [eq,integral_const_mul,mul_comm C]
  exact ⟨i.const_mul _,mul_le_mul_of_nonneg_left b (by positivity)⟩

end SpatialRDAttractor.Entry

