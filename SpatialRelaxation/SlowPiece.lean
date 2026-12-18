module

public import SpatialRelaxation.SlowCoefficient

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} {c : ℂ} {α ρ : ℝ}

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem cost_nonneg (α : ℝ) (v : ℝ → V) : 0 ≤ weightedCost α v :=
  integral_nonneg fun _ => by positivity

theorem primary_bounds (hc : c ∈ jordanSpectrum A)
    (gap : ρ < α) (spec : c.re = -ρ ∨ c.re < -α) :
    ∃ C : ℝ, 0 < C ∧ ∀ v y : ℝ → V, WeightedPath A α v y →
      let x := if c.re = -ρ then primaryStart A c v (y 0) else 0
      ‖x - (if c.re = -ρ then primary A c (y 0) else 0)‖ ≤ C*weightedCost α v ∧
      ∀ t : ℝ, 0 < t → ‖primary A c (y t) - jordanOperator A t x‖ ≤
        C*exp (-α*t)*(‖y 0‖ + weightedCost α v) := by
  rcases spec with slow|fast
  · have sg : -α < c.re := by linarith
    obtain ⟨C,cp,b⟩ := jordanPart_backward A α c sg
    refine ⟨C,cp,?_⟩
    intro v y h
    simp only [ite_eq_left slow]
    constructor
    · simpa [primaryStart] using (h.tail_estimate hc cp b (le_refl 0)).2
    intro t tp
    rw [h.primary_identity hc sg tp,norm_neg]
    exact (h.tail_estimate hc cp b tp.le).2.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
  obtain ⟨C,cp,b⟩ := jordanPart_bound A α 0 c fast.le (fun e => (fast.ne e).elim)
  simp only [pow_zero,one_mul] at b
  refine ⟨C,cp,?_⟩
  intro v y h
  have ne : c.re ≠ -ρ := by linarith
  simp only [ite_eq_right ne,sub_zero,norm_zero,map_zero]
  refine ⟨mul_nonneg cp.le (cost_nonneg α v),?_⟩
  intro t tp
  have tail := (h.estimate (t := t) hc cp (S := Ioc 0 t)
    (fun _ hs => hs.1) measurableSet_Ioc (fun _ hs => b _ (sub_nonneg.mpr hs.2))).2
  rw [h.projected c tp,primary_left A hc,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (b t tp.le _) tail)

end SpatialRDAttractor.Entry

