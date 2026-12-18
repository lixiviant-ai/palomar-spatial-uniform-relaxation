module

public import SpatialRelaxation.UniformDistance

@[expose] public section

open MeasureTheory Real

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {q : S → ℝ} {B C : ℝ}

/-- Use the target profile as the parameter in the square-root Young
inequality. The coefficient works uniformly even where that profile exceeds one. -/
theorem jordan_distance (hq : ∀ i, 0 < q i) (hb : 0 ≤ B) (cp : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ) (ρ t ε : ℝ), 0 ≤ t → 0 < ε →
      ∀ z : (Fin n → ℝ) → S → ℝ, SpatialFlow.Slice U z →
      Integrable (fun x => entropy q (z x)) (domainMeasure U) →
      (∫ x, entropy q (z x) ∂domainMeasure U) ≤ B →
      (∫ x, entropy q (z x) ∂domainMeasure U) ≤ ε^2*C*(1+t)^(2*k)*exp (-(2*ρ)*t) →
      (∑ i, ∫ x, |z x i-q i| ∂domainMeasure U) ≤ D*(ε*((1+t)^k*exp (-ρ*t))) := by
  have qp : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => (hq i).le
  refine ⟨B+2*C+∑ i, q i,by positivity,?_⟩
  intro k ρ t ε tp ep z sl fin bound sharp
  let a := ε*((1+t)^k*exp (-ρ*t))
  have ap : 0 < a := by unfold a; positivity
  let E := ∫ x, entropy q (z x) ∂domainMeasure U
  have e : E ≤ C*a^2 := by
    unfold a
    rw [mul_pow,mul_pow,← pow_mul,mul_comm k 2,sq (exp _),← exp_add,
      show -ρ*t + -ρ*t = -(2*ρ)*t by ring]
    exact sharp.trans_eq (by ring)
  have l : E ≤ (B+C)*a := by
    rw [add_mul]
    rcases le_total a 1 with h|h
    · exact le_add_of_nonneg_of_le (by positivity) (e.trans
        (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right ap.le h) cp.le))
    · exact le_add_of_le_of_nonneg (bound.trans (le_mul_of_one_le_right hb h)) (by positivity)
  let f : SpatialFlow S n := ⟨0,0,z,fun _ => z,0⟩
  apply (mul_le_mul_iff_right₀ ap).mp
  refine (SpatialFlow.energy_distance (f := f) (t := 0) ap hq sl fin).trans ?_
  change (a+1)*E + a^2 * (∑ i, q i) ≤ a*((B+2*C+∑ i, q i)*a)
  linarith only [e,mul_le_mul_of_nonneg_left l ap.le]

end SpatialRDAttractor.Entry
