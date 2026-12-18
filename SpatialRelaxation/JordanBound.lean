module

public import SpatialRelaxation.JordanFlow

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (ρ : ℝ) (k : ℕ)

theorem jordanPart_bound (c : ℂ) (hc : c.re ≤ -ρ)
    (hk : c.re = -ρ → jordanSize A c ≤ k+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : V,
      ‖jordanPart A c t x‖ ≤ C*((1+t)^k*exp (-ρ*t))*‖x‖ := by
  apply jordan_sum_bound (Finset.range (jordanSize A c))
    (fun m t x => jordanCoeff c m t • (((A-c • 1)^m) (jordanProj A c x)))
    (fun t => (1+t)^k*exp (-ρ*t)) (fun _ ht => by positivity)
  intro m hm
  refine jordan_term_bound (V := V) (((A-c • 1)^m) * jordanProj A c) (jordanCoeff c m)
    (fun t => (1+t)^k*exp (-ρ*t)) ?_
  obtain ⟨C,cp,h⟩ := jordan_scalar c ρ m k hc (fun e =>
    Nat.le_of_lt_succ ((Finset.mem_range.mp hm).trans_le (hk e)))
  refine ⟨C,cp,fun t ht => ?_⟩
  rw [← mul_assoc]
  exact h t ht

/-- Only the Jordan sizes on the boundary determine the polynomial factor. -/
theorem jordanFlow_bound
    (hc : ∀ c ∈ jordanSpectrum A, c.re ≤ -ρ)
    (hk : ∀ c ∈ jordanSpectrum A, c.re = -ρ → jordanSize A c ≤ k+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : V,
      ‖jordanFlow A t x‖ ≤ C*((1+t)^k*exp (-ρ*t))*‖x‖ :=
  jordan_sum_bound (jordanSpectrum A) (jordanPart A)
    (fun t => (1+t)^k*exp (-ρ*t)) (fun _ ht => by positivity)
    (fun c h => jordanPart_bound A ρ k c (hc c h) (hk c h))

end SpatialRDAttractor.Entry

