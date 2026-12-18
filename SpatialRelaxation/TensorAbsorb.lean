module

public import SpatialRelaxation.EulerAbsorb

@[expose] public section
namespace SpatialRDAttractor.Entry

/-- Absorb a tensor estimate without a prefactor of the ellipticity
lower bound. Rescaling each coefficient and shifting the defect by one
costs at most a factor of two in the final budget. -/
theorem tensor_absorb {S : Type*} [Fintype S] {d C : S → ℝ} {A M : ℝ}
    (dp : ∀ i, 0 < d i) (cp : ∀ i, 0 < C i) (an : 0 ≤ A) (mn : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ Y : ℝ) (J G B : S → ℝ), 0 < τ → 0 ≤ Y →
      (∀ i, 0 ≤ J i) → (∀ i, 0 ≤ G i) →
      (∀ i, B i ≤ τ*(C i*(1+Y+∑ j, G j))) →
      A*τ + M*(∑ i, J i) + (∑ i, B i) ≤
        K*(τ*(1+Y) + ∑ i, (J i + τ*d i*G i)) := by
  obtain ⟨K,kp,h⟩ := euler_absorb (C := fun i => C i / d i) dp
    (fun i => div_pos (cp i) (dp i)) an mn
  refine ⟨2*K,by positivity,?_⟩
  intro τ Y J G B tp yn jn gn bound
  have b (i) : B i ≤ τ*d i*(C i/d i*(1+Y+∑ j, G j)) := by
    rw [mul_assoc τ,← mul_assoc (d i),mul_div_cancel₀ _ (dp i).ne']
    exact bound i
  refine (h τ (1+Y) J G B tp (by positivity) jn gn b).trans ?_
  have s : 0 ≤ ∑ i, (J i + τ*d i*G i) :=
    Finset.sum_nonneg fun i _ => add_nonneg (jn i) (mul_nonneg (mul_pos tp (dp i)).le (gn i))
  rw [mul_comm 2 K,mul_assoc K 2]
  apply mul_le_mul_of_nonneg_left _ kp.le
  linarith only [s,mul_nonneg tp.le yn]

end SpatialRDAttractor.Entry
