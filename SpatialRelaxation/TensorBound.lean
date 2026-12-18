module

public import SpatialRelaxation.TensorBoundCore
public import SpatialRelaxation.Weak

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*} [Fintype S] {lo hi : ℝ} {A : S → Fin n → Fin n → ℝ}

/-- Bound the flux in one spatial direction, uniformly over all species
and admissible diffusion tensors. The product norms are sup norms. -/
theorem Elliptic.norm_diffusion (h : Elliptic lo hi A)
    (g : Fin n → S → ℝ) (k : Fin n) :
    ‖diffusion A g k‖ ≤ (n : ℝ) * hi * ‖g‖ := by
  have hp := h.positive.le.trans h.ordered
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  unfold diffusion
  calc
    _ ≤ ∑ l, ‖A i k l * g l i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, hi * ‖g‖ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul]
      exact mul_le_mul (by rw [Real.norm_eq_abs]; exact h.coeff_le i k l)
        ((norm_le_pi_norm (g l) i).trans (norm_le_pi_norm g l)) (norm_nonneg _) hp
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- Choose the flux constant once before supplying the tensor or the field. -/
theorem uniform_diffusion_bound (n : ℕ) (S : Type*) [Fintype S] (lo hi : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : S → Fin n → Fin n → ℝ, Elliptic lo hi A →
      ∀ (g : Fin n → S → ℝ) (k : Fin n), ‖diffusion A g k‖ ≤ C * ‖g‖ := by
  refine ⟨max 0 ((n : ℝ) * hi), le_max_left _ _, ?_⟩
  exact fun _ h g k => (h.norm_diffusion g k).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end SpatialRDAttractor.Entry
