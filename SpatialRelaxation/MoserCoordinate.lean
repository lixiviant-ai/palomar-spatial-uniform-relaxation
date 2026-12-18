module

public import SpatialRelaxation.MoserLimit
public import SpatialRelaxation.MoserSlice

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Dyadic estimates for the sum of the species moments give a
single exceptional null set for the coordinate bounds. -/
theorem moser_coordinate {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {q : S → ℝ} {u : (Fin n → ℝ) → S → ℝ} {R K : ℝ}
    (mu : Measurable u) (ub : ∀ᵐ x ∂domainMeasure U, ‖u x‖ ≤ R) (kp : 0 ≤ K)
    (mom : ∀ j : ℕ, powerMass U q u (2^j) ≤ K^(2^j : ℕ)) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, |u x i-q i| ≤ K := by
  refine ae_all_iff.mpr fun i => ?_
  have mf : Measurable (fun x => u x i-q i) :=
    ((measurable_pi_apply i).comp mu).sub_const _
  refine moser_limit kp mf ?_ ?_
  · intro j
    have ma : Measurable (fun x => |u x i-q i|^(2^j : ℕ)) :=
      (continuous_abs.measurable.comp mf).pow_const _
    refine (integrable_const ((R+|q i|)^(2^j : ℕ))).mono' ma.aestronglyMeasurable ?_
    filter_upwards [ub] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hi := (norm_le_pi_norm (u x) i).trans hx
    rw [Real.norm_eq_abs] at hi
    exact (abs_sub _ _).trans (add_le_add hi le_rfl)
  intro j
  refine le_trans ?_ (mom j)
  unfold powerMass
  exact Finset.single_le_sum (f := fun k => ∫ x, |u x k-q k|^(2^j : ℕ) ∂domainMeasure U)
    (fun _ _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

end SpatialRDAttractor.Entry

