module

public import SpatialRelaxation.Entropy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Changing the equilibrium reference in the integrated relative entropy. -/

@[expose] public section

open MeasureTheory Real Set

namespace SpatialRDAttractor

variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {q : S → ℝ} {u : Ω → S → ℝ}

/-- Finite relative entropy on finite volume controls every species mass. -/
theorem entropy_integrable_coord (hq : ∀ i, 0 < q i) (hu : AEMeasurable u μ)
    (hz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i) (he : Integrable (fun x => entropy q (u x)) μ)
    (i : S) : Integrable (fun x => u x i) μ := by
  have hm : AEMeasurable (fun x => u x i) μ :=
    (measurable_pi_apply i).comp_aemeasurable hu
  refine (he.add (integrable_const (q i * (exp 1 - 1)))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hz] with x hx
  have h : rel (q i) (u x i) ≤ entropy q (u x) :=
    Finset.single_le_sum (f := fun j => rel (q j) (u x j))
      (fun j _ => rel_nonneg (hx j) (hq j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]
  exact (by simpa using rel_dual (hx i) (hq i) 1 :
    u x i ≤ rel (q i) (u x i) + q i * (exp 1 - 1)).trans (add_le_add_left h _)

/-- The exact affine correction for a change of reference. The logarithms
are expanded only for nonzero species, so this also holds on boundary faces. -/
theorem tilt_entropy (hq : ∀ i, 0 < q i) (w z : S → ℝ) :
    entropy (Network.tilt q w) z =
      entropy q z - (∑ i, w i * z i) + ∑ i, (Network.tilt q w i - q i) := by
  unfold entropy Network.tilt
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : z i = 0
  · simp [rel, hz]
  · unfold rel
    rw [log_div hz (mul_pos (hq i) (exp_pos (w i))).ne', log_div hz (hq i).ne',
      log_mul (hq i).ne' (exp_pos _).ne', log_exp]
    ring

theorem tilt_integrable (hq : ∀ i, 0 < q i) (hu : AEMeasurable u μ)
    (hz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i) (he : Integrable (fun x => entropy q (u x)) μ)
    (w : S → ℝ) : Integrable (fun x => entropy (Network.tilt q w) (u x)) μ := by
  simp only [tilt_entropy hq]
  exact (he.sub (integrable_finsetSum _ fun i _ =>
    (entropy_integrable_coord hq hu hz he i).const_mul (w i))).add (integrable_const _)

/-- Changing the reference commutes with spatial integration. The constant
term is weighted by the full volume, so normalization is unnecessary. -/
theorem tilt_integral (hq : ∀ i, 0 < q i) (hu : AEMeasurable u μ)
    (hz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i) (he : Integrable (fun x => entropy q (u x)) μ)
    (w : S → ℝ) :
    (∫ x, entropy (Network.tilt q w) (u x) ∂μ) =
      (∫ x, entropy q (u x) ∂μ) - (∑ i, w i * (∫ x, u x i ∂μ)) +
        μ.real univ * ∑ i, (Network.tilt q w i - q i) := by
  have hi (i) (_ : i ∈ (Finset.univ : Finset S)) : Integrable (fun x => w i * u x i) μ :=
    (entropy_integrable_coord hq hu hz he i).const_mul (w i)
  have hs := integrable_finsetSum _ hi
  simp only [tilt_entropy hq]
  have hd : Integrable (fun x => entropy q (u x) - ∑ i, w i * u x i) μ := he.sub hs
  rw [integral_add hd (integrable_const _), integral_sub he hs,
    integral_finsetSum _ hi, integral_const, smul_eq_mul]
  simp only [integral_const_mul]

end SpatialRDAttractor

