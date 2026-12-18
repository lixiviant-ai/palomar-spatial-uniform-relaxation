module

public import SpatialRelaxation.SobolevDefs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {μ : Measure (Fin n → ℝ)} {f ψ : (Fin n → ℝ) → ℝ}

/-- Differentiate a translated test, keeping the merely integrable weight fixed. -/
theorem translate_deriv (hf : Integrable f μ)
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ y, ψ (y + r • v) * f y ∂μ)
      (∫ y, fderiv ℝ ψ (y + t • v) v * f y ∂μ) t := by
  have hc : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B,hB⟩ := (hk.fderiv_apply ℝ v).exists_bound_of_continuous hc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hs.continuous
  have meas (r : ℝ) : AEStronglyMeasurable (fun y => ψ (y + r • v) * f y) μ :=
    (hs.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have h₀ : Integrable (fun y => ψ (y + t • v) * f y) μ := by
    apply (hf.norm.const_mul C).mono' (meas t)
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => ψ (y + r • v) * f y)
    (F' := fun r y => fderiv ℝ ψ (y + r • v) v * f y)
    (univ_mem : univ ∈ 𝓝 t) (Eventually.of_forall meas) h₀
    ((hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ?_ (hf.norm.const_mul B) ?_).2
  · exact ae_of_all _ fun x r _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · refine ae_of_all _ fun x r _ => ?_
    have line : HasDerivAt (fun a : ℝ => x + a • v) v r := by
      simpa using (((hasDerivAt_id' r).smul_const v).const_add x)
    exact (((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r line).mul_const (f x))

end SpatialRDAttractor.Entry

