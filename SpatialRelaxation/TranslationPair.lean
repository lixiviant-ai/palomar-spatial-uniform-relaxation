module

public import SpatialRelaxation.TranslationTest
public import SpatialRelaxation.SobolevZero
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
open MeasureTheory Filter Set Topology Metric
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {f ψ : (Fin n → ℝ) → ℝ}

def WeakConstant (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :=
  ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∀ k, (∫ x, coordGradient ψ x k * f x) = 0

theorem WeakConstant.direction (h : WeakConstant U f) (hf : Integrable f volume)
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U)
    (v : Fin n → ℝ) : (∫ x, fderiv ℝ ψ x v * f x) = 0 := by
  have id (x) : fderiv ℝ ψ x v * f x =
      ∑ k, v k * (coordGradient ψ x k * f x) := by
    have hv : v = ∑ k, v k • (Pi.single k (1:ℝ) : Fin n → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [hv,map_sum,Finset.sum_mul]
    simp only [map_smul,smul_eq_mul,coordGradient,mul_assoc]
  have int (k) : Integrable (fun x => v k * (coordGradient ψ x k * f x)) volume := by
    have hc : Continuous (fun x => coordGradient ψ x k) :=
      (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨B,hB⟩ := (hk.fderiv_apply ℝ (Pi.single k 1)).exists_bound_of_continuous hc
    apply Integrable.const_mul
    apply (hf.norm.const_mul B).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  simp_rw [id]
  rw [integral_finsetSum _ (fun k _ => int k)]
  simp only [integral_const_mul,h ψ hs hk sub,mul_zero,Finset.sum_const_zero]

theorem WeakConstant.pair (h : WeakConstant U f) (hf : Integrable f volume)
    {x : Fin n → ℝ} {r : ℝ} (hu : ball x (3*r) ⊆ U)
    {v : Fin n → ℝ} (hv : ‖v‖ < r)
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (sub : tsupport ψ ⊆ ball x r) :
    (∫ y, ψ (y + v) * f y) = ∫ y, ψ y * f y := by
  let G := fun t : ℝ => ∫ y, ψ (y + t • v) * f y
  have zero (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) : HasDerivAt G 0 t := by
    let φ := fun y => ψ (y + t • v)
    have sm : ContDiff ℝ ∞ φ := hs.comp (contDiff_id.add contDiff_const)
    have kg : HasCompactSupport φ := hk.comp_homeomorph (Homeomorph.addRight _)
    have su : tsupport φ ⊆ U := by
      intro y hy
      have inside : y + t • v ∈ tsupport ψ :=
        tsupport_comp_subset_preimage (f := fun y => y + t • v) ψ (by fun_prop) hy
      have hb : ‖t • v‖ ≤ 2*r := by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (abs_lt.mpr ht).le hv.le (norm_nonneg _) (by norm_num)
      have a := dist_triangle y (y+t • v) x
      rw [dist_self_add_right] at a
      exact hu (mem_ball.mpr (by linarith [mem_ball.mp (sub inside)]))
    have eq (y) : fderiv ℝ φ y v = fderiv ℝ ψ (y + t • v) v := by
      have a := ((hs.differentiable (by simp) (y+t • v)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (t • v)))
      exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) a.fderiv
    have a := h.direction hf sm kg su v
    simp_rw [eq] at a
    exact a ▸ translate_deriv hf hs hk v t
  have a := isOpen_Ioo.is_const_of_deriv_eq_zero (f := G) isPreconnected_Ioo
    (fun t ht => (zero t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (zero t ht).deriv) (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)
    (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)
  simpa [G] using a

end SpatialRDAttractor.Entry

