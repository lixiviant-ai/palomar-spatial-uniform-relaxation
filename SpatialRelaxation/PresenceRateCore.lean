module

public import SpatialRelaxation.PresenceLog
public import SpatialRelaxation.Weak
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Ambient derivatives for products in the spatial presence test. -/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {z : S → ℝ} {W φ : (S → ℝ) → ℝ}
    {i : S} {g : ℝ → ℝ}

private theorem line_zero (x v : S → ℝ) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

private theorem alongScalar (hw : ContDiff ℝ ∞ W) (x v : S → ℝ) :
    HasDerivAt (fun t : ℝ => W (x + t • v)) (fderiv ℝ W x v) 0 := by
  exact ((hw.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_zero x v) (by simp))

private theorem alongDerivative (hw : ContDiff ℝ ∞ W) (x v w : S → ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ W (x + t • v) w) (fderiv ℝ (fderiv ℝ W) x v w) 0 := by
  have hh := ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h := (hh.comp_hasDerivAt_of_eq 0 (line_zero x v) (by simp)).clm_apply
    (hasDerivAt_const (0:ℝ) w)
  rw [map_zero, add_zero] at h
  exact h

omit [Fintype S] in
private theorem coordLine (x v : S → ℝ) (i : S) :
    HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))

theorem presence_fderiv (hw : ContDiff ℝ ∞ W) (hφ : ContDiff ℝ ∞ φ)
    (heq : φ =ᶠ[𝓝 z] fun u => W u * g (u i)) (hg : ContDiffAt ℝ ∞ g (z i))
    (v : S → ℝ) :
    fderiv ℝ φ z v = fderiv ℝ W z v * g (z i) + W z * (deriv g (z i) * v i) := by
  have hd := (hg.differentiableAt (by simp)).hasDerivAt.comp_of_eq 0 (coordLine z v i) (by simp)
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using (line_zero z v).continuousAt.tendsto
  apply (alongScalar hφ z v).unique
  apply HasDerivAt.congr_of_eventuallyEq _ (heq.comp_tendsto ht)
  simpa only [Function.comp_def, zero_smul, add_zero] using! (alongScalar hw z v).fun_mul hd

theorem presence_hessian (hw : ContDiff ℝ ∞ W) (hφ : ContDiff ℝ ∞ φ)
    (heq : φ =ᶠ[𝓝 z] fun u => W u * g (u i))
    (hg : ∀ᶠ x in 𝓝 (z i), ContDiffAt ℝ ∞ g x) (v w : S → ℝ) :
    fderiv ℝ (fderiv ℝ φ) z v w =
      fderiv ℝ (fderiv ℝ W) z v w * g (z i) +
      fderiv ℝ W z w * (deriv g (z i) * v i) +
      (fderiv ℝ W z v * (deriv g (z i) * w i) +
       W z * (deriv (deriv g) (z i) * v i * w i)) := by
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa using (line_zero z v).continuousAt.tendsto
  have htg := ((continuous_apply i).tendsto z).comp ht
  have h0 := hg.self_of_nhds
  have hd := (h0.differentiableAt (by simp)).hasDerivAt.comp_of_eq 0 (coordLine z v i) (by simp)
  have hg' : ContDiffAt ℝ 1 (deriv g) (z i) := h0.derivWithin (by simp)
  have hd' := (hg'.differentiableAt one_ne_zero).hasDerivAt.comp_of_eq 0
    (coordLine z v i) (by simp)
  apply (alongDerivative hφ z v w).unique
  have hh : (fun t : ℝ => fderiv ℝ φ (z + t • v) w) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ W (z + t • v) w * g ((z + t • v) i) +
        W (z + t • v) * (deriv g ((z + t • v) i) * w i)) := by
    filter_upwards [ht.eventually heq.eventuallyEq_nhds, htg.eventually hg] with t h ht'
    exact presence_fderiv hw hφ h ht' w
  apply HasDerivAt.congr_of_eventuallyEq _ hh
  simpa only [Function.comp_apply, zero_smul, add_zero] using
    ((alongDerivative hw z v w).fun_mul hd).fun_add
      ((alongScalar hw z v).fun_mul (hd'.mul_const (w i)))

theorem square_fderiv (hw : ContDiff ℝ ∞ W) (z v : S → ℝ) :
    fderiv ℝ (fun u => W u ^ 2) z v = 2 * W z * fderiv ℝ W z v := by
  apply (alongScalar (hw.pow 2) z v).unique
  simpa using (alongScalar hw z v).fun_pow 2

theorem square_hessian (hw : ContDiff ℝ ∞ W) (z v w : S → ℝ) :
    fderiv ℝ (fderiv ℝ (fun u => W u ^ 2)) z v w =
      2 * fderiv ℝ W z v * fderiv ℝ W z w + 2 * W z * fderiv ℝ (fderiv ℝ W) z v w := by
  apply (alongDerivative (hw.pow 2) z v w).unique
  simp_rw [square_fderiv hw]
  simpa using ((alongScalar hw z v).const_mul 2).fun_mul (alongDerivative hw z v w)

end SpatialRDAttractor.Entry

