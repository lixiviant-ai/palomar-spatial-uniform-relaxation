module

public import SpatialRelaxation.PresenceRateCore
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {f : ℝ → ℝ} {z : S → ℝ}

omit [Fintype S] in
private theorem cut_coord (i : S) (z p : S → ℝ) :
    HasDerivAt (fun t : ℝ => (z + t • p) i) (p i) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (p i)).const_add (z i))

private theorem cut_sum (z p : S → ℝ) :
    HasDerivAt (fun t : ℝ => 1 + ∑ j, (z + t • p) j) (∑ j, p j) 0 :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => cut_coord j z p)).const_add 1

private theorem cut_line (z p : S → ℝ) :
    HasDerivAt (fun t : ℝ => z + t • p) p 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const p).const_add z)

private theorem cut_first (i : S) (A : ℝ) (sm : ContDiffAt ℝ 1 f (1 + ∑ j, z j))
    (p : S → ℝ) :
    fderiv ℝ (fun w : S → ℝ => (w i-A) * f (1 + ∑ j, w j)) z p =
      p i * f (1 + ∑ j, z j) + (z i-A) * deriv f (1 + ∑ j, z j) * (∑ j, p j) := by
  have hs : ContDiffAt ℝ 1 (fun w : S → ℝ => 1 + ∑ j, w j) z := by fun_prop
  have hf : ContDiffAt ℝ 1 (fun w : S → ℝ => (w i-A) * f (1 + ∑ j, w j)) z :=
    ContDiffAt.mul (by fun_prop) (sm.comp z hs)
  apply ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (cut_line z p) (by simp)).unique
  have df := (sm.differentiableAt one_ne_zero).hasDerivAt.comp_of_eq 0 (cut_sum z p) (by simp)
  simpa only [Function.comp_def, zero_smul, add_zero,mul_assoc] using!
    ((cut_coord i z p).sub_const A).fun_mul df

/-- Two ambient derivatives of a coordinate cut off at a fixed plateau. -/
theorem euler_cut_jet (i : S) (A : ℝ) {f : ℝ → ℝ} {z : S → ℝ}
    (sm : ContDiffAt ℝ ∞ f (1+∑ j, z j)) (p r : S → ℝ) :
    let F := fun w : S → ℝ => (w i-A) * f (1+∑ j, w j)
    let s := 1+∑ j, z j
    fderiv ℝ F z p = p i * f s + (z i-A) * deriv f s * (∑ j, p j) ∧
    fderiv ℝ (fderiv ℝ F) z p r =
      p i * deriv f s * (∑ j,r j) + r i * deriv f s * (∑ j,p j) +
      (z i-A) * deriv (deriv f) s * (∑ j,p j) * (∑ j,r j) := by
  intro F s
  have h1 : ContDiffAt ℝ 1 f s := sm.of_le (by simp)
  refine ⟨cut_first i A h1 p,?_⟩
  have hs : ContDiffAt ℝ ∞ (fun w : S → ℝ => 1 + ∑ j, w j) z := by fun_prop
  have hf : ContDiffAt ℝ ∞ F z := ContDiffAt.mul (by fun_prop) (sm.comp z hs)
  have hh := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have h := (hh.comp_hasDerivAt_of_eq 0 (cut_line z p) (by simp)).clm_apply
    (hasDerivAt_const (0:ℝ) r)
  rw [map_zero,add_zero] at h
  apply h.unique
  have ht : Tendsto (fun t : ℝ => 1 + ∑ j, (z + t • p) j) (𝓝 0) (𝓝 s) := by
    simpa [s] using (cut_sum z p).continuousAt.tendsto
  have he : (fun t : ℝ => fderiv ℝ F (z + t • p) r) =ᶠ[𝓝 0]
      fun t => r i * f (1 + ∑ j, (z + t • p) j) +
        ((z + t • p) i-A) * deriv f (1 + ∑ j, (z + t • p) j) * (∑ j, r j) := by
    filter_upwards [ht.eventually (h1.eventually (by simp))] with t hsm
    exact cut_first i A hsm r
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have h2 : ContDiffAt ℝ 1 (deriv f) s := sm.derivWithin (by simp)
  have df := (h1.differentiableAt one_ne_zero).hasDerivAt.comp_of_eq 0
    (cut_sum z p) (by simp [s])
  have ddf := (h2.differentiableAt one_ne_zero).hasDerivAt.comp_of_eq 0
    (cut_sum z p) (by simp [s])
  have final := (df.const_mul (r i)).fun_add
    ((((cut_coord i z p).sub_const A).fun_mul ddf).mul_const (∑ j, r j))
  simp only [Function.comp_def, zero_smul, add_zero] at final
  convert final using 1
  unfold s
  ring

end SpatialRDAttractor.Entry
