module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
open MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}

noncomputable def eulerSeg (φ : (S → ℝ) → ℝ) (x y : S → ℝ) (i : S) :=
  ∫ t in (0:ℝ)..1, fderiv ℝ φ (x + t • (y-x)) (Pi.single i 1)

theorem euler_seg_chain (sm : ContDiff ℝ ∞ φ) (x y : S → ℝ) :
    ∑ i, (y i-x i)*eulerSeg φ x y i = φ y-φ x := by
  let p := fun t : ℝ => x + t • (y-x)
  let D := fun t => fderiv ℝ φ (p t)
  have dp (t : ℝ) : HasDerivAt p (y-x) t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have c : Continuous D := (sm.continuous_fderiv (by simp)).comp
    (continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ ∘ p) (f' := fun t => D t (y-x))
    (a := (0:ℝ)) (b := 1) (fun t _ =>
      (sm.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t (dp t))
    ((c.clm_apply continuous_const).intervalIntegrable _ _)
  let F := fun i t => (y i-x i)*D t (Pi.single i 1)
  have hi (i) (_ : i ∈ Finset.univ) : IntervalIntegrable (F i) volume 0 1 :=
    (continuous_const.mul (c.clm_apply continuous_const)).intervalIntegrable _ _
  have split (t) : D t (y-x) = ∑ i, F i t := by
    have h : y-x = ∑ i, (y i-x i) • (Pi.single i (1:ℝ) : S → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [h,map_sum]
    simp only [map_smul,smul_eq_mul,F]
  simp_rw [split] at e
  rw [intervalIntegral.integral_finsetSum hi] at e
  simpa [eulerSeg,F,D,p,intervalIntegral.integral_const_mul] using e

theorem euler_seg_bound (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y i, |eulerSeg φ x y i| ≤ C := by
  obtain ⟨B,hb⟩ := kg.exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  refine ⟨|B|+1,by positivity,fun x y i => ?_⟩
  unfold eulerSeg
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
  · intro t _
    refine ((fderiv ℝ φ _).le_opNorm _).trans ?_
    rw [Pi.norm_single,norm_one,mul_one]
    exact hb _
  simpa using (le_abs_self B).trans (lt_add_one |B|).le

end SpatialRDAttractor.Entry
