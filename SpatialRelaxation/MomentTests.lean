module

public import SpatialRelaxation.ConeTest
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- A single ambient smooth cutoff equal to one on the entire mean box. -/
theorem moment_cutoff (S : Type*) [Fintype S] {B : ℝ} (hB : 0 ≤ B) :
    ∃ ζ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x : S → ℝ, (∀ i, 0 ≤ x i) → ζ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ B) → ζ x = 1) := by
  obtain ⟨ζ, sm, range, supp, one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_ball isClosed_closedBall
      (closedBall_subset_ball (x := (0 : S → ℝ)) (lt_add_one B))
  refine ⟨ζ, sm, ?_, fun x _ => range ⟨x,rfl⟩, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (B+1))
    rw [supp]
    exact ball_subset_closedBall
  · intro x nn box
    apply (one x).mp
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg hB).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (nn i)]
      exact box i

variable {S X : Type*} [Fintype S] {ζ φ : (S → ℝ) → ℝ}

/-- The cutoff and the first and second moments of each cutoff coordinate. -/
noncomputable def momentTest (ζ : (S → ℝ) → ℝ) : Option (S × Bool) → (S → ℝ) → ℝ
  | none => ζ
  | some (i,false) => fun x => ζ x * x i
  | some (i,true) => fun x => (ζ x * x i)^2

set_option maxHeartbeats 650000 in
theorem moment_regular (sm : ContDiff ℝ ∞ ζ) (kg : HasCompactSupport ζ)
    (j : Option (S × Bool)) : ContDiff ℝ ∞ (momentTest ζ j) ∧ HasCompactSupport (momentTest ζ j) := by
  rcases j with _ | ⟨i, _ | _⟩
  · exact ⟨sm, kg⟩
  · rw [momentTest]
    have d : ContDiff ℝ ∞ (fun x : S → ℝ => x i) := contDiff_apply ℝ (fun _ : S => ℝ) i
    exact ⟨sm.mul d, kg.mul_right (f' := fun x => x i)⟩
  · rw [momentTest]
    have d : ContDiff ℝ ∞ (fun x : S → ℝ => x i) := contDiff_apply ℝ (fun _ : S => ℝ) i
    refine ⟨(sm.mul d).pow 2, ?_⟩
    have h : HasCompactSupport (fun x => ζ x * x i) := kg.mul_right (f' := fun x => x i)
    simp_rw [sq]
    exact h.mul_right (f' := fun x => ζ x * x i)

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {u : ℕ → X → S → ℝ} {z : S → ℝ}

/-- Coordinatewise L¹ convergence to a constant transfers every smooth
compactly supported average. Use the global derivative bound and the finite
sum of coordinate errors, without extracting a further subsequence. -/
theorem compact_mean_limit (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mu : ∀ j, Measurable (u j)) (iv : ∀ j i, Integrable (fun x => u j x i) μ)
    (lim : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, φ (u j x) ∂μ) atTop (𝓝 (φ z)) := by
  have cont : Continuous (fderiv ℝ φ) := sm.continuous_fderiv (by simp)
  obtain ⟨C, hc⟩ := (show IsCompact (tsupport (fderiv ℝ φ)) from kg.fderiv ℝ).exists_bound_of_continuousOn
    cont.continuousOn
  let K := max 0 C
  have kp : 0 ≤ K := le_max_left _ _
  have bound (y : S → ℝ) : ‖fderiv ℝ φ y‖ ≤ K := by
    by_cases h : y ∈ tsupport (fderiv ℝ φ)
    · exact (hc y h).trans (le_max_right _ _)
    rw [image_eq_zero_of_notMem_tsupport h, norm_zero]
    exact kp
  have lip (y : S → ℝ) : ‖φ y - φ z‖ ≤ K * ∑ i, |y i - z i| := by
    have d := (convex_univ (𝕜 := ℝ) (E := S → ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => sm.differentiable (by simp) x) (fun x _ => bound x)
      (mem_univ z) (mem_univ y)
    refine d.trans (mul_le_mul_of_nonneg_left ?_ kp)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |y i - z i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
  have sumlim : Tendsto (fun j => K * ∑ i, ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun i _ => lim i)).const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sumlim
    (fun _ => norm_nonneg _) ?_
  intro j
  have one (i : S) : Integrable (fun x => |u j x i - z i|) μ :=
    ((iv j i).sub (integrable_const _)).abs
  have tot := (integrable_finsetSum Finset.univ (fun i _ => one i)).const_mul K
  have sub : Integrable (fun x => φ (u j x) - φ z) μ :=
    tot.mono' (((sm.continuous.measurable.comp (mu j)).sub measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun x => lip (u j x))
  have orig : Integrable (fun x => φ (u j x)) μ := by
    exact (sub.add (integrable_const (φ z))).congr
      (Eventually.of_forall fun x => sub_add_cancel _ _)
  have b := (norm_integral_le_integral_norm (fun x => φ (u j x) - φ z) (μ := μ)).trans
    (integral_mono sub.norm tot (fun x => lip (u j x)))
  rw [integral_sub orig (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum _ (fun i _ => one i)] at b
  exact b

theorem moment_mean_limit (sm : ContDiff ℝ ∞ ζ) (kg : HasCompactSupport ζ)
    (mu : ∀ j, Measurable (u j)) (iv : ∀ j i, Integrable (fun x => u j x i) μ)
    (lim : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0))
    (j : Option (S × Bool)) :
    Tendsto (fun k => ∫ x, momentTest ζ j (u k x) ∂μ) atTop (𝓝 (momentTest ζ j z)) :=
  compact_mean_limit (moment_regular sm kg j).1 (moment_regular sm kg j).2 mu iv lim

end SpatialRDAttractor.Entry
