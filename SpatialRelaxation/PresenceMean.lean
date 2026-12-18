module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage from smooth tests to the spatial volume of a species' positive set. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {Y S : Type*} [MeasurableSpace Y]

/-- Spatial volume occupied by species i. Under normalized volume this is its
fraction of the domain, with no concentration threshold above zero. -/
noncomputable def presenceMean (μ : Measure Y) (v : Y → S → ℝ) (i : S) :=
  ∫ x, if 0 < v x i then (1:ℝ) else 0 ∂μ

variable {μ : Measure Y} [IsFiniteMeasure μ]

/-- Bounded convergence for the ambient smooth approximations on a nonnegative slice. -/
theorem presenceMean_limit [Fintype S] (i : S) {v : Y → S → ℝ} {φ : ℕ → (S → ℝ) → ℝ}
    (mv : Measurable v) (nn : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k)
    (sm : ∀ j, ContDiff ℝ ∞ (φ j))
    (bd : ∀ j z, (∀ k, 0 ≤ z k) → φ j z ∈ Icc (0:ℝ) 1)
    (lim : ∀ z, (∀ k, 0 ≤ z k) → Tendsto (fun j => φ j z) atTop
      (𝓝 (if 0 < z i then 1 else 0))) :
    Tendsto (fun j => ∫ x, φ j (v x) ∂μ) atTop (𝓝 (presenceMean μ v i)) := by
  unfold presenceMean
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun j => ((sm j).continuous.measurable.comp mv).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro j
    filter_upwards [nn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (bd j (v x) hx).1]
    exact (bd j (v x) hx).2
  · filter_upwards [nn] with x hx
    exact lim (v x) hx

/-- For a nonnegative integrable coordinate, positive occupied volume is equivalent
to positive mass. No strict pointwise lower bound is needed. -/
theorem presenceMean_pos_iff (i : S) {v : Y → S → ℝ}
    (nn : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) (hi : Integrable (fun x => v x i) μ) :
    0 < presenceMean μ v i ↔ 0 < ∫ x, v x i ∂μ := by
  let f := fun x => if 0 < v x i then (1:ℝ) else 0
  have hf : Integrable f μ := (integrable_const (1:ℝ)).indicator₀
    (nullMeasurableSet_lt (aemeasurable_const (b := (0:ℝ))) hi.aemeasurable)
  have hn : 0 ≤ f := by
    intro x
    simp only [f,Pi.zero_apply]
    split <;> simp
  have he : Function.support f =ᵐ[μ] Function.support (fun x => v x i) := by
    filter_upwards [nn] with x hx
    apply propext
    rcases (hx i).eq_or_lt with h|h
    · simp [Function.mem_support, f, ← h]
    · simp [Function.mem_support, f, h, h.ne']
  change 0 < (∫ x, f x ∂μ) ↔ _
  rw [integral_pos_iff_support_of_nonneg hn hf,
    integral_pos_iff_support_of_nonneg_ae (nn.mono fun x h => h i) hi, measure_congr he]

omit [IsFiniteMeasure μ] in
theorem presenceMean_zero (i : S) {v : Y → S → ℝ} (hz : ∀ᵐ x ∂μ, v x i = 0) :
    presenceMean μ v i = 0 := by
  unfold presenceMean
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) ?_).trans (by simp)
  filter_upwards [hz] with x hx
  simp [hx]

omit [IsFiniteMeasure μ] in
theorem presenceMean_full (i : S) {v : Y → S → ℝ} (hp : ∀ᵐ x ∂μ, 0 < v x i) :
    presenceMean μ v i = μ.real univ := by
  unfold presenceMean
  refine (integral_congr_ae (g := fun _ => (1:ℝ)) ?_).trans (by simp)
  filter_upwards [hp] with x hx
  simp [hx]

end SpatialRDAttractor.Entry

