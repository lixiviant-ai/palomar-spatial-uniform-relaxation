module

public import SpatialRelaxation.EulerModes
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

noncomputable def cylMeasure (U : Set (Fin n → ℝ)) (T : ℝ) :=
  (volume.restrict (Ico (0:ℝ) T)).prod (domainMeasure U)

variable [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {H τ : ℝ} {q d : S → ℝ}

instance cylMeasure_finite (T : ℝ) : IsFiniteMeasure (cylMeasure U T) := by
  unfold cylMeasure
  infer_instance

theorem EulerPath.test_mem (p : EulerPath U N q d τ H) (T : ℝ) {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    MemLp (fun z => φ ((p.sliceAt z.1).val z.2)) 2 (cylMeasure U T) := by
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  exact MemLp.of_bound (sm.continuous.measurable.comp p.slice_measurable).aestronglyMeasurable
    A (ae_of_all _ fun _ => ha _)

theorem EulerPath.cyl_square (p : EulerPath U N q d τ H) {τ' : ℝ}
    (p' : EulerPath U N q d τ' H) (T : ℝ) {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    (∫ z, (φ ((p.sliceAt z.1).val z.2) - φ ((p'.sliceAt z.1).val z.2))^2 ∂cylMeasure U T) =
      ∫ t in Ico (0:ℝ) T, ∫ x, (φ ((p.sliceAt t).val x) - φ ((p'.sliceAt t).val x))^2
        ∂domainMeasure U := by
  have hi := ((p.test_mem T sm kg).sub (p'.test_mem T sm kg)).integrable_sq
  unfold cylMeasure at hi ⊢
  exact integral_prod _ hi

end SpatialRDAttractor.Entry
