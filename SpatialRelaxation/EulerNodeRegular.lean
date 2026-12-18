module

public import SpatialRelaxation.EulerBlendTest
public import SpatialRelaxation.EulerCapFlux

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]

theorem node_regular {b : ℕ → (Fin n → ℝ) → ℝ}
    (sb : ∀ j, ContDiff ℝ ∞ (b j)) (kb : ∀ j, HasCompactSupport (b j))
    (m : ℕ) (stop : ∀ j ≥ m, b j = 0) :
    (∀ j, Continuous (coordGradient (b j))) ∧
    (∀ j, SobolevGradient (domainMeasure U) (b j) (coordGradient (b j))) ∧
    (∃ L : ℝ, ∀ j x k, |coordGradient (b j) x k| ≤ L) ∧ coordGradient (b m) = 0 := by
  have cc (j) : Continuous (coordGradient (b j)) := continuous_pi fun i =>
    ((sb j).continuous_fderiv (by simp)).clm_apply continuous_const
  choose C hC using fun j => ((kb j).fderiv ℝ).exists_bound_of_continuous
    ((sb j).continuous_fderiv (by simp))
  have hb (j x k) : |coordGradient (b j) x k| ≤ C j := by
    rw [coordGradient,← Real.norm_eq_abs]
    refine ((fderiv ℝ (b j) x).le_opNorm _).trans ?_
    rw [Pi.norm_single,norm_one,mul_one]
    exact hC j x
  have z (j) (hj : m ≤ j) : coordGradient (b j) = 0 := by
    rw [stop j hj]
    funext x k
    simp [coordGradient]
  refine ⟨cc,?_,?_,z m le_rfl⟩
  · intro j
    obtain ⟨A,ha⟩ := (kb j).exists_bound_of_continuous (sb j).continuous
    have mv : MemLp (b j) 2 (domainMeasure U) :=
      MemLp.of_bound (sb j).continuous.aestronglyMeasurable A (ae_of_all _ ha)
    have mg (i) : MemLp (fun x => coordGradient (b j) x i) 2 (domainMeasure U) :=
      MemLp.of_bound ((continuous_apply i).comp (cc j)).aestronglyMeasurable (C j)
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb j x i)
    refine ⟨mv,mg,fun _ => b j,fun _ => (sb j).of_le (by simp),fun _ => mv,fun _ => mg,?_,?_⟩
    all_goals simp
  · refine ⟨∑ j ∈ Finset.range m, |C j|,?_⟩
    intro j x k
    by_cases h : j < m
    · exact (hb j x k).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun l => |C l|) (fun l _ => abs_nonneg _)
          (Finset.mem_range.mpr h)))
    rw [z j (le_of_not_gt h)]
    simpa using Finset.sum_nonneg (s := Finset.range m) (fun l _ => abs_nonneg (C l))

end SpatialRDAttractor.Entry
