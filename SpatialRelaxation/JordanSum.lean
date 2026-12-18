module

public import SpatialRelaxation.JordanProjection
public import SpatialRelaxation.JordanIndex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [NormedSpace ℂ V] in
theorem jordan_sum_bound {J : Type*} (s : Finset J) (f : J → ℝ → V → V)
    (w : ℝ → ℝ) (wp : ∀ t, 0 ≤ t → 0 ≤ w t)
    (h : ∀ j ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : V, ‖f j t x‖ ≤ C*w t*‖x‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : V, ‖∑ j ∈ s, f j t x‖ ≤ C*w t*‖x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_pos,fun t ht x => ?_⟩
    rw [Finset.sum_empty,norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (wp t ht)) (norm_nonneg _)
  | @insert j s js ih =>
    obtain ⟨C,cp,a⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨D,dp,b⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨C+D,add_pos cp dp,fun t ht x => ?_⟩
    rw [Finset.sum_insert js,add_mul,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (a t ht x) (b t ht x))

variable [FiniteDimensional ℂ V]

theorem jordan_term_bound (L : Module.End ℂ V) (a : ℝ → ℂ) (w : ℝ → ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖a t‖ ≤ C*w t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : V, ‖a t • L x‖ ≤ C*w t*‖x‖ := by
  obtain ⟨C,cp,ha⟩ := h
  let B := LinearMap.toContinuousLinearMap L
  refine ⟨C*(‖B‖+1),by positivity,fun t ht x => ?_⟩
  have b : ‖L x‖ ≤ (‖B‖+1)*‖x‖ :=
    (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg x))
  rw [norm_smul]
  exact (mul_le_mul (ha t ht) b (norm_nonneg _) ((norm_nonneg _).trans (ha t ht))).trans_eq
    (by ring)

end SpatialRDAttractor.Entry

