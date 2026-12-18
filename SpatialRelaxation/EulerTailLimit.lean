module

public import SpatialRelaxation.EulerModalLimit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry

/-- First fix a sufficiently large frequency threshold, then use the
finite spectral band estimate at this threshold only. -/
theorem euler_tail_limit {Y : ℕ × ℕ → ℝ} {B : ℝ} (yn : ∀ z, 0 ≤ Y z)
    (tails : ∀ M : ℝ, 0 < M → ∃ L : ℕ × ℕ → ℝ,
      Tendsto L atTop (𝓝 0) ∧ ∀ z, M*Y z ≤ M*L z+B) :
    Tendsto Y atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  let M := (|B|+1)/(ε/2)
  have mp : 0 < M := by unfold M; positivity
  have mb : B < M*(ε/2) := by
    unfold M
    rw [div_mul_cancel₀ _ (half_pos ep).ne']
    exact (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨L,lim,bound⟩ := tails M mp
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos ep))] with z hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (yn z)]
  apply lt_of_mul_lt_mul_left _ mp.le
  linarith only [bound z,mb,mul_lt_mul_of_pos_left hz mp]

theorem euler_modal_int {I : Type*} (s : Finset I) (f : I → ℕ → ℝ → ℝ)
    (mf : ∀ i m, Measurable (f i m)) (bd : ∀ i, ∃ B : ℝ, ∀ m t, |f i m t| ≤ B)
    (T : ℝ) (z : ℕ × ℕ) :
    IntegrableOn (fun t => ∑ i ∈ s, (f i z.1 t - f i z.2 t)^2) (Ico 0 T) := by
  choose B bound using bd
  let μ := volume.restrict (Ico (0:ℝ) T)
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ico])
  refine (integrable_const (μ := μ) (∑ i ∈ s, (B i+B i)^2)).mono' ?_ ?_
  · exact (Finset.measurable_fun_sum _ fun i _ =>
      ((mf i z.1).sub (mf i z.2)).pow_const (2:ℕ)).aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (bound i z.1 t) (bound i z.2 t))) 2

end SpatialRDAttractor.Entry

