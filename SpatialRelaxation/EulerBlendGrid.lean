module

public import SpatialRelaxation.EulerRamp
public import SpatialRelaxation.EulerNodeBlend

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

theorem euler_blend_grid {τ : ℝ} (tp : 0 < τ) :
    ∃ r : ℕ → ℕ → ℝ → ℝ, (∀ l j, ContDiff ℝ 1 (r l j)) ∧
      (∀ l (j : ℕ) t, t ≤ j*τ → r l j t = 0) ∧
      (∀ l (j : ℕ) t, ((j:ℝ)+1)*τ ≤ t → r l j t = 1) ∧
      (∀ l j t, r l j t ∈ Icc (0:ℝ) 1) ∧
      (∀ l j t, |deriv (r l j) t| ≤ 2/τ) ∧
      (∀ j t, Tendsto (fun l => r l j t) atTop (𝓝 (max 0 (min 1 ((t-j*τ)/τ))))) ∧
      ∀ j, ∀ᵐ t ∂volume, Tendsto (fun l => deriv (r l j) t) atTop
        (𝓝 ((Ico ((j:ℝ)*τ) (((j:ℝ)+1)*τ)).indicator (fun _ => 1/τ) t)) := by
  have cells (j : ℕ) := euler_ramp (mul_lt_mul_of_pos_right (lt_add_one (j:ℝ)) tp)
  have width (j : ℕ) : ((j:ℝ)+1)*τ - j*τ = τ := by rw [add_mul,one_mul,add_sub_cancel_left]
  simp only [width] at cells
  choose r sm lo hi ran conv bd inside outside using cells
  refine ⟨fun l j => r j l,fun l j => sm j l,fun l j => lo j l,fun l j => hi j l,
    fun l j => ran j l,fun l j => bd j l,conv,?_⟩
  intro j
  have ne : ∀ᵐ t : ℝ, t ≠ j*τ := by
    rw [ae_iff]
    simp
  filter_upwards [ne] with t ht
  by_cases mem : t ∈ Ico ((j:ℝ)*τ) (((j:ℝ)+1)*τ)
  · rw [indicator_of_mem mem]
    exact inside j t ⟨lt_of_le_of_ne mem.1 ht.symm,mem.2⟩
  rw [indicator_of_notMem mem]
  exact tendsto_const_nhds.congr fun l => (outside j l t (fun h => mem ⟨h.1.le,h.2⟩)).symm

end SpatialRDAttractor.Entry
