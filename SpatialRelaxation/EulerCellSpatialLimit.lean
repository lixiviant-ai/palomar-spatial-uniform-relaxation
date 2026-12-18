module

public import SpatialRelaxation.EulerCellSum

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

noncomputable def cellTime (τ : ℝ) (m : ℕ) (u₀ : (Fin n → ℝ) → ℝ)
    (u : ℝ × (Fin n → ℝ) → ℝ) (c : ℕ → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  u₀ x * c 0 x + ∑ j ∈ Finset.range m, eulerCell (gridCell τ j) u x * (c (j+1) x - c j x)

/-- With the time grid fixed, bounded convergence of the spatial tests
suffices for the initial pairing and every cell difference. -/
theorem euler_cell_spatial_limit [IsProbabilityMeasure (domainMeasure U)]
    {τ T M : ℝ} {u₀ : (Fin n → ℝ) → ℝ} {u : ℝ × (Fin n → ℝ) → ℝ}
    {b : ℕ → ℕ → (Fin n → ℝ) → ℝ} {c : ℕ → (Fin n → ℝ) → ℝ}
    (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T) (h₀ : Integrable u₀ (domainMeasure U))
    (hu : Integrable u (cylMeasure U T)) (mb : ∀ l j, Measurable (b l j))
    (bb : ∀ l j x, |b l j x| ≤ M)
    (cv : ∀ j, ∀ᵐ x ∂domainMeasure U, Tendsto (fun l => b l j x) atTop (𝓝 (c j x))) :
    Integrable (cellTime τ m u₀ u c) (domainMeasure U) ∧
    Tendsto (fun l => ∫ x, cellTime τ m u₀ u (b l) x ∂domainMeasure U)
      atTop (𝓝 (∫ x, cellTime τ m u₀ u c x ∂domainMeasure U)) := by
  let a := fun j => eulerCell (gridCell τ j) u
  have ia (j) (hj : j ∈ Finset.range m) : Integrable (a j) (domainMeasure U) := by
    have jm : (j:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    simpa only [a,gridCell,mul_one] using
      (euler_cell_pair (b := fun _ => 1) (B := 1) tp j
        ((mul_le_mul_of_nonneg_right jm tp.le).trans mt) hu measurable_const (fun _ => by simp)).1
  let D := fun x => |u₀ x| * M + ∑ j ∈ Finset.range m, |a j x| * (M+M)
  have idom : Integrable D (domainMeasure U) :=
    (h₀.abs.mul_const _).add (integrable_finsetSum _ fun j hj => (ia j hj).abs.mul_const _)
  have meas (l) : AEStronglyMeasurable (cellTime τ m u₀ u (b l)) (domainMeasure U) := by
    refine (h₀.aestronglyMeasurable.mul (mb l 0).aestronglyMeasurable).add ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun j hj =>
      (ia j hj).aestronglyMeasurable.mul ((mb l _).sub (mb l _)).aestronglyMeasurable
  have dom (l) : ∀ᵐ x ∂domainMeasure U, ‖cellTime τ m u₀ u (b l) x‖ ≤ D x := by
    filter_upwards with x
    rw [Real.norm_eq_abs,cellTime]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bb l 0 x) (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (bb l _ x) (bb l _ x))) (abs_nonneg _)
  have lim : ∀ᵐ x ∂domainMeasure U, Tendsto (fun l => cellTime τ m u₀ u (b l) x)
      atTop (𝓝 (cellTime τ m u₀ u c x)) := by
    filter_upwards [ae_all_iff.mpr cv] with x hx
    exact ((hx 0).const_mul (u₀ x)).add (tendsto_finsetSum (Finset.range m) fun j _ =>
      ((hx (j+1)).sub (hx j)).const_mul (a j x))
  refine ⟨idom.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas lim) ?_,
    tendsto_integral_of_dominated_convergence D meas idom dom lim⟩
  filter_upwards [lim,ae_all_iff.mpr dom] with x hx hd
  exact le_of_tendsto hx.norm (Eventually.of_forall hd)

end SpatialRDAttractor.Entry
