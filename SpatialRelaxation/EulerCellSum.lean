module

public import SpatialRelaxation.EulerBlendLimit
public import SpatialRelaxation.EulerCellPair

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

noncomputable def gridCell (τ : ℝ) (j : ℕ) := Ico ((j:ℝ)*τ) (((j:ℝ)+1)*τ)

/-- Move the piecewise constant time derivative of a nodal test onto
the cell averages of the field, including the terminal complete cell. -/
theorem euler_cell_sum {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {τ T M : ℝ}
    {u : ℝ × (Fin n → ℝ) → ℝ} {b : ℕ → (Fin n → ℝ) → ℝ}
    (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T) (hu : Integrable u (cylMeasure U T))
    (cb : ∀ j, Continuous (b j)) (bb : ∀ j x, |b j x| ≤ M) :
    Integrable (fun x => ∑ j ∈ Finset.range m,
      eulerCell (gridCell τ j) u x * (b (j+1) x-b j x)) (domainMeasure U) ∧
    (∫ z, (∑ j ∈ Finset.range m, cellSlope τ j z.1 * (b (j+1) z.2-b j z.2)) *
        u z ∂cylMeasure U T) =
      ∫ x, ∑ j ∈ Finset.range m,
        eulerCell (gridCell τ j) u x * (b (j+1) x-b j x) ∂domainMeasure U := by
  let r := fun j x => b (j+1) x-b j x
  let G := fun j (z : ℝ × (Fin n → ℝ)) => cellSlope τ j z.1 * r j z.2
  let F := fun j x => eulerCell (gridCell τ j) u x * r j x
  have mr (j) : Measurable (r j) := ((cb _).sub (cb _)).measurable
  have br (j x) : |r j x| ≤ M+M := (abs_sub _ _).trans (add_le_add (bb _ x) (bb _ x))
  have ig (j) : Integrable (fun z => G j z * u z) (cylMeasure U T) := by
    have mg : Measurable (G j) :=
      ((measurable_const.indicator measurableSet_Ico).comp measurable_fst).mul
        ((mr j).comp measurable_snd)
    refine hu.bdd_mul mg.aestronglyMeasurable (show ∀ᵐ z ∂cylMeasure U T, ‖G j z‖ ≤ |1/τ| * |M+M| from ?_)
    filter_upwards with z
    unfold G cellSlope
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul _ ((br j z.2).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
    by_cases hz : z.1 ∈ Ico ((j:ℝ)*τ) (((j:ℝ)+1)*τ)
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz,abs_zero]
    exact abs_nonneg _
  have pair (j) (hj : j ∈ Finset.range m) :
      Integrable (F j) (domainMeasure U) ∧
      (∫ z, G j z * u z ∂cylMeasure U T) = ∫ x, F j x ∂domainMeasure U := by
    have jm : (j:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    exact euler_cell_pair tp j ((mul_le_mul_of_nonneg_right jm tp.le).trans mt) hu (mr j) (br j)
  have fi := fun j hj => (pair j hj).1
  refine ⟨integrable_finsetSum _ fi,?_⟩
  change (∫ z, (∑ j ∈ Finset.range m, G j z) * u z ∂cylMeasure U T) =
    ∫ x, ∑ j ∈ Finset.range m, F j x ∂domainMeasure U
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => ig j), integral_finsetSum _ fi]
  exact Finset.sum_congr rfl fun j hj => (pair j hj).2

end SpatialRDAttractor.Entry
