module

public import SpatialRelaxation.EulerSobolevCells
public import SpatialRelaxation.EulerNode

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T M B τ : ℝ} {u₀ : (Fin n → ℝ) → ℝ} {u f : ℝ × (Fin n → ℝ) → ℝ}
    {F : Fin n → ℝ × (Fin n → ℝ) → ℝ}

theorem CapEquation.shift_cells (eq : CapEquation U T (|M|+3) B u₀ u f F)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T-1)
    {b : ℕ → (Fin n → ℝ) → ℝ} {c : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (grad : ∀ j, SobolevGradient (domainMeasure U) (b j) (c j))
    (bb : ∀ j, ∀ᵐ x ∂domainMeasure U, |b j x| ≤ M)
    (stop : ∀ j ≥ m, b j = 0 ∧ c j = 0)
    (A : ℝ) (v : ℕ → (Fin n → ℝ) → ℝ)
    (init : Integrable (fun x => v 0 x-A-u₀ x) (domainMeasure U))
    (cell : ∀ j < m, ∀ x, v (j+1) x = A + eulerCell (gridCell τ j) u x) :
    let L := fun x => v 0 x*b 0 x +
      ∑ j ∈ Finset.range m, v (j+1) x*(b (j+1) x-b j x)
    Integrable L (domainMeasure U) ∧
    |(∫ x, L x ∂domainMeasure U) +
      ((∫ z, cellBlend τ m b z * f z ∂cylMeasure U T) -
      (∑ k, ∫ z, cellBlend τ m (fun j x => c j x k) z * F k z ∂cylMeasure U T))| ≤
       B + M * ∫ x, |v 0 x-A-u₀ x| ∂domainMeasure U := by
  intro L
  obtain ⟨it,h⟩ := eq.cells op bd ne tp m mt grad bb stop
  let d := fun x => b 0 x * (v 0 x-A-u₀ x)
  have id' : Integrable d (domainMeasure U) :=
    init.bdd_mul (grad 0).1.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using bb 0 :
      ∀ᵐ x ∂domainMeasure U, ‖b 0 x‖ ≤ M)
  have e : L = fun x => cellTime τ m u₀ u b x + d x := by
    funext x
    have a : (∑ j ∈ Finset.range m, v (j+1) x*(b (j+1) x-b j x)) =
        A * (b m x - b 0 x) + ∑ j ∈ Finset.range m,
          eulerCell (gridCell τ j) u x * (b (j+1) x-b j x) := by
      rw [← Finset.sum_range_sub (fun j => b j x),Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [cell j (Finset.mem_range.mp hj),add_mul]
    unfold L cellTime d
    rw [a,(stop m le_rfl).1,Pi.zero_apply]
    ring
  have err : |∫ x, d x ∂domainMeasure U| ≤ M * ∫ x, |v 0 x-A-u₀ x| ∂domainMeasure U := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae id'.abs (init.abs.const_mul M) ?_)
    filter_upwards [bb 0] with x hx
    unfold d
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rw [e]
  refine ⟨it.add id',?_⟩
  rw [integral_add it id',add_right_comm,← add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add h err)

end SpatialRDAttractor.Entry
