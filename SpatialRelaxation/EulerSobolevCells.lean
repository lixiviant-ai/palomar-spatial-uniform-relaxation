module

public import SpatialRelaxation.EulerSmoothCells
public import SpatialRelaxation.EulerNodeApprox
public import SpatialRelaxation.EulerBlendSpatialLimit

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T M B τ : ℝ} {u₀ : (Fin n → ℝ) → ℝ} {u f : ℝ × (Fin n → ℝ) → ℝ}
    {F : Fin n → ℝ × (Fin n → ℝ) → ℝ}

private theorem node_sq {v : (Fin n → ℝ) → ℝ} {w : ℕ → (Fin n → ℝ) → ℝ}
    (mv : MemLp v 2 (domainMeasure U)) (bv : ∀ᵐ x ∂domainMeasure U, |v x| ≤ M)
    (mw : ∀ l, Measurable (w l)) (bw : ∀ l x, |w l x| ≤ |M|+3)
    (cv : ∀ᵐ x ∂domainMeasure U, Tendsto (fun l => w l x) atTop (𝓝 (v x))) :
    Tendsto (fun l => ∫ x, (w l x-v x)^2 ∂domainMeasure U) atTop (𝓝 0) := by
  rw [← integral_zero (α := Fin n → ℝ) (G := ℝ) (μ := domainMeasure U)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (|M|+3+M)^2)
    (fun l => ((mw l).aestronglyMeasurable.sub mv.aestronglyMeasurable).pow 2)
    (integrable_const _) ?_ ?_
  · intro l
    filter_upwards [bv] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (bw l x) hx)) 2
  · filter_upwards [cv] with x hx
    simpa using (hx.sub_const (v x)).pow 2

set_option maxHeartbeats 700000 in
theorem CapEquation.cells (eq : CapEquation U T (|M|+3) B u₀ u f F)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T-1)
    {b : ℕ → (Fin n → ℝ) → ℝ} {c : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (grad : ∀ j, SobolevGradient (domainMeasure U) (b j) (c j))
    (bb : ∀ j, ∀ᵐ x ∂domainMeasure U, |b j x| ≤ M)
    (stop : ∀ j ≥ m, b j = 0 ∧ c j = 0) :
    Integrable (cellTime τ m u₀ u b) (domainMeasure U) ∧
    |(∫ x, cellTime τ m u₀ u b x ∂domainMeasure U) +
      (∫ z, cellBlend τ m b z * f z ∂cylMeasure U T) -
      (∑ k, ∫ z, cellBlend τ m (fun j x => c j x k) z * F k z ∂cylMeasure U T)| ≤ B := by
  choose w sw kw bw cv mw dw using fun j =>
    (grad j).bounded_smooth_approx_fixed op bd ne (bb j)
  let a := fun (l j : ℕ) => if j < m then w j l else 0
  have sa (l j) : ContDiff ℝ ∞ (a l j) := by
    unfold a
    split
    · exact sw _ _
    · exact contDiff_const
  have ka (l j) : HasCompactSupport (a l j) := by
    unfold a
    split
    · exact kw _ _
    · exact HasCompactSupport.zero
  have ba (l j x) : |a l j x| ≤ |M|+3 := by
    unfold a
    split
    · exact bw _ _ _
    · simp; positivity
  have za (l j) (hj : m ≤ j) : a l j = 0 := ite_eq_right (not_lt.mpr hj)
  have ga (l) := (node_regular (U := U) (sa l) (ka l) m (za l)).2.1
  have ma (l j) := (sa l j).continuous.measurable
  have la (j) : ∀ᵐ x ∂domainMeasure U, Tendsto (fun l => a l j x) atTop (𝓝 (b j x)) := by
    by_cases h : j < m
    · simpa only [a,ite_eq_left h] using cv j
    simp [a,h,(stop j (le_of_not_gt h)).1]
  have da (j k) : Tendsto (fun l => ∫ x, (coordGradient (a l j) x k-c j x k)^2
      ∂domainMeasure U) atTop (𝓝 0) := by
    by_cases h : j < m
    · simpa only [a,ite_eq_left h] using dw j k
    simp [a,h,(stop j (le_of_not_gt h)).2,coordGradient]
  obtain ⟨it,lt⟩ := euler_cell_spatial_limit tp m (mt.trans (sub_le_self _ zero_le_one))
    (eq.init.integrable (by norm_num)) (eq.val.integrable (by norm_num)) ma ba la
  have lf := euler_blend_spatial_limit m τ (fun l j => (ga l j).1) (fun j => (grad j).1)
    (fun j => node_sq (grad j).1 (bb j) (fun l => ma l j) (fun l => ba l j) (la j)) eq.source
  have lg (k) := euler_blend_spatial_limit m τ
    (b := fun l j x => coordGradient (a l j) x k) (c := fun j x => c j x k)
    (fun l j => (ga l j).2.1 k) (fun j => (grad j).2.1 k) (fun j => da j k) (eq.flux k)
  refine ⟨it,le_of_tendsto ((lt.add lf).sub
    (tendsto_finsetSum Finset.univ (fun k _ => lg k))).abs ?_⟩
  exact Eventually.of_forall fun l => eq.smooth_cells tp m mt (sa l) (ka l) (ba l) (za l)

end SpatialRDAttractor.Entry
