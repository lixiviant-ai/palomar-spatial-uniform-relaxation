module

public import SpatialRelaxation.EulerCellAverage
public import SpatialRelaxation.EulerCylinder

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Testing a cell average against a spatial function is equivalent to
testing the original field against the normalized time-cell indicator. -/
theorem euler_cell_pair {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {τ T B : ℝ} (tp : 0 < τ) (j : ℕ)
    (jt : ((j:ℝ)+1)*τ ≤ T) {u : ℝ × (Fin n → ℝ) → ℝ} (hu : Integrable u (cylMeasure U T))
    {b : (Fin n → ℝ) → ℝ} (mb : Measurable b) (bb : ∀ x, |b x| ≤ B) :
    let s := Ico ((j:ℝ)*τ) (((j:ℝ)+1)*τ)
    Integrable (fun x => eulerCell s u x * b x) (domainMeasure U) ∧
      (∫ z, (s.indicator (fun _ => 1/τ) z.1 * b z.2) * u z ∂cylMeasure U T) =
        ∫ x, eulerCell s u x * b x ∂domainMeasure U := by
  intro s
  have ms : MeasurableSet s := measurableSet_Ico
  have sub : s ⊆ Ico 0 T := Ico_subset_Ico (by positivity) jt
  have size : volume.real s = τ := by
    unfold s
    rw [Real.volume_real_Ico_of_le (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right tp.le)]
    ring
  let G := fun z : ℝ × (Fin n → ℝ) => s.indicator (fun _ => 1/τ) z.1 * b z.2
  have mg : Measurable G :=
    ((measurable_const.indicator ms).comp measurable_fst).mul (mb.comp measurable_snd)
  have bi : ∀ᵐ z ∂cylMeasure U T, ‖G z‖ ≤ |1/τ| * |B| := by
    filter_upwards with z
    unfold G
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul _ ((bb z.2).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
    by_cases hz : z.1 ∈ s
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz,abs_zero]
    exact abs_nonneg _
  have ih : Integrable (fun z => G z * u z) ((volume.restrict (Ico 0 T)).prod (domainMeasure U)) :=
    hu.bdd_mul mg.aestronglyMeasurable bi
  have eq : (fun x => ∫ t in Ico (0:ℝ) T, G (t,x)*u (t,x)) =
      fun x => eulerCell s u x * b x := by
    funext x
    have e : (fun t => G (t,x)*u (t,x)) = s.indicator (fun t => (1/τ*b x)*u (t,x)) := by
      funext t
      by_cases ht : t ∈ s <;> simp [G,ht]
    rw [e,integral_indicator ms,Measure.restrict_restrict ms,inter_eq_left.mpr sub,
      integral_const_mul,eulerCell,size]
    ring
  refine ⟨?_,?_⟩
  · rw [← eq]
    exact ih.integral_prod_right
  change (∫ z, G z * u z ∂((volume.restrict (Ico 0 T)).prod (domainMeasure U))) = _
  rw [integral_prod_symm _ ih]
  exact congrArg (fun f => ∫ x, f x ∂domainMeasure U) eq

end SpatialRDAttractor.Entry
