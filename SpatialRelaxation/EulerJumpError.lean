module

public import SpatialRelaxation.EulerJump

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {q d : S → ℝ} {τ : ℝ} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}
    {B M : ℝ} {φ : (S → ℝ) → ℝ} {η : (Fin n → ℝ) → ℝ}

theorem EulerPair.jump_error_int_bound
    (_pair : EulerPair U d τ Φ v w g) (hq : ∀ i, 0 < q i)
    (ct : Continuous (fun m => Φ m τ))
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ Φ z τ i) ∧ entropy q (Φ z τ) ≤ entropy q z)
    (_bp : 0 ≤ B) (sm : ContDiff ℝ ∞ φ) (me : Measurable η) (mp : 0 ≤ M)
    (eb : ∀ᵐ s ∂domainMeasure U, |η s| ≤ M)
    (tay : ∀ x y : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      |φ x-φ y-fderiv ℝ φ y (x-y)| ≤ B * ∑ i, rel (y i+1) (x i+1)) :
    Integrable (fun s => η s * (φ (Φ (v.val s) τ)-φ (w.val s)-
      fderiv ℝ φ (w.val s) (Φ (v.val s) τ-w.val s))) (domainMeasure U) ∧
    |∫ s, η s * (φ (Φ (v.val s) τ)-φ (w.val s)-
      fderiv ℝ φ (w.val s) (Φ (v.val s) τ-w.val s)) ∂domainMeasure U| ≤ M*B*eulerJump τ Φ v w := by
  obtain ⟨p,hp,_⟩ := v.react hq ct law
  let D := fun i s => rel (w.val s i+1) (p.val s i+1)
  let R := fun s => η s * (φ (p.val s)-φ (w.val s)-fderiv ℝ φ (w.val s) (p.val s-w.val s))
  have iD (i) (_ : i ∈ Finset.univ) : Integrable (D i) (domainMeasure U) := by
    refine euler_rel_int_pair (K := max p.box.choose w.box.choose)
      ((measurable_pi_apply i).comp p.meas) ((measurable_pi_apply i).comp w.meas) ?_ ?_
    · exact p.box.choose_spec.mono fun _ h => ⟨(h i).1,(h i).2.trans (le_max_left _ _)⟩
    · exact w.box.choose_spec.mono fun _ h => ⟨(h i).1,(h i).2.trans (le_max_right _ _)⟩
  have j := (integrable_finsetSum _ iD).const_mul (M*B)
  have bd : ∀ᵐ s ∂domainMeasure U, |R s| ≤ M*B*(∑ i, D i s) := by
    filter_upwards [eb,p.box.choose_spec,w.box.choose_spec] with s h a b
    unfold R
    rw [abs_mul,mul_assoc]
    exact mul_le_mul h (tay _ _ (fun i => (a i).1) (fun i => (b i).1)) (abs_nonneg _) mp
  have c : Continuous (fun z : (S → ℝ) × (S → ℝ) =>
      φ z.1-φ z.2-fderiv ℝ φ z.2 (z.1-z.2)) := by
    have cd := sm.continuous_fderiv (by simp)
    have cf := sm.continuous
    fun_prop
  have ir : Integrable R (domainMeasure U) := j.mono'
    (me.mul (c.measurable.comp (p.meas.prodMk w.meas))).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using bd)
  have le := abs_integral_le_integral_abs.trans (integral_mono_ae ir.abs j bd)
  rw [integral_const_mul,integral_finsetSum _ iD] at le
  simp only [R,D,hp,Function.comp_apply] at ir le
  exact ⟨ir,le⟩

theorem EulerPair.jump_error
    (pair : EulerPair U d τ Φ v w g) (hq : ∀ i, 0 < q i)
    (ct : Continuous (fun m => Φ m τ))
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ Φ z τ i) ∧ entropy q (Φ z τ) ≤ entropy q z)
    (bp : 0 ≤ B) (sm : ContDiff ℝ ∞ φ) (me : Measurable η) (mp : 0 ≤ M)
    (eb : ∀ᵐ s ∂domainMeasure U, |η s| ≤ M)
    (tay : ∀ x y : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      |φ x-φ y-fderiv ℝ φ y (x-y)| ≤ B * ∑ i, rel (y i+1) (x i+1)) :
    |∫ s, η s * (φ (Φ (v.val s) τ)-φ (w.val s)-
      fderiv ℝ φ (w.val s) (Φ (v.val s) τ-w.val s)) ∂domainMeasure U| ≤ M*B*eulerJump τ Φ v w :=
  (pair.jump_error_int_bound hq ct law bp sm me mp eb tay).2

end SpatialRDAttractor.Entry
