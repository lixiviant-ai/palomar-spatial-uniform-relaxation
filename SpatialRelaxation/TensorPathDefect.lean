module

public import SpatialRelaxation.TensorPath
public import SpatialRelaxation.EulerDensity

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {q : S → ℝ} {lo hi R : ℝ} {Z : TensorSlab U S lo hi R} {τ : ℝ} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}
    {B M : ℝ} {φ : (S → ℝ) → ℝ} {η : (Fin n → ℝ) → ℝ}

theorem TensorPair.jump_error_int_bound
    (_pair : TensorPair Z τ Φ v w g) (hq : ∀ i, 0 < q i)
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

theorem TensorPair.jump_error
    (pair : TensorPair Z τ Φ v w g) (hq : ∀ i, 0 < q i)
    (ct : Continuous (fun m => Φ m τ))
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ Φ z τ i) ∧ entropy q (Φ z τ) ≤ entropy q z)
    (bp : 0 ≤ B) (sm : ContDiff ℝ ∞ φ) (me : Measurable η) (mp : 0 ≤ M)
    (eb : ∀ᵐ s ∂domainMeasure U, |η s| ≤ M)
    (tay : ∀ x y : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      |φ x-φ y-fderiv ℝ φ y (x-y)| ≤ B * ∑ i, rel (y i+1) (x i+1)) :
    |∫ s, η s * (φ (Φ (v.val s) τ)-φ (w.val s)-
      fderiv ℝ φ (w.val s) (Φ (v.val s) τ-w.val s)) ∂domainMeasure U| ≤ M*B*eulerJump τ Φ v w :=
  (pair.jump_error_int_bound hq ct law bp sm me mp eb tay).2

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo τ H B C : ℝ} {q : S → ℝ} {hi R : ℝ}

theorem TensorPath.defect (p : TensorPath U N q lo hi R τ H)
    (hq : N.Balanced q) (lp : 0 < lo)
    (bp : 0 ≤ B) (cp : 0 ≤ C)
    (u : ℕ → ℝ) (v : ℕ → (Fin n → ℝ) → ℝ)
    (jump : ∀ j, |u j| ≤ B * eulerJump τ p.Φ (p.w j) (p.w (j+1)))
    (space : ∀ j, ∀ᵐ x ∂domainMeasure U, |v j x| ≤ C * eulerDensity (p.g j) x)
    (m : ℕ) :
    (∑ j ∈ Finset.range m, (|u j| + τ * ∫ x, |v j x| ∂domainMeasure U)) ≤
      (B+C/lo)*H := by
  rw [Finset.sum_add_distrib,add_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (p.jump_budget hq lp m) bp)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => jump j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.spent hq m) (div_nonneg cp lp.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ formInclusion U (p.g j i) x := by
    obtain ⟨_,b⟩ := (p.w (j+1)).box
    rw [(p.pair j).1] at b
    exact b.mono fun _ h i => (h i).1
  obtain ⟨ig,eq⟩ := euler_density (p.g j) nn
  have est := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg (v j x))
    (ig.const_mul C) (space j)
  rw [integral_const_mul,eq] at est
  refine (mul_le_mul_of_nonneg_left est p.tp.le).trans ?_
  have b : τ*lo*(∑ i, eulerCost (p.g j i) 1) ≤
      eulerLoss (fun _ => lo) τ 1 p.Φ (p.w j) (p.w (j+1)) (p.g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have gn := eulerCost_nonneg (p.g j i) zero_lt_one ((nn.mono fun _ h => h i))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_refl lo) p.tp.le) gn).trans
      (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (div_nonneg cp lp.le))
  exact le_of_eq (by field_simp)

end SpatialRDAttractor.Entry
