module

public import SpatialRelaxation.ClassicalGreen

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {d : S → ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

theorem green_integrable [IsFiniteMeasure (domainMeasure U)] (op : IsOpen U)
    (bd : Bornology.IsBounded U) {f : (Fin n → ℝ) → ℝ} (cf : Continuous f) :
    Integrable f (domainMeasure U) := by
  obtain ⟨C,b⟩ := bd.isCompact_closure.exists_bound_of_continuousOn cf.continuousOn
  exact (integrable_const C).mono' cf.aestronglyMeasurable
    ((domainSupport op).mono fun x hx => b x (subset_closure hx))

set_option maxHeartbeats 900000 in
/-- Insert the differentiated nonlinear test in the scalar Green formula.
The product rule gives the Hessian and the spatial test terms separately. -/
theorem ClassicalGreen.slice [IsProbabilityMeasure (domainMeasure U)] [DecidableEq S]
    (h : ClassicalGreen U N d u V) (op : IsOpen U) (bd : Bornology.IsBounded U)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ)
    {η : ℝ × (Fin n → ℝ) → ℝ} (se : ContDiff ℝ ∞ η)
    (t : ℝ) (tp : 0 ≤ t) :
    let r := fun x (k : Fin n) => fderiv ℝ (u t) x (Pi.single k 1)
    let a := fun x (k : Fin n) => fderiv ℝ η (t,x) (0,Pi.single k 1)
    (∫ x, ∑ i, ((η (t,x)*fderiv ℝ φ (u t x) (Pi.single i 1))*N.field (u t x) i -
      ∑ k, (η (t,x)*fderiv ℝ (fderiv ℝ φ) (u t x) (r x k) (Pi.single i 1) +
        fderiv ℝ φ (u t x) (Pi.single i 1)*a x k)*(d i*r x k i)) ∂domainMeasure U) =
    ∫ x, η (t,x) * fderiv ℝ φ (u t x) (V t x) ∂domainMeasure U := by
  intro r a
  let e := fun j => (Pi.single j 1 : S → ℝ)
  let F := fun i y => fderiv ℝ φ y (e i)
  let ψ := fun i x => η (t,x)*F i (u t x)
  let flux := fun i x => ∑ k, coordGradient (ψ i) x k * (d i * r x k i)
  have sd : ContDiff ℝ 1 (fderiv ℝ φ) := sm.fderiv_right (by simp)
  have sf (i) : ContDiff ℝ 1 (F i) := sd.clm_apply contDiff_const
  have st : ContDiff ℝ 1 (fun x => η (t,x)) :=
    (se.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have test (i) : ContDiff ℝ 1 (ψ i) := st.mul ((sf i).comp (h.cx t))
  have deriv (i x k) : coordGradient (ψ i) x k =
      η (t,x)*fderiv ℝ (fderiv ℝ φ) (u t x) (r x k) (e i) + F i (u t x)*a x k := by
    have he := (se.differentiable (by simp) (t,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    have hf := ((sf i).differentiable one_ne_zero (u t x)).hasFDerivAt.comp x
      (((h.cx t).differentiable one_ne_zero x).hasFDerivAt)
    have de : fderiv ℝ (F i) (u t x) (r x k) =
        fderiv ℝ (fderiv ℝ φ) (u t x) (r x k) (e i) := by
      unfold F
      rw [fderiv_clm_apply (sd.differentiable one_ne_zero _) (differentiableAt_const (e i))]
      simp
    have mul := DFunLike.congr_fun (he.mul hf).fderiv (Pi.single k 1)
    rw [← de]
    exact mul
  have iv : Continuous (V t) := h.cv.comp (continuous_const.prodMk continuous_id)
  have ir := N.continuousField.comp (h.cx t).continuous
  have ig (i : S) : Integrable (flux i) (domainMeasure U) := by
    refine green_integrable op bd (continuous_finsetSum _ fun k _ => ?_)
    exact (((test i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (continuous_const.mul ((continuous_apply i).comp
        (((h.cx t).continuous_fderiv one_ne_zero).clm_apply continuous_const)))
  have it (i : S) : Integrable (fun x => ψ i x * N.field (u t x) i) (domainMeasure U) :=
    green_integrable op bd ((test i).continuous.mul ((continuous_apply i).comp ir))
  have ivt (i : S) : Integrable (fun x => ψ i x * V t x i) (domainMeasure U) :=
    green_integrable op bd ((test i).continuous.mul ((continuous_apply i).comp iv))
  have eq (i) :
      (∫ x, ψ i x * N.field (u t x) i - flux i x ∂domainMeasure U) =
        ∫ x, ψ i x * V t x i ∂domainMeasure U := by
    have g := h.green t tp i (ψ i) (test i)
    simp_rw [mul_sub] at g
    rw [integral_sub (ivt i) (it i)] at g
    rw [integral_sub (it i) (ig i)]
    unfold flux r
    linarith only [g]
  refine Eq.trans (b := ∫ x, ∑ i, (ψ i x * N.field (u t x) i - flux i x) ∂domainMeasure U) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with x
    simp only [flux,deriv,ψ,F,e]
  have row (i) : Integrable (fun x => ψ i x * N.field (u t x) i - flux i x) (domainMeasure U) :=
    (it i).sub (ig i)
  rw [integral_finsetSum _ fun i _ => row i]
  simp_rw [eq]
  rw [← integral_finsetSum _ fun i _ => ivt i]
  apply integral_congr_ae
  filter_upwards with x
  have b : V t x = ∑ i, V t x i • e i := by
    funext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [b,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  unfold ψ F
  ring

end SpatialRDAttractor.Entry
