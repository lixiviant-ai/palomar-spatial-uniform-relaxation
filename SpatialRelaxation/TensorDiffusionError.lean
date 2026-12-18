module

public import SpatialRelaxation.TensorDriftCancel
public import SpatialRelaxation.TensorCapDefect
public import SpatialRelaxation.TensorQuadraticInt

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {τ H M : ℝ} {q : S → ℝ} {lo hi Z : ℝ}

theorem TensorPath.diffusion_error (p : TensorPath U N q lo hi Z τ H) (j : ℕ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {η : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (me : Measurable η) (hv : SobolevGradient (domainMeasure U) η a)
    (vb : ∀ᵐ x ∂domainMeasure U, |η x| ≤ M) :
    let y := (p.w (j+1)).val
    let f := fun x => p.Φ ((p.w j).val x) τ
    |(∫ x, η x * φ (f x) ∂domainMeasure U) - eulerProbe φ η (p.w (j+1)) -
      τ*(∫ x, tensorFirstPart (p.C j) φ (p.g j) a x ∂domainMeasure U)| ≤
    |∫ x, η x * (φ (f x)-φ (y x)-fderiv ℝ φ (y x) (f x-y x)) ∂domainMeasure U| +
      τ * ∫ x, |η x * tensorDiffPart (p.C j) φ (p.g j) x| ∂domainMeasure U := by
  intro y f
  let μ := domainMeasure U
  let L := fun x => η x * fderiv ℝ φ (y x) (f x-y x)
  let A := tensorFirstPart (p.C j) φ (p.g j) a
  let Q := fun x => η x * tensorDiffPart (p.C j) φ (p.g j) x
  have bn : ∀ᵐ x ∂μ, ‖η x‖ ≤ M := by simpa only [Real.norm_eq_abs] using vb
  obtain ⟨B,b⟩ := kg.exists_bound_of_continuous sm.continuous
  have it (u : (Fin n → ℝ) → S → ℝ) (hu : Measurable u) :
      Integrable (fun x => η x * φ (u x)) μ := by
    refine Integrable.bdd_mul ?_ me.aestronglyMeasurable bn
    exact (integrable_const B).mono' (sm.continuous.measurable.comp hu).aestronglyMeasurable
      (ae_of_all _ fun x => b _)
  have iy := it y (p.w (j+1)).meas
  have hf := it f ((p.ct τ p.tp.le).measurable.comp (p.w j).meas)
  have iq : Integrable Q μ := (tensor_quadratic_int sm kg (p.C j) (p.g j)).bdd_mul
    me.aestronglyMeasurable bn
  obtain ⟨il,iat,h⟩ := (p.pair j).transport sm kg hv vb
  change Integrable L μ at il
  change Integrable (fun x => A x + Q x) μ at iat
  have ia : Integrable A μ := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using iat.sub iq
  change (∫ x, L x ∂μ) = τ * ∫ x, A x + Q x ∂μ at h
  rw [integral_add ia iq] at h
  have eq : (∫ x, η x * (φ (f x)-φ (y x)-fderiv ℝ φ (y x) (f x-y x)) ∂μ) =
      (∫ x, η x * φ (f x) ∂μ) - eulerProbe φ η (p.w (j+1)) - ∫ x, L x ∂μ := by
    simp_rw [mul_sub]
    have ix : Integrable (fun x => η x * φ (f x) - η x * φ (y x)) μ := hf.sub iy
    exact (integral_sub ix il).trans (congrArg (fun t => t - ∫ x, L x ∂μ)
      (integral_sub hf iy))
  rw [eq,h]
  have key (u a b : ℝ) : |u-τ*a| ≤ |u-τ*(a+b)| + τ*|b| := by
    have ab : τ*|b| = |τ*b| := by rw [abs_mul,abs_of_pos p.tp]
    rw [ab]
    exact (show |u-τ*a| = |u-τ*(a+b)+τ*b| by congr 1; ring).le.trans (abs_add_le _ _)
  exact (key _ _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs p.tp.le))

end SpatialRDAttractor.Entry

