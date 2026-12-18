module

public import SpatialRelaxation.TensorLinearIdentity
public import SpatialRelaxation.TensorSumBound
public import SpatialRelaxation.TensorFlux

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ} {M : ℝ}

set_option maxHeartbeats 800000 in
theorem tensor_linear (lo hi B : ℝ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mp : 0 ≤ M) (i : S) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : TensorSlab U S lo hi B)
      (g : S → neumannForm U) (f : DomainL2 U) (t : ℝ),
    0 < t → TensorStep t C.A C.b i f (g i) →
    (∀ᵐ x ∂domainMeasure U, ∀ j, 0 ≤ formInclusion U (g j) x) →
    ∀ (v : (Fin n → ℝ) → ℝ) (a : (Fin n → ℝ) → Fin n → ℝ),
    SobolevGradient (domainMeasure U) v a →
    (∀ᵐ x ∂domainMeasure U, |v x| ≤ M) →
    let w := fun x j => formInclusion U (g j) x
    |∫ x, (f x - w x i)*(v x * fderiv ℝ φ (w x) (Pi.single i 1)) ∂domainMeasure U| ≤
      t*(K*(1 + (∫ x, ∑ k, (a x k)^2 ∂domainMeasure U) + ∑ j, eulerCost (g j) 1)) := by
  let F := fun z => fderiv ℝ φ z (Pi.single i 1)
  have sf : ContDiff ℝ 1 F :=
    (sm.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have dF (z r : S → ℝ) : fderiv ℝ F z r =
      fderiv ℝ (fderiv ℝ φ) z r (Pi.single i 1) := by
    have sd : ContDiff ℝ 1 (fderiv ℝ φ) := sm.fderiv_right (by simp)
    unfold F
    rw [fderiv_clm_apply (sd.differentiable one_ne_zero z)
      (differentiableAt_const (Pi.single i 1))]
    simp
  obtain ⟨D,dp,h⟩ := tensor_flux sf (kg.fderiv_apply ℝ (Pi.single i 1)) mp
  let K := (n * (n * (|hi| * (D * 2)) + |B| * D))
  refine ⟨K+1,by unfold K; positivity,?_⟩
  intro C g f t tp e nn v a hv vb w
  let p := fun x k j => (g j).val.snd k x
  obtain ⟨_,_,eq⟩ := tensor_linear_identity C sm kg i g e hv vb
  dsimp only [w]
  rw [eq,abs_mul,abs_of_pos tp]
  apply mul_le_mul_of_nonneg_left _ tp.le
  apply tensor_integrate g nn hv
  filter_upwards [nn,vb,C.ha,C.hb] with x hx hy ha hb
  let Y := ∑ k, (a x k)^2
  have yn : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have zn : 0 ≤ eulerDensity g x := Finset.sum_nonneg fun k _ => floorSum_nonneg hx _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show K ≤ K+1 by linarith)
    (add_nonneg (add_nonneg zero_le_one yn) zn))
  let G := fun k => a x k * F (w x) + v x * fderiv ℝ (fderiv ℝ φ) (w x) (p x k) (Pi.single i 1)
  refine tensor_sum_bound (p := p x) dp yn hx i (C.A x i) (C.b x) G (ha.coeff_le i) hb ?_
  intro k l
  have b := h (w x) (p x k) (p x l) i (a x k) (v x) hx hy
  rw [dF] at b
  have sub : (a x k)^2 ≤ Y := Finset.single_le_sum (f := fun j => (a x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  exact ⟨b.1.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_left sub _) _) dp.le),
    b.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right sub _) _) dp.le)⟩

end SpatialRDAttractor.Entry
