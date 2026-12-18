module

public import SpatialRelaxation.TensorBound
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}

private theorem test_weighted_bound (n : ℕ) (L : ℝ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : S → ℝ) (p r : Fin n → S → ℝ),
      (∀ k, ‖r k‖ ≤ |L| * ‖gradient z p‖) →
      (∑ k, (fderiv ℝ φ z (r k))^2) ≤ C * ‖p‖^2 := by
  let F := fun z => ‖fderiv ℝ φ z‖ * (|L| * (2 * √‖z‖))
  have cont : Continuous F := by
    have c := sm.continuous_fderiv (by simp)
    unfold F
    fun_prop
  obtain ⟨M,hM⟩ := IsCompact.exists_bound_of_continuousOn (kg.fderiv ℝ) cont.continuousOn
  refine ⟨(n:ℝ)*M^2+1,by positivity,?_⟩
  intro z p r hr
  have grad : ‖gradient z p‖ ≤ 2 * √‖z‖ * ‖p‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have e := (le_abs_self (z i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i)
    rw [gradient,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*√(z i))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (by norm_num))
      ((norm_le_pi_norm (p k) i).trans (norm_le_pi_norm p k)) (norm_nonneg _) (by positivity)
  have point (k) : ‖fderiv ℝ φ z (r k)‖ ≤ |M| * ‖p‖ := by
    by_cases hz : z ∈ tsupport (fderiv ℝ φ)
    · refine ((fderiv ℝ φ z).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_left ((hr k).trans
        (mul_le_mul_of_nonneg_left grad (abs_nonneg _))) (norm_nonneg _)).trans ?_
      rw [← mul_assoc |L|,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self (F z)).trans
        ((hM z hz).trans (le_abs_self M))) (norm_nonneg _)
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    rw [e,zero_apply,norm_zero]
    positivity
  calc
    _ ≤ ∑ _ : Fin n, M^2 * ‖p‖^2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (point k) 2
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

/-- Compact concentration cutoffs have gradient energy controlled by the
root-gradient energy, with no additive constant. -/
theorem test_gradient_bound (n : ℕ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : S → ℝ) (p : Fin n → S → ℝ),
      (∑ k, (fderiv ℝ φ z (gradient z p k))^2) ≤ C * ‖p‖^2 := by
  obtain ⟨C,cp,b⟩ := test_weighted_bound n 1 sm kg
  refine ⟨C,cp,fun z p => b z p _ (fun k => ?_)⟩
  rw [abs_one,one_mul]
  exact norm_le_pi_norm _ _

theorem test_flux_bound (n : ℕ) (lo hi : ℝ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : S → ℝ) (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ),
      Elliptic lo hi A →
      (∑ k, (fderiv ℝ φ z (diffusion A (gradient z p) k))^2) ≤ C * ‖p‖^2 := by
  obtain ⟨C,cp,b⟩ := test_weighted_bound n (n*hi) sm kg
  exact ⟨C,cp,fun z p A h => b z p _ fun k => (h.norm_diffusion _ k).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))⟩

theorem test_discrepancy_bound (n : ℕ) (lo hi : ℝ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : S → ℝ) (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ),
      Elliptic lo hi A → ∀ d : ℝ, |d| ≤ hi →
      (∑ k, (fderiv ℝ φ z (diffusion A (gradient z p) k) -
        d * fderiv ℝ φ z (gradient z p k))^2) ≤ C * ‖p‖^2 := by
  obtain ⟨C,cp,b⟩ := test_weighted_bound n (n*hi+hi) sm kg
  refine ⟨C,cp,?_⟩
  intro z p A h d hd
  let r := fun k => diffusion A (gradient z p) k - d • gradient z p k
  have e (k) : ‖r k‖ ≤ |n*hi+hi| * ‖gradient z p‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have le := mul_le_mul hd (norm_le_pi_norm (gradient z p) k) (norm_nonneg _)
      ((abs_nonneg d).trans hd)
    refine (add_le_add (h.norm_diffusion _ k) le).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  simpa only [r,map_sub,map_smul,smul_eq_mul] using b z p r e

theorem test_bound_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {p : X → Fin n → S → ℝ} {F : X → Fin n → ℝ} {C : ℝ}
    (energy : Integrable (fun x => ‖p x‖^2) μ)
    (m : ∀ k, AEStronglyMeasurable (fun x => F x k) μ)
    (b : ∀ᵐ x ∂μ, (∑ k, (F x k)^2) ≤ C * ‖p x‖^2) (k : Fin n) :
    MemLp (fun x => F x k) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (m k)).mpr
  refine (energy.const_mul C).mono' ((m k).norm.pow 2) ?_
  filter_upwards [b] with x hx
  simp only [Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (F x k))]
  exact (Finset.single_le_sum (f := fun i => (F x i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans hx

theorem integrated_test_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {p : X → Fin n → S → ℝ} {F : X → Fin n → ℝ} {C : ℝ}
    (energy : Integrable (fun x => ‖p x‖^2) μ)
    (m : ∀ k, AEStronglyMeasurable (fun x => F x k) μ)
    (b : ∀ᵐ x ∂μ, (∑ k, (F x k)^2) ≤ C * ‖p x‖^2) :
    Integrable (fun x => ∑ k, (F x k)^2) μ ∧
      (∫ x, ∑ k, (F x k)^2 ∂μ) ≤ C * (∫ x, ‖p x‖^2 ∂μ) := by
  have a := energy.const_mul C
  have i : Integrable (fun x => ∑ k, (F x k)^2) μ :=
    integrable_finsetSum _ fun k _ => (test_bound_memLp energy m b k).integrable_sq
  rw [← integral_const_mul]
  exact ⟨i,integral_mono_ae i a b⟩

end SpatialRDAttractor.Entry
