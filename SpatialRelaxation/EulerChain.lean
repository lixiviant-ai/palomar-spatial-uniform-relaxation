module

public import SpatialRelaxation.NeumannChainBase
public import SpatialRelaxation.NeumannProduct
public import SpatialRelaxation.NeumannFormEnergy

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The spatial test times a partial derivative of the renormalization
is an admissible Sobolev test of the discrete diffusion equation. -/
theorem euler_chain {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (g : S → neumannForm U)
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    {M : ℝ} (bv : ∀ᵐ x ∂domainMeasure U, |v x| ≤ M) (i : S) :
    let w := fun x j => formInclusion U (g j) x
    let p := fun x k j => (g j).val.snd k x
    let F := fun z => fderiv ℝ φ z (Pi.single i 1)
    SobolevGradient (domainMeasure U) (fun x => v x * F (w x))
      (fun x k => a x k * F (w x) + v x * fderiv ℝ F (w x) (p x k)) := by
  intro w p F
  have sf : ContDiff ℝ 1 F :=
    (sm.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have kf : HasCompactSupport F := kg.fderiv_apply ℝ (Pi.single i 1)
  obtain ⟨L,b⟩ := kf.exists_bound_of_continuous sf.continuous
  have bf : ∀ᵐ x ∂domainMeasure U, |F (w x)| ≤ L :=
    Filter.Eventually.of_forall fun x => by rw [← Real.norm_eq_abs]; exact b _
  have h := form_vector_chain (v := w) (p := p) (fun j => form_gradient (g j)) sf kf
  have eq (x k) : v x * fderiv ℝ F (w x) (p x k) + F (w x) * a x k =
      a x k * F (w x) + v x * fderiv ℝ F (w x) (p x k) := by ring
  simpa only [eq] using hv.product h bv bf

end SpatialRDAttractor.Entry

