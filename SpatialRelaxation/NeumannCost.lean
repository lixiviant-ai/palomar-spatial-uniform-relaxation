module

public import SpatialRelaxation.NeumannDefect
public import SpatialRelaxation.NeumannChain
public import SpatialRelaxation.NeumannGradient
public import SpatialRelaxation.NeumannCutCost

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {q : S → ℝ} {φ ζ : (S → ℝ) → ℝ}

noncomputable def testFlux (φ : (S → ℝ) → ℝ) (A : S → Fin n → Fin n → ℝ)
    (z : S → ℝ) (p : Fin n → S → ℝ) (k : Fin n) :=
  fderiv ℝ φ z (diffusion A (gradient z p) k)

set_option maxHeartbeats 600000 in
/-- Integrated diffusion error for a compact concentration coordinate.
Only the auxiliary shell cost is charged to entropy. The derivative
contributions are charged to square-root gradient energy. -/
theorem modal_diffusion_cost (b : NeumannBasis U) (j : b.ι)
    {L : ℝ} (he : ∀ᵐ x ∂domainMeasure U, |b.e j x| ≤ L)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (sz : ContDiff ℝ ∞ ζ) (kz : HasCompactSupport ζ)
    (bz : ∀ z, |ζ z| ≤ 1)
    {B : ℝ} (bp : 0 < B) (cost : ∀ z, (∀ i, 0 ≤ z i) → ζ z^2 ≤ B*entropy q z)
    (lo hi : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : S → Fin n → Fin n → ℝ) (d : ℝ), Elliptic lo hi A →
      |d| ≤ hi → (∀ z, ζ z ≠ 1 → ∀ g : Fin n → S → ℝ, ∀ k,
        fderiv ℝ φ z (diffusion A g k) = d * fderiv ℝ φ z (g k)) →
      ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ)
        (R : (Fin n → ℝ) → ℝ),
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => Real.sqrt (u x i)) (fun x k => p x k i)) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) →
      Integrable (fun x => ‖p x‖^2) (domainMeasure U) →
      Integrable R (domainMeasure U) →
      (∀ k, MemLp (fun x => testFlux φ A (u x) (p x) k) 2 (domainMeasure U)) →
      |(∫ x, b.e j x * R x - ∑ k, (b.w j).val.snd k x * testFlux φ A (u x) (p x) k ∂domainMeasure U) -
        ((∫ x, b.e j x * R x ∂domainMeasure U) -
          b.μ j*d*(∫ x, b.e j x * φ (u x) ∂domainMeasure U))| ≤
      C*((∫ x, entropy q (u x) ∂domainMeasure U) + (∫ x, ‖p x‖^2 ∂domainMeasure U)) := by
  obtain ⟨M,mp,dm⟩ := test_discrepancy_bound n lo hi sm kg
  obtain ⟨P,pp,gp⟩ := test_gradient_bound n sz kz
  have jp := b.nonneg j
  refine ⟨M+2*b.μ j*L^2*B+4*L^2*P,by positivity,?_⟩
  intro A d ell hd shell u p R nn grad ie ip ir mf
  have hf := concentration_chain nn grad sm kg
  have hζ := concentration_chain nn grad sz kz
  let D := domainMeasure U
  let E := ∫ x, entropy q (u x) ∂D
  let F := ∫ x, ‖p x‖^2 ∂D
  have fp : 0 ≤ F := integral_nonneg fun _ => sq_nonneg _
  have ep : 0 ≤ E := integral_nonneg_of_ae (nn.mono fun x hx =>
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (cost _ hx)) bp)
  have ez : (∫ x, ζ (u x)^2 ∂D) ≤ B*E := by
    unfold E
    rw [← integral_const_mul]
    exact integral_mono_ae hζ.1.integrable_sq (ie.const_mul _) (nn.mono fun x hx => cost _ hx)
  let a := fun x k => fderiv ℝ φ (u x) (gradient (u x) (p x) k)
  let w := fun x k => fderiv ℝ ζ (u x) (gradient (u x) (p x) k)
  let G := fun x k => testFlux φ A (u x) (p x) k
  have ed := (integrated_test_bound (F := fun x k => G x k - d*a x k) ip
    (fun k => ((mf k).sub ((hf.2.1 k).const_mul d)).aestronglyMeasurable)
    (ae_of_all _ fun x => dm (u x) (p x) A ell d hd)).2
  have ew := (integrated_test_bound (F := w) ip (fun k => (hζ.2.1 k).aestronglyMeasurable)
    (ae_of_all _ fun x => gp (u x) (p x))).2
  refine (b.diffusion_defect j hf hζ ir mf he (ae_of_all _ fun x => bz (u x)) d
    (ae_of_all _ fun x hx k => shell _ hx _ k)).trans ?_
  refine (add_le_add ed (add_le_add (mul_le_mul_of_nonneg_left ez (by positivity))
    (mul_le_mul_of_nonneg_left ew (by positivity)))).trans ?_
  change M*F+(2*b.μ j*L^2*(B*E)+4*L^2*(P*F)) ≤ (M+2*b.μ j*L^2*B+4*L^2*P)*(E+F)
  linarith only [show 0 ≤ M*E by positivity,show 0 ≤ 2*b.μ j*L^2*B*F by positivity,
    show 0 ≤ 4*L^2*P*E by positivity]

end SpatialRDAttractor.Entry

