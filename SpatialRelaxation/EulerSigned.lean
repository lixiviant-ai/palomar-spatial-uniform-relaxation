module

public import SpatialRelaxation.EulerCapDefect
public import SpatialRelaxation.EulerLinearIdentity

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}
    {τ M : ℝ} {d : S → ℝ} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}

noncomputable def eulerFirst (d : S → ℝ) (φ : (S → ℝ) → ℝ)
    (g : S → neumannForm U) (a : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :=
  let z := fun i => formInclusion U (g i) x
  ∑ k, ∑ i, d i * (g i).val.snd k x * a x k * fderiv ℝ φ z (Pi.single i 1)

theorem EulerPair.signed (pair : EulerPair U d τ Φ v w g)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {η : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) η a)
    (vb : ∀ᵐ x ∂domainMeasure U, |η x| ≤ M) :
    let L := fun x => η x * fderiv ℝ φ (w.val x) (Φ (v.val x) τ-w.val x)
    let T := fun x => eulerFirst d φ g a x + η x * eulerQuadratic d φ g x
    Integrable L (domainMeasure U) ∧ Integrable T (domainMeasure U) ∧
    (∫ x, L x ∂domainMeasure U) = τ * ∫ x, T x ∂domainMeasure U := by
  intro L T
  choose f ef step using pair.2
  let z := fun x i => formInclusion U (g i) x
  let p := fun x k i => (g i).val.snd k x
  let l := fun i x => (f i x-z x i)*(η x*fderiv ℝ φ (z x) (Pi.single i 1))
  let t := fun i x => ∑ k, p x k i * (a x k * fderiv ℝ φ (z x) (Pi.single i 1) +
    η x * fderiv ℝ (fderiv ℝ φ) (z x) (p x k) (Pi.single i 1))
  have h (i : S) : Integrable (l i) (domainMeasure U) ∧ Integrable (t i) (domainMeasure U) ∧
      (∫ x, l i x ∂domainMeasure U) = τ*d i*(∫ x, t i x ∂domainMeasure U) :=
    euler_linear_identity sm kg i g (step i) hv vb
  have el : L =ᵐ[domainMeasure U] fun x => ∑ i, l i x := by
    filter_upwards [ae_all_iff.mpr ef] with x hx
    let r := Φ (v.val x) τ-z x
    have er : r = ∑ i, r i • (Pi.single i (1:ℝ) : S → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    unfold L
    rw [pair.1]
    change η x * fderiv ℝ φ (z x) r = _
    conv_lhs => rw [er,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold l
    rw [map_smul,smul_eq_mul,hx i,mul_left_comm]
    rfl
  have et : T = fun x => ∑ i, d i * t i x := by
    funext x
    unfold T eulerFirst eulerQuadratic t
    dsimp only
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    unfold z p
    ring
  have il (i : S) (_ : i ∈ Finset.univ) := (h i).1
  have it (i : S) (_ : i ∈ Finset.univ) := (h i).2.1.const_mul (d i)
  rw [et]
  refine ⟨(integrable_finsetSum _ il).congr el.symm,integrable_finsetSum _ it,?_⟩
  rw [integral_congr_ae el,integral_finsetSum _ il,integral_finsetSum _ it,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).2.2,integral_const_mul,mul_assoc]

end SpatialRDAttractor.Entry
