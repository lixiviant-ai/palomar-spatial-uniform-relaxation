module

public import SpatialRelaxation.TensorPath
public import SpatialRelaxation.TensorLinearIdentity

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}
    {τ M lo hi R : ℝ} {C : TensorSlab U S lo hi R} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}

noncomputable def tensorFirst (C : TensorSlab U S lo hi R) (φ : (S → ℝ) → ℝ)
    (g : S → neumannForm U) (a : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :=
  let z := fun i => formInclusion U (g i) x
  ∑ k, ∑ i, ((∑ l, C.A x i k l * (g i).val.snd l x) - C.b x k * z i) *
    a x k * fderiv ℝ φ z (Pi.single i 1)

noncomputable def tensorQuadratic (C : TensorSlab U S lo hi R) (φ : (S → ℝ) → ℝ)
    (g : S → neumannForm U) (x : Fin n → ℝ) :=
  let z := fun i => formInclusion U (g i) x
  let r := fun k i => (g i).val.snd k x
  ∑ k, ∑ i, ((∑ l, C.A x i k l * r l i) - C.b x k * z i) *
    fderiv ℝ (fderiv ℝ φ) z (r k) (Pi.single i 1)

theorem TensorPair.signed (pair : TensorPair C τ Φ v w g)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {η : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) η a)
    (vb : ∀ᵐ x ∂domainMeasure U, |η x| ≤ M) :
    let L := fun x => η x * fderiv ℝ φ (w.val x) (Φ (v.val x) τ-w.val x)
    let T := fun x => tensorFirst C φ g a x + η x * tensorQuadratic C φ g x
    Integrable L (domainMeasure U) ∧ Integrable T (domainMeasure U) ∧
    (∫ x, L x ∂domainMeasure U) = τ * ∫ x, T x ∂domainMeasure U := by
  intro L T
  choose f ef step using pair.2
  let z := fun x i => formInclusion U (g i) x
  let p := fun x k i => (g i).val.snd k x
  let l := fun i x => (f i x-z x i)*(η x*fderiv ℝ φ (z x) (Pi.single i 1))
  let t := fun i x => ∑ k, ((∑ l, C.A x i k l * p x l i) - C.b x k * z x i) *
    (a x k * fderiv ℝ φ (z x) (Pi.single i 1) +
    η x * fderiv ℝ (fderiv ℝ φ) (z x) (p x k) (Pi.single i 1))
  have h (i : S) : Integrable (l i) (domainMeasure U) ∧ Integrable (t i) (domainMeasure U) ∧
      (∫ x, l i x ∂domainMeasure U) = τ*(∫ x, t i x ∂domainMeasure U) :=
    tensor_linear_identity C sm kg i g (step i) hv vb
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
  have et : T = fun x => ∑ i, t i x := by
    funext x
    unfold T tensorFirst tensorQuadratic t
    dsimp only
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    unfold z p
    ring
  have il (i : S) (_ : i ∈ Finset.univ) := (h i).1
  have it (i : S) (_ : i ∈ Finset.univ) := (h i).2.1
  rw [et]
  refine ⟨(integrable_finsetSum _ il).congr el.symm,integrable_finsetSum _ it,?_⟩
  rw [integral_congr_ae el,integral_finsetSum _ il,integral_finsetSum _ it,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (h i).2.2

end SpatialRDAttractor.Entry


