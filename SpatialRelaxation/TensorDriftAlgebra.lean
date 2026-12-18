module

public import SpatialRelaxation.TensorSigned

@[expose] public section
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S] [DecidableEq S]
    {lo hi R : ℝ}

noncomputable def tensorFirstPart (C : TensorSlab U S lo hi R) (φ : (S → ℝ) → ℝ)
    (g : S → neumannForm U) (a : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :=
  let z := fun i => formInclusion U (g i) x
  (∑ k, ∑ i, (∑ l, C.A x i k l * (g i).val.snd l x) *
    a x k * fderiv ℝ φ z (Pi.single i 1)) - ∑ k, C.b x k * a x k * φ z

noncomputable def tensorDiffPart (C : TensorSlab U S lo hi R) (φ : (S → ℝ) → ℝ)
    (g : S → neumannForm U) (x : Fin n → ℝ) :=
  let z := fun i => formInclusion U (g i) x
  let p := fun k i => (g i).val.snd k x
  ∑ k, ∑ i, (∑ l, C.A x i k l * p l i) *
    fderiv ℝ (fderiv ℝ φ) z (p k) (Pi.single i 1)

private theorem drift_sum (z : S → ℝ) (b : ℝ) (D : (S → ℝ) →L[ℝ] ℝ) :
    (∑ i, b * z i * D (Pi.single i 1)) = b * D z := by
  have eq : z = ∑ i, z i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [eq,map_sum,Finset.mul_sum]
  simp only [map_smul,smul_eq_mul,mul_assoc]

/-- Adding the transport of the chain-rule correction leaves drift only
on the derivative of the spatial test. -/
theorem tensor_drift_algebra (C : TensorSlab U S lo hi R) (φ : (S → ℝ) → ℝ)
    (g : S → neumannForm U) (a : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (v : ℝ) :
    let z := fun i => formInclusion U (g i) x
    let p := fun k i => (g i).val.snd k x
    tensorFirst C φ g a x + v * tensorQuadratic C φ g x +
      (∑ k, C.b x k * (a x k * (fderiv ℝ φ z z - φ z) +
        v * fderiv ℝ (fderiv ℝ φ) z (p k) z)) =
      tensorFirstPart C φ g a x + v * tensorDiffPart C φ g x := by
  intro z p
  unfold tensorFirst tensorQuadratic tensorFirstPart tensorDiffPart
  dsimp only
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have eq (i : S) : C.b x k * formInclusion U (g i) x * a x k =
      C.b x k * a x k * formInclusion U (g i) x := by ring
  simp only [sub_mul,Finset.sum_sub_distrib,eq,drift_sum]
  unfold z p
  ring

end SpatialRDAttractor.Entry
