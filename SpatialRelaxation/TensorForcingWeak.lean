module

public import SpatialRelaxation.EulerTimeWeak
public import SpatialRelaxation.TensorWeakAlgebra
public import SpatialRelaxation.TensorIntegrals
public import SpatialRelaxation.TensorCorrectionIntegral

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T M L lo hi Z : ℝ} {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {v : ℝ × (Fin n → ℝ) → S → ℝ}
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    {η : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ × (Fin n → ℝ) → Fin n → ℝ}

set_option maxHeartbeats 800000 in
theorem tensor_forcing_weak (D : TensorCoefficients U S lo hi Z) (W : ℝ) (N : Network S E) (tp : 0 < T)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) (mv : Measurable v)
    (nv : ∀ z i, 0 ≤ v z i)
    (grad : ∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
      (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k))
    (mg : ∀ i, Measurable (g i))
    (mem : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    (me : Measurable η) (ma : Measurable a)
    (be : ∀ z, 0 ≤ z.1 → |η z| ≤ M) (ba : ∀ z, 0 ≤ z.1 → ∀ k, |a z k| ≤ L)
    (ha : ∀ t ≥ 0, SobolevGradient (domainMeasure U) (fun x => η (t,x)) (fun x k => a (t,x) k))
    (idrift : Integrable (fun z => (∑ k, D.b z k * a z k) * φ (v z)) (cylMeasure U T)) :
    let P := fun z k i => g i z k
    let r := fun z => gradient (v z) (P z)
    capForcing U T φ (fun t x => η (t,x)) (fun t x => a (t,x)) v r
      (fun i z => N.field (v z) i) (fun i k z => (∑ l, D.A z i k l * r z l i) - D.b z k * (v z i - W)) =
    (∫ t in (0:ℝ)..T, ∫ x, η (t,x)*rate N φ (v (t,x)) (P (t,x)) (D.A (t,x)) -
      ∑ k, a (t,x) k * fderiv ℝ φ (v (t,x)) (diffusion (D.A (t,x)) (r (t,x)) k)
        ∂domainMeasure U) + ∫ z, (∑ k, D.b z k * a z k) * φ (v z) ∂cylMeasure U T := by
  intro P r
  let μ := cylMeasure U T
  let A := fun i z => (η z*fderiv ℝ φ (v z) (Pi.single i 1))*N.field (v z) i
  let B := fun i k z => (η z*fderiv ℝ (fderiv ℝ φ) (v z) (r z k) (Pi.single i 1) +
    fderiv ℝ φ (v z) (Pi.single i 1)*a z k)*((∑ l, D.A z i k l * r z l i) - D.b z k * (v z i - W))
  let G := fun i z => A i z - ∑ k, B i k z
  have hi (i) : Integrable (A i) μ ∧ ∀ k, Integrable (B i k) μ :=
    tensor_integrals D W N sm kg mv mg mem me ma be ba i
  have ib (i) := integrable_finsetSum Finset.univ fun k _ => (hi i).2 k
  have ig (i : S) (_ : i ∈ Finset.univ) : Integrable (G i) μ := (hi i).1.sub (ib i)
  have e : capForcing U T φ (fun t x => η (t,x)) (fun t x => a (t,x)) v r
      (fun i z => N.field (v z) i) (fun i k z => (∑ l, D.A z i k l * r z l i) - D.b z k * (v z i - W)) = ∫ z, ∑ i, G i z ∂μ := by
    rw [integral_finsetSum _ ig]
    unfold capForcing
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold G
    rw [integral_sub (hi i).1 (ib i),integral_finsetSum _ (fun k _ => (hi i).2 k)]
  let H := fun z => (∑ k, D.b z k * a z k) * φ (v z)
  let X := fun z => η z * rate N φ (v z) (P z) (D.A z) -
    ∑ k, a z k * fderiv ℝ φ (v z) (diffusion (D.A z) (r z) k)
  let Q := fun z => ∑ k, D.b z k * (η z * fderiv ℝ (fderiv ℝ φ) (v z) (r z k)
      (fun i => v z i-W) + (fderiv ℝ φ (v z) (fun i => v z i-W) - φ (v z)) * a z k)
  have q : Integrable Q μ ∧ (∫ z, Q z ∂μ) = 0 :=
    tensor_correction_integral D W sm kg mv nv grad mem me ma be ba ha
  have eq : (fun z => ∑ i, G i z) = fun z => X z + H z + Q z :=
    funext fun z => tensor_weak_algebra N φ (v z) (P z) (D.A z) (D.b z) W (η z) (a z)
  have ix : Integrable X μ := by
    refine (((integrable_finsetSum _ ig).sub q.1).sub idrift).congr (ae_of_all _ fun z => ?_)
    change (∑ i, G i z) - Q z - H z = X z
    rw [congrFun eq z,add_sub_cancel_right,add_sub_cancel_right]
  rw [e,eq,integral_add (show Integrable (fun z => X z + H z) μ from ix.add idrift) q.1,q.2,add_zero,integral_add ix idrift,euler_interval tp ix]

end SpatialRDAttractor.Entry
