module

public import SpatialRelaxation.FaceExistence
public import SpatialRelaxation.TensorWeakIdentity
public import SpatialRelaxation.TensorAverage

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi Z : ℝ} {r : S → ℝ} {u₀ : (Fin n → ℝ) → S → ℝ}

theorem tensor_existence (D : TensorCoefficients U S lo hi Z)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U)) :
    ∃ u p, AverageData (domainMeasure U) N (fun t x => D.A (t,x)) (fun t x => D.b (t,x)) u₀ u p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
      RootGradientLaw (SobolevGradient (domainMeasure U)) u p := by
  classical
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨v,g,mv,nv,mg,grad,est,weak⟩ :=
    tensor_weak_identity D op bd conn lip hr hl mi ini fin
  exact tensor_average D op bd hl
    mi ini fin mv nv mg grad est weak

theorem tensor_proper_face (D : TensorCoefficients U S lo hi Z)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U))
    (hh : 0 < hi) (fail : ¬ N.Seeded (fun i => ∫ x, u₀ x i ∂domainMeasure U)) :
    let P := N.closure {i | 0 < ∫ x, u₀ x i ∂domainMeasure U}
    P ≠ univ ∧ N.ClosedSupport P ∧ ∃ u p,
      AverageData (domainMeasure U) N (fun t x => D.A (t,x)) (fun t x => D.b (t,x)) u₀ u p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
      RootGradientLaw (SobolevGradient (domainMeasure U)) u p ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u₀ x i = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u t x i = 0) := by
  apply proper_face_of_existence op bd conn.nonempty hr hh mi ini fin fail
  intro P _ hP
  exact tensor_existence D op bd conn lip hP hl mi ini fin

end SpatialRDAttractor.Entry
