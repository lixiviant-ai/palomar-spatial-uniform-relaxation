module

public import SpatialRelaxation.FaceExistence
public import SpatialRelaxation.EulerWeakIdentity
public import SpatialRelaxation.EulerAdmitted

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi : ℝ} {r d : S → ℝ} {u₀ : (Fin n → ℝ) → S → ℝ}

theorem scalar_existence
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U)) :
    ∃ u p, AverageData (domainMeasure U) N (fun _ _ => spatialDiagonal n d) 0 u₀ u p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
      RootGradientLaw (SobolevGradient (domainMeasure U)) u p := by
  classical
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨v,g,mv,nv,mg,grad,est,weak⟩ :=
    euler_weak_identity op bd conn lip hr hl (fun i => (hd i).1) mi ini fin
  exact euler_average op bd hl lh (fun i => (hd i).1) (fun i => (hd i).2)
    mi ini fin mv nv mg grad est weak

theorem scalar_proper_face
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U))
    (fail : ¬ N.Seeded (fun i => ∫ x, u₀ x i ∂domainMeasure U)) :
    let P := N.closure {i | 0 < ∫ x, u₀ x i ∂domainMeasure U}
    P ≠ univ ∧ N.ClosedSupport P ∧ ∃ u p,
      AverageData (domainMeasure U) N (fun _ _ => spatialDiagonal n d) 0 u₀ u p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
      RootGradientLaw (SobolevGradient (domainMeasure U)) u p ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u₀ x i = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u t x i = 0) := by
  apply proper_face_of_existence op bd conn.nonempty hr (hl.trans_le lh) mi ini fin fail
  intro P _ hP
  exact scalar_existence op bd conn lip hP hl lh hd mi ini fin

end SpatialRDAttractor.Entry
