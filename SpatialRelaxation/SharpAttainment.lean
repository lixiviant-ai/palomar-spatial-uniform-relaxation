module

public import SpatialRelaxation.SharpRealization
public import SpatialRelaxation.EulerWeakIdentity
public import SpatialRelaxation.EulerAdmitted

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- Realize every positive perturbation in the sharp family by an admitted
solution. Every solution with the stated trace and coefficients shares
the same envelope and attains the same rate, without a uniqueness premise. -/
theorem sharp_attainment [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
 :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
    SharpBand N q d b s ρ k ∧
    ∃ (j : b.ι) (x : S → ℝ) (δ K W C D : ℝ), j ∈ s ∧ x ≠ 0 ∧
    0 < δ ∧ 0 < K ∧ 0 < W ∧ 0 < C ∧ 0 < D ∧
    ∀ a : ℝ, 0 < a → a ≤ δ →
      let u := b.seedData q j x a
      Measurable u ∧ (∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i ∧ |u z i-q i| ≤ a*K) ∧
      N.SameClass (fun i => ∫ z, u z i ∂domainMeasure U) q ∧
      Integrable (fun z => entropy q (u z)) (domainMeasure U) ∧
      (∫ z, entropy q (u z) ∂domainMeasure U) ≤ (W*a)^2 ∧ (W*a)^2 ≤ 1 ∧
      b.coordinateMap N q j (fun i =>
        ∫ z, b.e j z * ((u z i-q i)/√(q i)) ∂domainMeasure U) = a • x ∧
      (∃ f : SpatialFlow S n, f.initial = u ∧ f.Admitted U N q lo hi 1 ∧
        f.b = 0 ∧ f.A = (fun _ _ => spatialDiagonal n d) ∧
        f.HasEnvelope U q ρ k C D (W*a) ∧ AttainsRate f U q ρ k) ∧
      ∀ f : SpatialFlow S n, f.initial = u → f.Admitted U N q lo hi 1 →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      f.HasEnvelope U q ρ k C D (W*a) ∧ AttainsRate f U q ρ k := by
  classical
  let _ := domainProbability op bd conn.nonempty
  apply sharp_realization hn op bd conn lip hq hl lh hd
  intro u mu nn fin bound cls
  obtain ⟨v,g,mv,nv,mg,grad,est,weak⟩ :=
    euler_weak_identity op bd conn lip hq hl (fun i => (hd i).1) mu nn fin
  exact euler_admitted op bd hl lh (fun i => (hd i).1) (fun i => (hd i).2)
    mu nn fin bound cls mv nv mg grad est weak

end SpatialRDAttractor.Entry
