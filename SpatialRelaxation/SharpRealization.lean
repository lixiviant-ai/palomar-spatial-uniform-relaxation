module

public import SpatialRelaxation.SharpData

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- Realize every positive perturbation in the sharp family by an admitted
solution. Every solution with the stated trace and coefficients shares
the same envelope and attains the same rate, without a uniqueness premise. -/
theorem sharp_realization [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (realize : ∀ u : (Fin n → ℝ) → S → ℝ, Measurable u →
      (∀ᵐ z ∂domainMeasure U, ∀ i, 0 ≤ u z i) →
      Integrable (fun z => entropy q (u z)) (domainMeasure U) →
      (∫ z, entropy q (u z) ∂domainMeasure U) ≤ 1 →
      N.SameClass (fun i => ∫ z, u z i ∂domainMeasure U) q →
      ∃ f : SpatialFlow S n, f.initial = u ∧ f.Admitted U N q lo hi 1 ∧ f.b = 0 ∧
        f.A = (fun _ _ => spatialDiagonal n d)) :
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
  obtain ⟨b,s,ρ,k,band,j,x,δ,K,W,C,D,hj,xn,dp,kp,wp,cp,dd,data⟩ :=
    sharp_data hn op bd conn lip hq hl lh hd
  refine ⟨b,s,ρ,k,band,j,x,δ,K,W,C,D,hj,xn,dp,kp,wp,cp,dd,?_⟩
  intro a ap ha u
  obtain ⟨meas,pos,compat,fin,en,sq,proj,all⟩ := data a ap ha
  have nn : ∀ᵐ z ∂domainMeasure U, ∀ i, 0 ≤ u z i :=
    pos.mono fun _ hz i => (hz i).1.le
  obtain ⟨f,init,adm,zero,diag⟩ := realize u meas nn fin (en.trans sq) compat
  exact ⟨meas,pos,compat,fin,en,sq,proj,
    ⟨f,init,adm,zero,diag,all f init adm zero diag⟩,all⟩

end SpatialRDAttractor.Entry
