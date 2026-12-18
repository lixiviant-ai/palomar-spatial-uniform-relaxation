module

public import SpatialRelaxation.JordanRate

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- The sharp upper envelope. The Neumann basis, spectral decay exponent
and polynomial degree are independent of the entropy budget, seed margin
and trajectory. The last bound is uniform at small amplitude. -/
theorem sharp_envelope [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ) (δ : ℝ),
    SharpBand N q d b s ρ k ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ B : ℝ, 0 ≤ B →
    (∀ γ : ℝ, 0 < γ → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n,
      f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      f.Margin U N γ → f.HasEnvelope U q ρ k C D 1) ∧
    (∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U) →
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ f.HasEnvelope U q ρ k C D 1) ∧
    (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε^2 ≤ δ →
      (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ ε^2 →
      f.HasEnvelope U q ρ k C D ε) := by
  obtain ⟨b,s,ρ,k,δ,L,band,dp,du,lp,g⟩ := bootstrap_grid hn op bd conn lip hq hl lh hd
  have grid : SharpGrid U N q d lo hi ρ k δ L := g
  have rp := band.2.1
  have hh := hl.trans_le lh
  refine ⟨b,s,ρ,k,δ,band,dp,du,?_⟩
  intro B hb
  have family (γ : ℝ) (gp : 0 < γ) :=
    grid.uniform op bd conn lip hq hl hh rp dp du lp hb gp
  refine ⟨family,?_,grid.small op bd conn hq hh rp lp hb⟩
  intro f h zero diag seed
  obtain ⟨γ,gp,mar⟩ := SpatialFlow.seeded_margin (f := f) (U := U) seed
  obtain ⟨C,D,cp,dd,all⟩ := family γ gp
  exact ⟨C,D,cp,dd,all f h zero diag mar⟩

end SpatialRDAttractor.Entry

