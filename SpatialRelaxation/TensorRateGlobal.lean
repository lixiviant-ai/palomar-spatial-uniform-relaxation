module

public import SpatialRelaxation.TensorRateTransfer
public import SpatialRelaxation.StaticTailRate

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- The static quotient supplies the entropy exponent, with half that
exponent for the L¹ norm. Taking every dᵢ equal to the ellipticity floor
allows the full tensor and transport family. The same conclusion uses the
actual diffusivities when the diffusion tensor is constant and diagonal. -/
theorem tensor_exponential [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i) :
    ∃ l : ℝ, 0 < l ∧ StaticQuotient U N q d l ∧
    ∀ B : ℝ, 0 ≤ B → ∀ γ : ℝ, 0 < γ →
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n,
      f.Admitted U N q lo hi B → f.Margin U N γ → f.DriftBound U →
      (f.A = (fun _ _ => spatialDiagonal n d) ∨ d = (fun _ => lo)) →
      f.HasEnvelope U q (l/2) 0 C D 1 := by
  obtain ⟨_,_,l,_,_,lp,_,_,_,sq⟩ := static_quotient hn op bd conn lip hq hl hd
  obtain ⟨δ,M,dp,mp,tail⟩ := static_tail_rate hn op bd conn lip hq hl hh hd lp sq
  refine ⟨l,lp,sq,?_⟩
  intro B hb γ hg
  obtain ⟨C,D,cp,dd,all⟩ := tensor_rate_transfer op bd conn lip hq hl hh hb hg lp dp mp
  exact ⟨C,D,cp,dd,fun f h hm dr ha => all f h hm dr (tail B hb f h ha)⟩

end SpatialRDAttractor.Entry
