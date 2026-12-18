module

public import SpatialRelaxation.ProfileExpansion

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- Uniform spatial and entropy asymptotics with a common positive
improvement in the two exponents and the same slow initial vector. -/
theorem expansion_family [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ) (δ : ℝ),
    SharpBand N q d b s ρ k ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ B : ℝ, 0 ≤ B → ∀ η : ℝ, 0 < η →
    ∃ (M : b.ι → ℝ) (α L C D ξ T P Q : ℝ), (∀ j, 0 < M j) ∧ ρ < α ∧ 0 < ξ ∧
      0 < L ∧ 0 < T ∧ 0 < P ∧ 0 < Q ∧ 0 < C ∧ 0 < D ∧
      ∀ (f : SpatialFlow S n) (ε : ℝ), 0 < ε → ε ≤ 1 → f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ((ε = 1 ∧ f.Margin U N η) ∨
        (ε^2 ≤ δ ∧ (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ ε^2)) →
      f.HasEnvelope U q ρ k C D ε ∧ SlowExpansion U N q d b s ρ α L ξ T P Q M f ε := by
  obtain ⟨b,s,ρ,k,δ,band,dp,du,family⟩ := modal_family hn op bd conn lip hq hl lh hd
  refine ⟨b,s,ρ,k,δ,band,dp,du,?_⟩
  intro B hb η hp
  obtain ⟨M,α,γ,L,K,C,D,mp,ag,gg,lp,kp,cp,dd,work⟩ := family B hb η hp
  obtain ⟨ξ,T,P,Q,xp,tp,pp,qp,expand⟩ := profile_expansion op bd conn lip hq
    (hl.trans_le lh) hb band.2.1 ag gg cp kp lp d s M mp k lo
  refine ⟨M,α,L,C,D,ξ,T,P,Q,mp,ag,xp,lp,tp,pp,qp,cp,dd,?_⟩
  intro f ε ep eu h zero diag margin
  obtain ⟨env,modal⟩ := work f ε ep eu h zero diag margin
  exact ⟨env,expand f D ε ep eu h env modal⟩

end SpatialRDAttractor.Entry

