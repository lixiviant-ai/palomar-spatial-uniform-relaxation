module

public import SpatialRelaxation.ProfileFamily
public import SpatialRelaxation.MoserSup

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- Uniform pointwise decay for a bounded family with a common seed margin. -/
theorem family_sup [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
    SharpBand N q d b s ρ k ∧
    ∀ B : ℝ, 0 ≤ B → ∀ η : ℝ, 0 < η → ∀ R : ℝ, 0 < R →
    ∃ M : ℝ, 0 < M ∧ ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
    f.Margin U N η →
    (∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂domainMeasure U, ‖f.u t x‖ ≤ R) →
    (∀ i t, 1 ≤ t → ContinuousOn (fun x => f.u t x i) U) →
    (∀ i x, x ∈ U → ContinuousOn (fun t => f.u t x i) (Ici (1:ℝ))) →
    ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, ∀ i,
      |f.u t x i-q i| ≤ M*((1+t)^k*exp (-ρ*t)) := by
  obtain ⟨b,s,ρ,k,_,band,_,_,family⟩ := expansion_family hn op bd conn lip hq hl lh hd
  refine ⟨b,s,ρ,k,band,?_⟩
  intro B hb η hp R rp
  obtain ⟨_,_,_,C,_,_,_,_,_,_,_,_,_,_,_,_,_,dp,work⟩ := family B hb η hp
  obtain ⟨M,mp,tail⟩ := bounded_sup_decay (C := C) hn op bd conn.nonempty lip hq rp
    hl (hl.trans_le lh) (fun i => (hd i).1) dp one_pos band.2.1 k
  refine ⟨M,mp,?_⟩
  intro f h z a mar ub space time t ht x hx i
  have env := (work f 1 one_pos le_rfl h z a (.inl ⟨rfl,mar⟩)).1
  simpa only [one_mul] using tail B hb f h z a ub env space time t ht x hx i

end SpatialRDAttractor.Entry
