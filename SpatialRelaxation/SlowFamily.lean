module

public import SpatialRelaxation.SlowUpper
public import SpatialRelaxation.JordanEnvelope

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ C lo hi B : ℝ} {k : ℕ}
    {b : NeumannBasis U} {s : Finset b.ι}

/-- The same paths give the leading coefficients and the upper bound
for the signed difference between entropy and retained energy. -/
def ModalEstimate (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ)
    (b : NeumannBasis U) (s : Finset b.ι) (ρ α γ L K : ℝ) (M : b.ι → ℝ)
    (f : SpatialFlow S n) (ε : ℝ) : Prop :=
  ∃ (y : b.ι → ModePath S) (w : ∀ j : s, N.modeSpace q (b.μ j)),
    (∀ j, CoefficientControl N b j q (M j) f.initial (y j).start) ∧
    (∀ j, ∀ t, 0 ≤ t → j = b.zero → N.meanMode q ((y j).value t)) ∧
    LeadingModes N q d b s ρ α L ε y w ∧
    ∀ᵐ t : ℝ, 0 < t →
      (∀ j ∈ s, CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) ∧
      f.energy U q t - bandSq s y t/2 ≤ K*exp (-γ*t)

theorem modal_estimate (band : SharpBand N q d b s ρ k)
    (high : ∀ j ∉ s, ∀ i, ρ+1 ≤ b.μ j*d i)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) (cp : 0 < C) (hb : 0 ≤ B) :
    ∃ (M : b.ι → ℝ) (α γ L K : ℝ), (∀ j, 0 < M j) ∧ ρ < α ∧ 2*ρ < γ ∧ 0 < L ∧ 0 < K ∧
      ∀ (f : SpatialFlow S n) (D ε : ℝ), 0 < ε → ε ≤ 1 → f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) → f.HasEnvelope U q ρ k C D ε →
      ModalEstimate U N q d b s ρ α γ L K M f ε := by
  obtain ⟨M,F,α,L,mp,fp,ag,_,lp,lead⟩ := leading_system band op bd conn lip hq hl lh hd cp
  obtain ⟨γ,K,gg,kp,rem⟩ := band_remainder band high op bd conn lip hq hl (hl.trans_le lh)
    (fun i => (hd i).1) hb cp M F mp fp
  refine ⟨M,α,γ,L,K,mp,ag,gg,lp,kp,?_⟩
  intro f D ε ep eu h zero diag env
  obtain ⟨y,w,init,ctl,slow⟩ := lead B hb f D ε h zero diag env
  refine ⟨y,w,init,fun j => (ctl j).1,slow,?_⟩
  filter_upwards [rem f y D ε ep eu h diag env ctl,
    ae_all_iff.mpr (fun j : s => (ctl j).2)] with t ht regular tp
  exact ⟨fun j hj => (regular ⟨j,hj⟩ tp).1,ht tp⟩

/-- Uniform leading coefficients and signed residual for all families
with a positive seed margin, and at arbitrarily small amplitude. -/
theorem modal_family [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ) (δ : ℝ),
    SharpBand N q d b s ρ k ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ B : ℝ, 0 ≤ B → ∀ η : ℝ, 0 < η →
    ∃ (M : b.ι → ℝ) (α γ L K C D : ℝ), (∀ j, 0 < M j) ∧ ρ < α ∧ 2*ρ < γ ∧
      0 < L ∧ 0 < K ∧ 0 < C ∧ 0 < D ∧
      ∀ (f : SpatialFlow S n) (ε : ℝ), 0 < ε → ε ≤ 1 → f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ((ε = 1 ∧ f.Margin U N η) ∨
        (ε^2 ≤ δ ∧ (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ ε^2)) →
      f.HasEnvelope U q ρ k C D ε ∧ ModalEstimate U N q d b s ρ α γ L K M f ε := by
  obtain ⟨b,r,ρ,k,δ,band,dp,du,env⟩ := sharp_envelope hn op bd conn lip hq hl lh hd
  obtain ⟨s,_,sharp,high⟩ := band.enlarge hl (fun i => (hd i).1)
  refine ⟨b,s,ρ,k,δ,sharp,dp,du,?_⟩
  intro B hb η hp
  obtain ⟨family,_,P,Q,pp,qp,small⟩ := env B hb
  obtain ⟨C,D,cp,dd,all⟩ := family η hp
  have cp' := add_pos cp pp
  obtain ⟨M,α,γ,L,K,mp,ag,gg,lp,kp,est⟩ :=
    modal_estimate sharp high op bd conn lip hq hl lh hd cp' hb
  refine ⟨M,α,γ,L,K,C+P,D+Q,mp,ag,gg,lp,kp,cp',add_pos dd qp,?_⟩
  intro f ε ep eu h zero diag case'
  have both : f.HasEnvelope U q ρ k (C+P) (D+Q) ε := by
    have inc {c d : ℝ} (hc : c ≤ C+P) (hd' : d ≤ D+Q)
        (e : f.HasEnvelope U q ρ k c d ε) : f.HasEnvelope U q ρ k (C+P) (D+Q) ε := by
      refine ⟨e.1,?_⟩
      intro v hv t ht
      obtain ⟨sl,fin,a,b'⟩ := e.2 v hv t ht
      exact ⟨sl,fin,a.trans (by gcongr),b'.trans (by gcongr)⟩
    rcases case' with ⟨one,mar⟩|⟨es,ie⟩
    · apply inc (le_add_of_nonneg_right pp.le) (le_add_of_nonneg_right qp.le)
      rw [one]
      exact all f h zero diag mar
    exact inc (le_add_of_nonneg_left cp.le) (le_add_of_nonneg_left dd.le)
      (small f h zero diag ε ep eu es ie)
  exact ⟨both,est f _ _ ep eu h zero diag both⟩

end SpatialRDAttractor.Entry

