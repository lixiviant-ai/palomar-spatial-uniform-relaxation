module

public import SpatialRelaxation.SlowBand

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ α C lo hi : ℝ} {k : ℕ}
    {b : NeumannBasis U} {s : Finset b.ι}

theorem leading_system (band : SharpBand N q d b s ρ k)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) (cp : 0 < C) :
    ∃ (M : b.ι → ℝ) (F : b.ι → S → ℝ) (α L : ℝ),
      (∀ j, 0 < M j) ∧ (∀ j i, 0 < F j i) ∧ ρ < α ∧ α < 2*ρ ∧ 0 < L ∧
      ∀ B : ℝ, 0 ≤ B → ∀ (f : SpatialFlow S n) (D ε : ℝ), f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) → f.HasEnvelope U q ρ k C D ε →
      ∃ (y : b.ι → ModePath S) (w : ∀ j : s, N.modeSpace q (b.μ j)),
        (∀ j, CoefficientControl N b j q (M j) f.initial (y j).start) ∧
        (∀ j, PathControl N q d b j (M j) (F j) f (y j)) ∧
        LeadingModes N q d b s ρ α L ε y w := by
  obtain ⟨χ,_,_,_,_,law⟩ := modal_dynamics op bd conn.nonempty lip hq hl lh b
  choose M F mp fp modes using law
  let G := fun j i => F j i*(1+1/(4*lo))
  have gp (j i) : 0 < G j i := mul_pos (fp j i) (by positivity)
  obtain ⟨a,L,gap,ag,lp,est⟩ := band_expansion band G gp cp
  refine ⟨M,G,a,L,mp,gp,gap,ag,lp,?_⟩
  intro B hb f D ε h zero diag env
  choose y prop using fun i => modes i d hd B hb f h zero diag
  have ctl (i) : PathControl N q d b i (M i) (G i) f (y i) := by
    refine ⟨(prop i).2.2.1,?_⟩
    filter_upwards [(prop i).2.2.2] with t ht tp
    exact ⟨(ht tp).2.1,fun u => ((ht tp).2.2 u).2.2⟩
  obtain ⟨w,hw⟩ := est f y D ε M env ctl
  exact ⟨y,w,fun j => (prop j).2.1,ctl,hw⟩

end SpatialRDAttractor.Entry

