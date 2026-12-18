module

public import SpatialRelaxation.JordanSystem
public import SpatialRelaxation.NeumannBand

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- The degree is one less than the maximal Jordan size among the slow blocks.
The band contains every mode on the spectral boundary. -/
def SharpBand (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (ρ : ℝ) (k : ℕ) : Prop :=
  b.zero ∈ s ∧ 0 < ρ ∧
  (∀ i, ∀ z ∈ N.modeSpectrum q d (b.μ i), ρ ≤ -z.re) ∧
  (∀ i, ∀ z ∈ N.modeSpectrum q d (b.μ i), z.re = -ρ →
    i ∈ s ∧ jordanSize (N.modeEnd q d (b.μ i)) z ≤ k+1) ∧
  ∃ i ∈ s, ∃ z ∈ N.modeSpectrum q d (b.μ i), z.re = -ρ ∧
    jordanSize (N.modeEnd q d (b.μ i)) z = k+1

theorem bootstrap_grid [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ) (δ L : ℝ),
      SharpBand N q d b s ρ k ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < L ∧
      ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
      f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ∀ᵐ a : ℝ, 0 < a → f.energy U q a ≤ δ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → f.energy U q a ≤ ε^2 →
      ∀ m : ℕ, f.energy U q (a+m) ≤ ε^2*(L*(1+m:ℝ)^(2*k)*exp (-(2*ρ)*m)) := by
  have low (i) := (hd i).1
  obtain ⟨b,s,j,c,_,hz,hj,hc,rp,minimal,cut,_,_,_⟩ :=
    N.neumann_band hq hl low hn op bd conn lip
  let ρ := -c.re
  obtain ⟨k,C,cp,upper,attain,flow⟩ := jordan_modes b s N q d ρ
    ⟨j,hj,c,hc,by unfold ρ; ring⟩ (fun i _ => minimal i)
  have high (i) (h : i ∉ s) (u) : ρ+1 ≤ b.μ i*d u :=
    (not_le.mp (mt (cut i).mpr h)).le.trans (mul_le_mul_of_nonneg_left (low u) (b.nonneg i))
  have band : SharpBand N q d b s ρ k := by
    refine ⟨hz,rp,minimal,?_,?_⟩
    · intro i z he eq
      have h : i ∈ s := by
        apply (cut i).mpr
        have bdry := N.modeSpectrum_decay hq (b.nonneg i) low he
        unfold ρ at eq
        linarith
      exact ⟨h,upper i h z ((jordan_mem _).mpr ((N.modeEnd_hasEigenvalue _ _ _ _).mpr he)) eq⟩
    obtain ⟨i,hi,z,he,eq,sz⟩ := attain
    exact ⟨i,hi,z,(N.modeEnd_hasEigenvalue _ _ _ _).mp ((jordan_mem _).mp he),eq,sz⟩
  obtain ⟨χ,_,_,_,_,law⟩ := modal_dynamics op bd conn.nonempty lip hq hl lh b
  choose M F mp fp modes using law
  let G := fun j i => F j i*(1+1/(4*lo))
  have gp (j i) : 0 < G j i := mul_pos (fp j i) (by positivity)
  obtain ⟨δ,L,dp,lp,grid⟩ := system_grid hn op bd conn lip hq hl (hl.trans_le lh) low
    rp (show ρ < ρ+1/2 by linarith) (by linarith : ρ+1/2 < ρ+1) b s hz high cp flow M G mp gp
  refine ⟨b,s,ρ,k,min δ 1,L,band,lt_min dp one_pos,min_le_right _ _,lp,?_⟩
  intro B hb f h zero diag
  choose y prop using fun i => modes i d hd B hb f h zero diag
  have ctl (i) : PathControl N q d b i (M i) (G i) f (y i) := by
    refine ⟨(prop i).2.2.1,?_⟩
    filter_upwards [(prop i).2.2.2] with t ht tp
    exact ⟨(ht tp).2.1,fun u => ((ht tp).2.2 u).2.2⟩
  filter_upwards [grid B hb f h diag y ctl] with a g ap sm ε ep eu es m
  exact (g ap (le_min_iff.mp sm).1 ε ep eu es m).1

end SpatialRDAttractor.Entry

