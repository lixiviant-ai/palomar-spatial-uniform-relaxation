module

public import SpatialRelaxation.ProfileFamily
public import SpatialRelaxation.SharpTrace

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- The amplitude restriction is independent of the solution. Only
the initial energy and a single projected coefficient enter. -/
theorem sharp_family [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
    SharpBand N q d b s ρ k ∧
    ∃ (j : b.ι) (x : S → ℝ), j ∈ s ∧ x ≠ 0 ∧ (b.μ j = 0 → N.meanMode q x) ∧
    ∀ W : ℝ, 0 < W → ∃ δ C D : ℝ, 0 < δ ∧ 0 < C ∧ 0 < D ∧ ∀ a : ℝ,
      0 < a → a ≤ δ → (W*a)^2 ≤ 1 ∧ ∀ f : SpatialFlow S n,
      f.Admitted U N q lo hi 1 → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      (∫ z, entropy q (f.initial z) ∂domainMeasure U) ≤ (W*a)^2 →
      b.coordinateMap N q j (fun i =>
        ∫ z, b.e j z * ((f.initial z i-q i)/√(q i)) ∂domainMeasure U) = a • x →
      f.HasEnvelope U q ρ k C D (W*a) ∧ AttainsRate f U q ρ k := by
  obtain ⟨b,s,ρ,k,r,band,rp,ru,work⟩ := expansion_family hn op bd conn lip hq hl lh hd
  obtain ⟨M,α,L,C,D,ξ,T,P,Q,mp,_,xp,lp,_,pp,qp,cp,dp,all⟩ :=
    work 1 zero_le_one 1 one_pos
  obtain ⟨j,x,hj,xn,compat,trace⟩ :=
    sharp_trace op bd conn.nonempty lip hq.1 band M mp lp xp pp qp α T
  refine ⟨b,s,ρ,k,band,j,x,hj,xn,compat,?_⟩
  intro W wp
  obtain ⟨δ,pos,hit⟩ := trace W wp
  refine ⟨min δ (r/W),C,D,by positivity,cp,dp,?_⟩
  intro a ap small
  have ep := mul_pos wp ap
  have er : W*a ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ wp).mp (le_min_iff.mp small).2
  have sq : (W*a)^2 ≤ r := by
    rw [sq]
    exact (mul_le_of_le_one_right ep.le (er.trans ru)).trans er
  refine ⟨sq.trans ru,?_⟩
  intro f h zero diag en proj
  obtain ⟨env,expansion⟩ := all f (W*a) ep (er.trans ru) h zero diag (Or.inr ⟨sq,en⟩)
  exact ⟨env,hit a f ap (le_min_iff.mp small).1 en proj expansion⟩

end SpatialRDAttractor.Entry

