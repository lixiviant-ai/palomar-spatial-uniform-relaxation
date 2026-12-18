module

public import SpatialRelaxation.DetailedBound

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo l ρ : ℝ}
    {b : NeumannBasis U} {s : Finset b.ι} {k : ℕ}

theorem StaticQuotient.le {r : ℝ} (h : StaticQuotient U N q d l)
    (g : StaticQuotient U N q d r) (rp : 0 < r) : l ≤ r := by
  by_contra! lt
  let ε := (l-r)/3
  have ep : 0 < ε := by unfold ε; linarith
  obtain ⟨δ,dp,lower⟩ := (h ε ep).1
  obtain ⟨u,p,sl,_,_,hp,hu,up⟩ := (g ε ep).2 δ dp
  have a := (lower u p sl hp hu).trans up
  have e := (ENNReal.ofReal_le_ofReal_iff (add_pos rp ep).le).mp a
  unfold ε at e
  linarith

/-- Transport the static minimum to the basis used by any sharp band.
The comparison with twice the spectral rate holds for directed systems. -/
theorem SharpBand.static_minimum [Nonempty S] (band : SharpBand N q d b s ρ k)
    (hn : 0 < n) (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    ∃ l : ℝ, 0 < l ∧ StaticQuotient U N q d l ∧ l ≤ 2*ρ ∧
      (∀ j : b.ι, ∀ y, (b.μ j = 0 → N.meanMode q y) →
        l*(∑ i, y i^2) ≤ (∑ i, y i*N.gramOp q y i)+2*b.μ j*(∑ i, d i*y i^2)) ∧
      ∃ (j : b.ι) (x : S → ℝ), (b.μ j = 0 → N.meanMode q x) ∧
        (∑ i, x i^2) = 1 ∧ (∑ i, x i*N.gramOp q x i)+2*b.μ j*(∑ i, d i*x i^2) = l := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨b',j',l,jp',first',lp,mean,ray,hit,quo⟩ := static_quotient hn op bd conn lip hq hl hd
  obtain ⟨j,jp,first⟩ := b.first_positive hn op bd conn.nonempty
  have same := first_frequency_eq jp' first' jp first
  rw [same] at ray hit
  have bound := rayleigh_block (fun i => hl.trans_le (hd i)) first mean ray
  obtain ⟨i,_,c,hc,hr,_⟩ := band.2.2.2.2
  have low := rayleigh_spectrum hq (bound i) hc
  rw [hr,neg_neg] at low
  refine ⟨l,lp,quo,low,bound,?_⟩
  obtain ⟨x,unit,hx⟩ := hit
  rcases hx with ⟨mem,e⟩|e
  · exact ⟨b.zero,x,fun _ => mem,unit,by rw [b.freq_zero,mul_zero,zero_mul,add_zero,e]⟩
  exact ⟨j,x,fun h => (jp.ne' h).elim,unit,e⟩

end SpatialRDAttractor.Entry

