module

public import SpatialRelaxation.QuotientLimit

@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo : ℝ}

/-- The small-entropy infimum in epsilon form. Loss may be infinite
on the lower-bound side. The witnesses have finite loss and are positive. -/
def StaticQuotient (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ) (l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ δ : ℝ, 0 < δ ∧ ∀ u p, QuotientSlice U N q u p →
      let H := ∫ z, entropy q (u z) ∂domainMeasure U
      0 < H → H < δ →
      ENNReal.ofReal (l-ε) ≤ sliceLoss U N q d u p / ENNReal.ofReal H) ∧
    ∀ τ : ℝ, 0 < τ → ∃ u p, QuotientSlice U N q u p ∧ Measurable u ∧
      (∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i) ∧
      let H := ∫ z, entropy q (u z) ∂domainMeasure U
      0 < H ∧ H < τ ∧ sliceLoss U N q d u p / ENNReal.ofReal H ≤ ENNReal.ofReal (l+ε)

theorem static_quotient [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    ∃ (b : NeumannBasis U) (j : b.ι) (l : ℝ),
      0 < b.μ j ∧ (∀ k, k ≠ b.zero → b.μ j ≤ b.μ k) ∧ 0 < l ∧
      (∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i) ∧
      (∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*b.μ j*(∑ i, d i*x i^2)) ∧
      (∃ x, (∑ i, x i^2) = 1 ∧
        ((N.meanMode q x ∧ (∑ i, x i * N.gramOp q x i) = l) ∨
          (∑ i, x i * N.gramOp q x i) + 2*b.μ j*(∑ i, d i*x i^2) = l)) ∧
      StaticQuotient U N q d l := by
  obtain ⟨b,j,l,C,jp,first,lp,_,mean,ray,attain,lower⟩ :=
    static_entropy_lower hn op bd conn lip hq hl hd
  refine ⟨b,j,l,jp,first,lp,mean,ray,attain,?_⟩
  intro ε ep
  constructor
  · obtain ⟨δ,dp,du,small⟩ := quotient_floor n ep l C
    refine ⟨δ,dp,?_⟩
    rintro u p ⟨nn,grad,ie,cls⟩ H hp hu
    have h := lower u p nn grad ie cls (hu.le.trans du)
    have e := ENNReal.ofReal_le_ofReal (small H hp hu)
    rw [ENNReal.ofReal_div_of_pos hp] at e
    exact e.trans (ENNReal.div_le_div_right h _)
  intro τ tp
  obtain ⟨x,unit,hit⟩ := attain
  obtain ⟨i,compat,eq⟩ : ∃ i : b.ι, (b.μ i = 0 → N.meanMode q x) ∧
      (∑ k, x k*N.gramOp q x k)+2*b.μ i*(∑ k, d k*x k^2) = l := by
    rcases hit with ⟨hx,h⟩|h
    · exact ⟨b.zero,fun _ => hx,by rw [b.freq_zero,mul_zero,zero_mul,add_zero,h]⟩
    exact ⟨j,fun hz => (jp.ne' hz).elim,h⟩
  obtain ⟨K,δ,kp,dp,trial⟩ := b.quotient_ray op bd conn.nonempty lip hq
    (fun i => hl.trans_le (hd i)) i x unit compat
  obtain ⟨a,ap,ad,chosen⟩ := quotient_choose lp kp dp ep tp
  obtain ⟨u,p,sl,mu,pos,low,high,loss⟩ := trial a ap ad
  rw [eq] at loss
  obtain ⟨hp,ht,up⟩ := chosen _ low high
  refine ⟨u,p,sl,mu,pos,hp,ht,?_⟩
  have e := ENNReal.ofReal_le_ofReal up
  rw [ENNReal.ofReal_div_of_pos hp] at e
  exact (ENNReal.div_le_div_right loss _).trans e

end SpatialRDAttractor.Entry

