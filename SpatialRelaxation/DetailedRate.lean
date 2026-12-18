module

public import SpatialRelaxation.DetailedFlux
public import SpatialRelaxation.DetailedMinimum
public import SpatialRelaxation.DetailedJordan
public import SpatialRelaxation.DetailedVector
public import SpatialRelaxation.ProfileFamily

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi ρ : ℝ}
    {b : NeumannBasis U} {s : Finset b.ι} {k : ℕ}

/-- Under detailed balance the static quotient is twice the sharp
spectral exponent. No generalized eigenvector contributes a time power. -/
theorem SharpBand.detailed [Nonempty S] (band : SharpBand N q d b s ρ k)
    (hn : 0 < n) (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Detailed q)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    k = 0 ∧ StaticQuotient U N q d (2*ρ) ∧
      ∀ l, 0 < l → StaticQuotient U N q d l → l = 2*ρ := by
  obtain ⟨l,lp,quo,low,bound,j,x,hx,unit,eq⟩ :=
    band.static_minimum hn op bd conn lip hq.balanced hl hd
  have ev := detailed_vector hq.balanced hq.symmetric (bound j) x hx unit eq
  have upper := band.2.2.1 j _ ev
  rw [Complex.ofReal_re] at upper
  have same : l = 2*ρ := by linarith
  rw [same] at quo lp
  obtain ⟨i,_,c,hc,_,sz⟩ := band.2.2.2.2
  rw [detailed_jordan hq.symmetric hc] at sz
  exact ⟨by omega,quo,fun _ p h => le_antisymm (h.le quo lp) (quo.le h p)⟩

/-- Pure exponential rates for the uniform family and the small-data
family, with the same spectral exponent as the leading profile. -/
theorem detailed_family [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Detailed q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ δ : ℝ),
    SharpBand N q d b s ρ 0 ∧ StaticQuotient U N q d (2*ρ) ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ B : ℝ, 0 ≤ B → ∀ η : ℝ, 0 < η →
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (f : SpatialFlow S n) (ε : ℝ), 0 < ε → ε ≤ 1 → f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ((ε = 1 ∧ f.Margin U N η) ∨
        (ε^2 ≤ δ ∧ (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ ε^2)) →
      (∃ v, f.Represents U v) ∧ ∀ v, f.Represents U v → ∀ t : ℝ, 0 ≤ t →
        (∫ x, entropy q (fun i => v i t x) ∂domainMeasure U) ≤ ε^2*C*Real.exp (-(2*ρ)*t) ∧
        (∑ i, ∫ x, |v i t x-q i| ∂domainMeasure U) ≤ D*(ε*Real.exp (-ρ*t)) := by
  obtain ⟨b,s,ρ,k,δ,band,dp,du,all⟩ := expansion_family hn op bd conn lip hq.balanced hl lh hd
  obtain ⟨zero,quo,_⟩ := band.detailed hn op bd conn lip hq hl (fun i => (hd i).1)
  subst k
  refine ⟨b,s,ρ,δ,band,quo,dp,du,?_⟩
  intro B hb η hp
  obtain ⟨_,_,_,C,D,_,_,_,_,_,_,_,_,_,_,_,cp,dd,work⟩ := all B hb η hp
  refine ⟨C,D,cp,dd,?_⟩
  intro f ε ep eu h drift diag data
  have env := (work f ε ep eu h drift diag data).1
  refine ⟨env.1,?_⟩
  intro v hv t ht
  simpa only [mul_zero,pow_zero,mul_one,one_mul] using (env.2 v hv t ht).2.2

end SpatialRDAttractor.Entry

