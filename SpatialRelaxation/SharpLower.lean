module

public import SpatialRelaxation.SharpLoss
public import SpatialRelaxation.SharpChain

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} {b : NeumannBasis U} {s : Finset b.ι}
    {ρ ξ T P Q : ℝ} {k : ℕ} {f : SpatialFlow S n}

def AttainsRate (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (ρ : ℝ) (k : ℕ) : Prop :=
  ∃ R C D : ℝ, 0 < R ∧ 0 < C ∧ 0 < D ∧
    ∀ v, f.Represents U v → ∀ t ≥ R,
      C*((1+t)^k*exp (-ρ*t)) ≤ (∑ i, ∫ x, |v i t x-q i| ∂domainMeasure U) ∧
      D*((1+t)^(2*k)*exp (-(2*ρ)*t)) ≤
        ∫ x, entropy q (fun i => v i t x) ∂domainMeasure U

theorem sharp_lower (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i) (xp : 0 < ξ) (pp : 0 < P) (qp : 0 < Q)
    (Z : ℝ → b.ι → S → ℝ) (j : s)
    (chain : ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧ ∀ t ≥ R,
      C*((1+t)^k*exp (-ρ*t)) ≤ ‖Z t j‖)
    (est : ∀ v, f.Represents U v → ∀ t : ℝ, T ≤ t →
      let u := fun x i => v i t x
      profileError U q u (b.synthesis s (Z t)) ≤ P*exp (-(ρ+ξ)*t) ∧
      |(∫ x, entropy q (u x) ∂domainMeasure U) - (∑ l ∈ s, ∑ i, Z t l i^2)/2| ≤
        Q*exp (-(2*ρ+ξ)*t)) : AttainsRate f U q ρ k := by
  let _ := domainProbability op bd ne
  obtain ⟨R,C,one,cp,low⟩ := chain
  obtain ⟨K,kp,obs⟩ := sharp_observe op bd ne lip hq s j j.property
  obtain ⟨A,ap,first⟩ := sharp_small xp pp (show 0 < C/K/2 by positivity) ρ k
  obtain ⟨B,_,second⟩ := sharp_small xp qp (show 0 < C^2/4 by positivity) (2*ρ) (2*k)
  refine ⟨max (max A B) (max T R),C/K/2,C^2/4,by positivity,by positivity,by positivity,?_⟩
  intro v hv t late
  obtain ⟨⟨ta,tb⟩,tt,tr⟩ := (show (A ≤ t ∧ B ≤ t) ∧ T ≤ t ∧ R ≤ t by
    simpa only [max_le_iff] using late)
  have pt := ap.trans_le ta
  obtain ⟨l,e⟩ := est v hv t tt
  constructor
  · let u := fun x i => v i t x
    have iu (i) : Integrable (fun x => u x i) (domainMeasure U) := L1.integrable_coeFn _
    have a := (low t tr).trans ((obs (Z t)).trans
      (mul_le_mul_of_nonneg_left (sharp_triangle u iu q s (Z t)) kp.le))
    rw [mul_comm K,← div_le_iff₀ kp] at a
    rw [← div_mul_eq_mul_div] at a
    unfold u at a
    linarith only [a,l.trans (first t ta)]
  have a := (pow_le_pow_left₀ (by positivity) (low t tr) 2).trans
    (sharp_square s j j.property (Z t))
  have eq : (C*((1+t)^k*exp (-ρ*t)))^2 =
      C^2*((1+t)^(2*k)*exp (-(2*ρ)*t)) := by
    rw [mul_pow,mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm k 2]
    congr 3
    push_cast
    ring
  rw [eq] at a
  linarith only [a,(abs_le.mp (e.trans (second t tb))).1]

end SpatialRDAttractor.Entry

