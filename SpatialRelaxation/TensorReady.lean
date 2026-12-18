module

public import SpatialRelaxation.SelectorGuard
public import SpatialRelaxation.CornerRadius

/- Adapted from Spatial.Part12 (Apache-2.0). A common displacement
radius is chosen across the finitely many scalar diffusivity corners. -/
@[expose] public section

/-! ### ChartBridgeBound -/

section

open Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem endpointBound (g : ValidPrice G L D H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ∀ (P : Profile n ι) (δ C : ℝ), 0 < δ → δ ≤ 1 → |P.χ| ≤ C →
      (P.χ ≠ 0 → ClosedInputs S P ∧ P.total < ε) →
      |P.kernel S G I δ| ≤ C*(14+|log δ|) := by
  obtain ⟨ε,ep,eu,r⟩ := meanClosedRange S g gz I k hp kp
  refine ⟨ε,ep,?_⟩
  intro P δ C hd du b h
  have cp := (abs_nonneg _).trans b
  unfold kernel
  by_cases v : P.χ = 0
  · rw [v,zero_mul,abs_zero]
    positivity
  obtain ⟨d,s⟩ := h v
  have p : 0 ≤ P.total := Finset.sum_nonneg fun i _ => d.xp i
  have a : 0 ≤ P.total * (-log P.total) := by
    simpa only [negMulLog_eq_neg,mul_neg] using! negMulLog_nonneg p (s.le.trans eu)
  have m : P.total * (-log P.total) ≤ 1 := by
    simpa only [negMulLog_eq_neg,mul_neg] using!
      (negMulLog_le_one_sub_self p).trans (sub_le_self 1 p)
  have l := (div_nonneg a (by norm_num : (0:ℝ) ≤ 2)).trans (r P d s).1
  have u : P.mean S G I ≤ 11 := by
    apply (r P d s).2.trans
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) m
  rw [abs_mul]
  exact mul_le_mul b (outerSize hd du l u) (abs_nonneg _) cp

end SpatialBarrier.Frame.Profile

end

open MeasureTheory Set Real Filter Topology
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile

namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S]
    {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (D : ∀ i, ScaleData n (ι i))
    {Y : Type*} [Fintype Y] [DecidableEq Y]

def ChartReady (d : S → ℝ) (k : Y → Fin n) (V T : ℝ) (e : Y → ℝ) (η : ℝ)
    (R : (Y → S → ℝ) → Profile n ι) :=
  ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ r ≤ t/8 ∧
    HasCompactSupport (fun x => (R x).χ) ∧
    (∀ x ∈ tsupport (fun y => (R y).χ), strip t x → SmoothFields R x ∧ (R x).Positive ∧
      (∀ i j, (R x).w i j ≤ (D i).w j) ∧ (∀ i, 0 ≤ (R x).p i) ∧
      (∑ i, (R x).p i) = 1 ∧ (R x).total < η) ∧
    (∀ x : Y → S → ℝ, (∀ i j, 0 < x i j) → |(R x).χ| ≤ 1) ∧
    ∀ x : Y → S → ℝ, (∀ i j, 0 < x i j) → ∀ i, ∀ v : S → ℝ, (∀ j, |v j| ≤ √(x i j)) →
      ∃ ρ > (0:ℝ), ∀ y : Y → S → ℝ, ‖y‖ ≤ r →
        Chart D (k i) V T (e i) ρ (fun h l => R (Function.update x i
          (x i+h • v+l • (fun j => d j*v j))-y))

omit [∀ i, DecidableEq (ι i)] in
theorem corner_charts (lo hi : ℝ) (k : Y → Fin n) (V T : ℝ) (e : Y → ℝ) (η : ℝ)
    (R : (Y → S → ℝ) → Profile n ι)
    (ready : ∀ d : S → ℝ, (∀ i, d i = lo ∨ d i = hi) → ChartReady D d k V T e η R) :
    ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ r ≤ t/8 ∧
      HasCompactSupport (fun x => (R x).χ) ∧
      (∀ x ∈ tsupport (fun y => (R y).χ), strip t x → SmoothFields R x ∧ (R x).Positive ∧
        (∀ i j, (R x).w i j ≤ (D i).w j) ∧ (∀ i, 0 ≤ (R x).p i) ∧
        (∑ i, (R x).p i) = 1 ∧ (R x).total < η) ∧
      (∀ x : Y → S → ℝ, (∀ i j, 0 < x i j) → |(R x).χ| ≤ 1) ∧
      ∀ x : Y → S → ℝ, (∀ i j, 0 < x i j) → ∀ i,
        ∀ d : S → ℝ, (∀ j, d j = lo ∨ d j = hi) →
        ∀ v : S → ℝ, (∀ j, |v j| ≤ √(x i j)) →
        ∃ ρ > (0:ℝ), ∀ y : Y → S → ℝ, ‖y‖ ≤ r →
          Chart D (k i) V T (e i) ρ (fun h l => R (Function.update x i
            (x i+h • v+l • (fun j => d j*v j))-y)) := by
  let P (d : S → ℝ) (r : ℝ) := ∀ x : Y → S → ℝ, (∀ i j, 0 < x i j) → ∀ i,
    ∀ v : S → ℝ, (∀ j, |v j| ≤ √(x i j)) →
    ∃ ρ > (0:ℝ), ∀ y : Y → S → ℝ, ‖y‖ ≤ r →
      Chart D (k i) V T (e i) ρ (fun h l => R (Function.update x i
        (x i+h • v+l • (fun j => d j*v j))-y))
  have pos (d : S → ℝ) (hd : ∀ i, d i = lo ∨ d i = hi) : ∃ r > (0:ℝ), P d r := by
    obtain ⟨r,_,rp,_,_,_,_,_,ch⟩ := ready d hd
    exact ⟨r,rp,ch⟩
  have down (d r s) (_ : 0 < s) (le : s ≤ r) (ok : P d r) : P d s := by
    intro x xp i v hv
    obtain ⟨ρ,pp,c⟩ := ok x xp i v hv
    exact ⟨ρ,pp,fun y hy => c y (hy.trans le)⟩
  obtain ⟨r,rp,ok⟩ := SpatialRDAttractor.Entry.corner_radius lo hi P pos down
  obtain ⟨r₀,t,h₀,tp,rt,compact,fields,bound,_⟩ :=
    ready (fun _ => lo) (fun _ => Or.inl rfl)
  exact ⟨min r r₀,t,lt_min rp h₀,tp,(min_le_right _ _).trans rt,compact,fields,bound,
    fun x xp i d hd => down d r _ (lt_min rp h₀) (min_le_left _ _) (ok d hd) x xp i⟩

end SpatialBarrier.Entry


