module

public import SpatialRelaxation.JordanBootstrap
public import SpatialRelaxation.JordanTime
public import SpatialRelaxation.StrongAttraction

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

def SharpGrid (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ)
    (lo hi ρ : ℝ) (k : ℕ) (δ L : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
    ∀ᵐ a : ℝ, 0 < a → f.energy U q a ≤ δ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → f.energy U q a ≤ ε^2 →
    ∀ m : ℕ, f.energy U q (a+m) ≤ ε^2*(L*(1+m:ℝ)^(2*k)*exp (-(2*ρ)*m))

theorem extend_decay {T B L r : ℝ} {k : ℕ} {H : ℝ → ℝ}
    (bp : 0 ≤ B) (lp : 0 ≤ L) (rp : 0 ≤ r)
    (base : ∀ᵐ t : ℝ, 0 < t → H t ≤ B)
    (tail : ∀ᵐ t : ℝ, T ≤ t → H t ≤ L*(1+t)^k*exp (-r*t)) :
    ∀ᵐ t : ℝ, 0 < t → H t ≤ (B*exp (r*T)+L)*(1+t)^k*exp (-r*t) := by
  filter_upwards [base,tail] with t ht hs pos
  by_cases h : T ≤ t
  · exact (hs h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
      (exp_pos _).le)
  have e : 1 ≤ exp (r*T)*exp (-r*t) := by
    rw [← exp_add]
    apply one_le_exp_iff.mpr
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) rp]
  have p : 1 ≤ (1+t)^k := one_le_pow₀ (le_add_of_nonneg_right pos.le)
  calc
    H t ≤ B := ht pos
    _ ≤ B*(exp (r*T)*exp (-r*t)) := le_mul_of_one_le_right bp e
    _ = B*exp (r*T)*1*exp (-r*t) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right lp

theorem SharpGrid.tail {ρ δ L B T ε : ℝ} {k : ℕ} {f : SpatialFlow S n}
    (g : SharpGrid U N q d lo hi ρ k δ L)
    (rp : 0 < ρ) (lp : 0 < L) (hb : 0 ≤ B)
    (h : f.Admitted U N q lo hi B) (zero : f.b = 0)
    (diag : f.A = fun _ _ => spatialDiagonal n d) (tp : 0 ≤ T)
    (ep : 0 < ε) (eu : ε ≤ 1)
    (small : ∀ᵐ t : ℝ, T < t → f.energy U q t ≤ δ ∧ f.energy U q t ≤ ε^2) :
    ∀ᵐ t : ℝ, T+1 ≤ t → f.energy U q t ≤
      (ε^2*L*exp (2*ρ*(T+2)))*(1+t)^(2*k)*exp (-(2*ρ)*t) := by
  refine grid_to_time tp (by positivity) (by positivity) ?_
  filter_upwards [small,g B hb f h zero diag] with a sm step ha m
  have z := step (tp.trans_lt ha) (sm ha).1 ε ep eu (sm ha).2 m
  exact z.trans_eq (by ring)

end SpatialRDAttractor.Entry

