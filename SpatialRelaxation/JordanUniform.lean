module

public import SpatialRelaxation.SpectralBootstrap
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! A common envelope over all trajectories with the same initial estimate.
Taking the supremum only for E lets the variation inequality supply an
explicit upper envelope for Y. -/

@[expose] public section

open Real Finset

namespace SpatialRDAttractor.Bootstrap

theorem Blocks.uniform_envelope {ρ r C M b : ℝ} (k : ℕ)
    (hb : 0 < b) (gap : ρ < r) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    ∃ t > ρ, ∃ K : ℝ, 0 < K ∧ ∀ E Y, Blocks E Y ρ r C k →
      (∀ n : ℕ, E n ≤ M*exp (-b*n)) → ∀ n : ℕ,
      E n ≤ K*exp (-t*n) ∧ Y n ≤ K*(1+n:ℝ)^k*exp (-ρ*n) ∧
      E n ≤ K*(1+n:ℝ)^(2*k)*exp (-(2*ρ)*n) := by
  let data (E Y : ℕ → ℝ) := Blocks E Y ρ r C k ∧ ∀ n : ℕ, E n ≤ M*exp (-b*n)
  let A (n : ℕ) := {x : ℝ | x = 0 ∨ ∃ E Y, data E Y ∧ E n = x}
  let U (n) := sSup (A n)
  let V (n : ℕ) := C*(1+n:ℝ)^k *
    (exp (-ρ*n) + ∑ i ∈ range (n+1), exp (-ρ*((n:ℝ)-i))*U i)
  have zero (n) : 0 ∈ A n := Or.inl rfl
  have ne (n) : (A n).Nonempty := ⟨0,zero n⟩
  have up (n : ℕ) : M*exp (-b*n) ∈ upperBounds (A n) := by
    rintro x (rfl|⟨E,Y,h,rfl⟩)
    · positivity
    · exact h.2 n
  have bd (n) : BddAbove (A n) := ⟨_,up n⟩
  have un (n) : 0 ≤ U n := le_csSup (bd n) (zero n)
  have vn (n) : 0 ≤ V n := by
    unfold V
    exact mul_nonneg (by positivity) (add_nonneg (exp_pos _).le
      (sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (un i)))
  have eu {E Y} (h : data E Y) (n) : E n ≤ U n :=
    le_csSup (bd n) (show E n ∈ A n from Or.inr ⟨E,Y,h,rfl⟩)
  have yv {E Y} (h : data E Y) (n) : Y n ≤ V n := by
    refine (h.1.variation n).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (sum_le_sum fun i _ => ?_)) (by positivity))
    exact mul_le_mul_of_nonneg_left (eu h i) (exp_pos _).le
  have env : Blocks U V ρ r C k := by
    refine ⟨un,vn,hc,gap,?_,fun _ => le_rfl⟩
    intro n
    apply csSup_le (ne (n+1))
    rintro x (rfl|⟨E,Y,h,rfl⟩)
    · exact add_nonneg (mul_nonneg (exp_pos _).le (un n)) (mul_nonneg hc (sq_nonneg _))
    · exact (h.1.dissipation n).trans (add_le_add (mul_le_mul_of_nonneg_left (eu h n)
        (exp_pos _).le) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (h.1.mode n) (yv h n) _) hc))
  have first : Decays U b 0 := by
    refine ⟨M,hm,fun n => ?_⟩
    rw [pow_zero,mul_one]
    exact csSup_le (ne n) (up n)
  obtain ⟨⟨t,tp,D,dp,d⟩,⟨F,fp,f⟩,G,gp,g⟩ := env.envelope first hb
  let K := D+F+G+1
  have kd : D ≤ K := by unfold K; linarith
  have kf : F ≤ K := by unfold K; linarith
  have kg : G ≤ K := by unfold K; linarith
  refine ⟨t,tp,K,by unfold K; positivity,?_⟩
  intro E Y h init n
  have data' : data E Y := ⟨h,init⟩
  refine ⟨(eu data' n).trans ((d n).trans ?_), (yv data' n).trans ((f n).trans ?_),
    (eu data' n).trans ((g n).trans ?_)⟩
  · rw [pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right kd (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kf (by positivity))
      (exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kg (by positivity))
      (exp_pos _).le

end SpatialRDAttractor.Bootstrap

