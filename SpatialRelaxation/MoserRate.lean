module

public import SpatialRelaxation.MoserReaction
public import SpatialRelaxation.NeumannEvolution

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {R lo : ℝ}

def PowerTests (q : S → ℝ) (R : ℝ) (φ : S → ℕ → (S → ℝ) → ℝ) : Prop :=
  ∀ i m, ContDiff ℝ ∞ (φ i m) ∧ HasCompactSupport (φ i m) ∧
    ∀ z, ‖z‖ ≤ R →
      (φ i m =ᶠ[𝓝 z] fun y => (y i-q i)^m) ∧
      (∀ v, fderiv ℝ (φ i m) z v = (m:ℝ)*(z i-q i)^(m-1)*v i) ∧
      (∀ v w, fderiv ℝ (fderiv ℝ (φ i m)) z v w =
        (m:ℝ)*((m-1:ℕ):ℝ)*(z i-q i)^(m-2)*v i*w i)

private theorem power_diffusion {m : ℕ} (mp : 0 < m) {d : ℝ} (hl : 0 < lo)
    (hd : lo ≤ d) (x v : ℝ) :
    lo*((m:ℝ)*x^(m-1)*v)^2 ≤
      ((2*m:ℕ):ℝ)*((2*m-1:ℕ):ℝ)*x^(2*m-2)*v*(d*v) := by
  have h : m ≤ 2*m-1 := by omega
  have b : (m:ℝ) ≤ ((2*m-1:ℕ):ℝ) := by exact_mod_cast h
  have e : 2*m-2 = (m-1)*2 := by omega
  rw [e,pow_mul]
  have l : (m:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*m by omega)
  have a := mul_le_mul hd (mul_le_mul l b (by positivity) (by positivity))
    (by positivity) (hl.le.trans hd)
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (x^(m-1)*v))]

theorem PowerTests.rate_bound {φ : S → ℕ → (S → ℝ) → ℝ} (tests : PowerTests q R φ)
    (hq : N.Balanced q) (rp : 0 < R) (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 0 < m → ∀ z : S → ℝ, ‖z‖ ≤ R →
      ∀ p : Fin n → S → ℝ,
      (∑ i, rate N (φ i (2*m)) z p (spatialDiagonal n d)) ≤
        C*m*(∑ i, (z i-q i)^(2*m)) -
          lo*(∑ i, ∑ k, (fderiv ℝ (φ i m) z (gradient z p k))^2) := by
  obtain ⟨C,cp,bound⟩ := moser_reaction hq rp
  refine ⟨C,cp,?_⟩
  intro m mp z hz p
  unfold rate
  rw [Finset.sum_sub_distrib]
  apply sub_le_sub
  · refine le_trans (le_of_eq ?_) (bound z hz m mp)
    apply Finset.sum_congr rfl
    intro i _
    rw [((tests i (2*m)).2.2 z hz).2.1,Nat.cast_mul,Nat.cast_ofNat]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [((tests i m).2.2 z hz).2.1,((tests i (2*m)).2.2 z hz).2.2]
  have eq : diffusion (spatialDiagonal n d) (gradient z p) k i =
      d i * gradient z p k i := by
    simp [diffusion,spatialDiagonal,ite_mul]
  rw [eq]
  exact power_diffusion mp hl (hd i) _ _

end SpatialRDAttractor.Entry

