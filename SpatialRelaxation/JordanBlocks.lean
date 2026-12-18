module

public import SpatialRelaxation.JordanDiscrete
public import SpatialRelaxation.JordanUniform

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

variable {J S : Type*} [Fintype S] {ρ l K β : ℝ} {k : ℕ}

noncomputable def bandSq (s : Finset J) (y : J → ModePath S) (t : ℝ) :=
  ∑ j ∈ s, ∑ i, (y j).value t i^2

theorem band_envelope (s : Finset J) (D : s → ℝ) (k : ℕ)
    (gap : ρ < l) (kp : 0 < K) (bp : 0 < β) :
    ∃ L : ℝ, 0 < L ∧ ∀ (y : J → ModePath S) (a ε : ℝ) (H : ℕ → ℝ),
      0 < ε → H 0 ≤ ε^2 → (∀ i, 0 ≤ H i) →
      (∀ i : ℕ, H i ≤ H 0*exp (-β*i)) →
      (∀ (m : ℕ) (Y : ℝ), (∀ t ∈ Ioc (a+m) (a+m+1), bandSq s y t ≤ Y^2) →
        H (m+1) ≤ exp (-2*l)*H m + K*Y^2) →
      (∀ j : s, ∀ (m : ℕ) (t : ℝ), t ∈ Ioc (a+m) (a+m+1) →
        ‖(y j).value t‖ ≤ ε*scaledMajorant ρ (D j) k (fun i => H i/ε^2) m) →
      ∀ m : ℕ, H m ≤ ε^2*(L*(1+m:ℝ)^(2*k)*exp (-(2*ρ)*m)) ∧
        ∀ t ∈ Ioc (a+m) (a+m+1), bandSq s y t ≤ (ε*(L*(1+m:ℝ)^k*exp (-ρ*m)))^2 := by
  let W := ∑ j : s, ∑ _ : S, (D j)^2
  have wp : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let C := K + √W
  have cp : 0 < C := by unfold C; positivity
  have kd : K ≤ C := le_add_of_nonneg_right (sqrt_nonneg _)
  have wc : W ≤ C^2 := (sq_sqrt wp).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left kp.le) _)
  obtain ⟨_,_,L,lp,env⟩ := Bootstrap.Blocks.uniform_envelope k bp gap cp.le zero_le_one
  refine ⟨L,lp,?_⟩
  intro y a ε H ep init hp first step bound
  let G := fun i => H i/ε^2
  let Y := scaledMajorant ρ C k G
  have gp (i) : 0 ≤ G i := div_nonneg (hp i) (sq_nonneg ε)
  have size (m : ℕ) (t : ℝ) (ht : t ∈ Ioc (a+m) (a+m+1)) :
      bandSq s y t ≤ (ε*Y m)^2 := by
    let R := ε*scaledMajorant ρ 1 k G m
    have point (j : s) (i : S) : (y j).value t i^2 ≤ D j^2*R^2 := by
      rw [← mul_pow,← sq_abs]
      have v := (norm_le_pi_norm ((y j).value t) i).trans (bound j m t ht)
      rw [Real.norm_eq_abs] at v
      refine pow_le_pow_left₀ (abs_nonneg _) (v.trans_eq ?_) _
      unfold R G scaledMajorant
      ring
    unfold bandSq
    rw [← Finset.sum_attach]
    calc
      _ ≤ ∑ j : s, ∑ _ : S, D j^2*R^2 := Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun i _ => point j i
      _ = W*R^2 := by simp only [W,Finset.sum_mul]
      _ ≤ C^2*R^2 := mul_le_mul_of_nonneg_right wc (sq_nonneg _)
      _ = _ := by unfold R Y scaledMajorant; ring
  have blocks := scaled_blocks gap cp.le kd ep hp (fun m => step m (ε*Y m) (size m))
  have initial (m : ℕ) : G m ≤ 1*exp (-β*m) := by
    rw [one_mul]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mpr
      ((first m).trans ((mul_le_mul_of_nonneg_right init (exp_pos _).le).trans_eq (mul_comm _ _)))
  intro m
  obtain ⟨_,ym,hm⟩ := env G Y blocks initial m
  refine ⟨?_,fun t ht => (size m t ht).trans (pow_le_pow_left₀
    (mul_nonneg ep.le (majorant_nonneg cp.le gp _)) (mul_le_mul_of_nonneg_left ym ep.le) _)⟩
  rw [mul_comm (ε^2)]
  exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp hm

end SpatialRDAttractor.Entry

