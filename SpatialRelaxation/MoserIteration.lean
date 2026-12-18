module

public import SpatialRelaxation.MoserPeak
public import SpatialRelaxation.MoserScale

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

private theorem double_threshold {m n : ℕ} {K A L : ℝ} (kp : 1 ≤ K)
    (eq : A = K*2^(2*n)) (mp : 0 < m) :
    K*(m:ℝ)^(2*n)*((A*L)^m/(A*(m:ℝ)^(2*n)))^2 =
      (A*L)^(2*m)/(A*((2*m:ℕ):ℝ)^(2*n)) := by
  have k : 0 < K := zero_lt_one.trans_le kp
  subst A
  push_cast
  rw [mul_pow (2 : ℝ) (m : ℝ),Nat.mul_comm 2 m,pow_mul _ m 2]
  field_simp

/-- Time-weighted doubling from the first moment. The peak estimate
removes dependence on higher moments at the start of the interval. -/
theorem moser_iteration {n : ℕ} (hn : 0 < n) {A C D : ℝ}
    (ap : 0 < A) (cp : 0 < C) (dp : 0 < D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (L : ℝ) (Y : ℕ → ℝ → ℝ), 0 ≤ L →
      (∀ t ∈ Icc (0:ℝ) 1, Y 1 t ≤ L) →
      (∀ m : ℕ, 0 < m → AbsolutelyContinuousOnInterval (Y (2*m)) 0 1) →
      (∀ m : ℕ, 0 < m → ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 →
        0 ≤ Y m t ∧ 0 ≤ Y (2*m) t ∧ ∃ G : ℝ, 0 ≤ G ∧
          deriv (Y (2*m)) t ≤ C*m*Y (2*m) t-D*G ∧
          ∀ s : ℝ, 0 < s → s ≤ 1/2 →
            Y (2*m) t ≤ A*(s^2*G+((s^n)⁻¹)^2*(Y m t)^2)) →
      ∀ j : ℕ, Y (2^j) 1 ≤ (B*L)^(2^j : ℕ) := by
  obtain ⟨K,kp,scale⟩ := moser_scale n ap cp dp
  let B := K*2^(2*n)
  have bl : 1 ≤ B := one_le_mul_of_one_le_of_one_le kp (one_le_pow₀ (by norm_num))
  have bp := zero_lt_one.trans_le bl
  refine ⟨B,bl,?_⟩
  intro L Y lp base ac law
  let W := fun m : ℕ => 2*n*(m-1)
  let F := fun m : ℕ => (B*L)^m/(B*(m:ℝ)^(2*n))
  have step (j : ℕ) : ∀ t ∈ Icc (0:ℝ) 1, t^(W (2^j))*Y (2^j) t ≤ F (2^j) := by
    induction j with
    | zero =>
      intro t ht
      simpa [W,F,mul_div_cancel_left₀ _ bp.ne'] using base t ht
    | succ j ih =>
      rw [pow_succ']
      let m : ℕ := 2^j
      have mp : 0 < m := by unfold m; positivity
      have wp : 0 < W (2*m) := Nat.mul_pos (by positivity) (by omega)
      refine moser_peak (ac m mp) wp (by unfold F; positivity) ?_
      filter_upwards [law m mp] with t ht mem peak
      obtain ⟨xp,yp,G,gp,v,nash⟩ := ht mem
      have pt := mem.1
      refine scale m mp t _ _ _ _ pt mem.2 yp gp v nash ?_
      have old : t^(W m)*Y m t ≤ F m := ih t ⟨pt.le,mem.2⟩
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) old 2)
        (show 0 ≤ K*(m:ℝ)^(2*n) from mul_nonneg (zero_le_one.trans kp) (by positivity))
      have w : W (2*m) = W m*2+2*n := by
        unfold W
        rw [show 2*m-1 = (m-1)*2+1 by omega]
        ring
      have e : K*(m:ℝ)^(2*n)*(F m)^2 = F (2*m) :=
        double_threshold (n := n) (L := L) kp rfl mp
      rw [e,mul_pow,← pow_mul] at h
      change F (2*m) < t^(W (2*m))*Y (2*m) t at peak
      rw [w,pow_add] at peak
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ t^(W m*2) by positivity)
      linarith only [h,peak]
  intro j
  have z := step j 1 ⟨zero_le_one,le_rfl⟩
  rw [one_pow,one_mul] at z
  exact z.trans (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le bl
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by decide))))))

end SpatialRDAttractor.Entry

