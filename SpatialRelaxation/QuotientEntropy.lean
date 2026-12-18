module

public import SpatialRelaxation.ProfileDual
public import SpatialRelaxation.NeumannQuadratic

@[expose] public section
open Real Filter Topology Set
namespace SpatialRDAttractor.Entry

theorem quotient_scalar {q z : ℝ} (hq : 0 < q) (hz : 4*|z| ≤ √q) :
    0 < √q+z ∧ 2*z^2-66/√q*|z|^3 ≤ rel q ((√q+z)^2) ∧
      rel q ((√q+z)^2) ≤ 9*z^2 := by
  have p := sqrt_pos.mpr hq
  have sp : 0 < √q+z := by linarith [neg_le_abs z]
  have eq := sq_sqrt hq.le
  have a : |2*z/√q| ≤ 2*|z|/√q := by
    rw [abs_div,abs_mul,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hr : 2*(2*|z|/√q) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one p]
    linarith
  have d := profile_dual hq (sq_nonneg (√q+z)) a (le_refl 0) (by positivity) hr
  have id : -(2*z/√q)*((√q+z)^2-q)+q*(2*z/√q)^2/2+
      q*(0^2/2+8*(2*|z|/√q)^3) = -2*z^2 + (64*|z|^3-2*z^3)/√q := by
    generalize he : √q = s at *
    rw [← eq]
    field_simp
    ring
  refine ⟨sp,?_,?_⟩
  · have b : (64*|z|^3-2*z^3)/√q ≤ 66/√q*|z|^3 := by
      rw [div_mul_eq_mul_div]
      have h := neg_le_abs (z^3)
      rw [abs_pow] at h
      exact div_le_div_of_nonneg_right (by linarith only [h]) p.le
    linarith only [d,id,b]
  have xp := sq_pos_of_pos sp
  have l := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos xp hq)) xp.le
  have b : ((√q+z)^2-q)^2 ≤ 9*z^2*q := by
    have v : (2*√q+z)^2 ≤ (3*√q)^2 :=
      pow_le_pow_left₀ (by linarith [neg_le_abs z]) (by linarith [le_abs_self z]) 2
    rw [show (√q+z)^2-q = (2*√q+z)*z by linarith, mul_pow]
    exact (mul_le_mul_of_nonneg_right v (sq_nonneg z)).trans_eq (by
      rw [mul_pow,eq]; ring)
  unfold rel
  refine le_trans (b := (√q+z)^2*((√q+z)^2/q-1)-(√q+z)^2+q)
    (by linarith only [l]) ?_
  field_simp
  linarith only [b]

variable {S : Type*} [Fintype S] {q : S → ℝ}

theorem quotient_entropy (hq : ∀ i, 0 < q i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : S → ℝ),
      (∀ i, 0 < √(q i)+z i) ∧
      2*(∑ i, z i^2) - C*‖z‖^3 ≤ entropy q (fun i => (√(q i)+z i)^2) ∧
      entropy q (fun i => (√(q i)+z i)^2) ≤ 9*(∑ i, z i^2) := by
  let C := ∑ i, 66/√(q i)
  have cn : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  have small (i) : ∀ᶠ z in 𝓝 (0 : S → ℝ), 4*|z i| ≤ √(q i) :=
    (continuous_const.mul (continuous_apply i).abs).continuousAt.eventually
      (Iic_mem_nhds (by simpa using sqrt_pos.mpr (hq i)))
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr small] with z hz
  have h (i) := quotient_scalar (hq i) (hz i)
  refine ⟨fun i => (h i).1,?_,?_⟩
  · refine le_trans (b := 2*(∑ i, z i^2)-C*‖z‖^3)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity)) _) ?_
    unfold C entropy
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => le_trans ?_ (h i).2.1
    have u := norm_le_pi_norm z i
    rw [Real.norm_eq_abs] at u
    gcongr
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h i).2.2

end SpatialRDAttractor.Entry

