module

public import SpatialRelaxation.NeumannTaylor
public import SpatialRelaxation.Spectral

/-! Local expansion of mass-action activities under square-root displacements. -/

@[expose] public section

open Real Filter Topology Metric

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {q : S → ℝ}

noncomputable def activity (q : S → ℝ) (a : S → ℕ) (x : S → ℝ) :=
  Network.monomial ((fun i => (√(q i)+x i)^2)/q) a

theorem activity_zero (hq : ∀ i, 0 < q i) (a : S → ℕ) : activity q a 0 = 1 := by
  unfold activity Network.monomial
  exact Finset.prod_eq_one fun i _ => by
    simp only [Pi.div_apply,Pi.zero_apply,add_zero,sq_sqrt (hq i).le,div_self (hq i).ne',one_pow]

private theorem power_line {u : ℝ} (hu : 0 < u) (v : ℝ) (m : ℕ) :
    HasDerivAt (fun t : ℝ => ((√u + t*v)^2/u)^m) (2*((m:ℝ)/√u*v)) 0 := by
  have d : HasDerivAt (fun t : ℝ => √u + t*v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add (√u))
  convert! (((d.fun_pow 2).div_const u).fun_pow m) using 1
  simp only [zero_mul, add_zero, sq_sqrt hu.le, div_self hu.ne', one_pow,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have h := sqrt_pos.mpr hu
  field_simp
  rw [sq_sqrt hu.le]
  ring

omit [Fintype S] in
private theorem activity_line (hq : ∀ i, 0 < q i) (a : S → ℕ) (x : S → ℝ) (s : Finset S) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, ((√(q i) + t*x i)^2/q i)^a i)
      (2 * (∑ i ∈ s, (a i:ℝ)/√(q i)*x i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert! (power_line (hq i) (x i) (a i)).fun_mul ih using 1
    have eq (j) : ((√(q j) + (0:ℝ)*x j)^2/q j)^a j = 1 := by
      rw [zero_mul,add_zero,sq_sqrt (hq j).le,div_self (hq j).ne',one_pow]
    simp only [eq,Finset.prod_const_one,mul_one,one_mul,mul_add]

theorem activity_smooth (q : S → ℝ) (a : S → ℕ) : ContDiff ℝ 2 (activity q a) := by
  unfold activity Network.monomial
  simp only [Pi.div_apply]
  fun_prop

theorem activity_fderiv (hq : ∀ i, 0 < q i) (a : S → ℕ) (x : S → ℝ) :
    fderiv ℝ (activity q a) 0 x = 2 * Network.complexPair q x a := by
  have line : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const x)
  exact (((activity_smooth q a).differentiable (by norm_num) 0).hasFDerivAt.comp_hasDerivAt_of_eq
    0 line (zero_smul ℝ x).symm).unique (activity_line hq a x Finset.univ)

theorem activity_taylor (hq : ∀ i, 0 < q i) (a : S → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : S → ℝ),
      |activity q a x - 1 - 2 * Network.complexPair q x a| ≤ C*‖x‖^2 ∧
      |activity q a x - 1| ≤ C*‖x‖ := by
  obtain ⟨K,kp,h⟩ := local_quadratic 0 (activity_smooth q a)
  let D := fderiv ℝ (activity q a) 0
  refine ⟨K + ‖D‖, by positivity, ?_⟩
  filter_upwards [h,closedBall_mem_nhds 0 zero_lt_one] with x hx hball
  rw [activity_zero hq,sub_zero] at hx
  have small : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hball
  constructor
  · rw [← activity_fderiv hq]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg D))
      (sq_nonneg _))
  calc
    _ ≤ |activity q a x - 1 - D x| + |D x| := by
      simpa only [sub_add_cancel] using abs_add_le (activity q a x - 1 - D x) (D x)
    _ ≤ K*‖x‖^2 + ‖D‖*‖x‖ := add_le_add hx (by rw [← Real.norm_eq_abs]; exact D.le_opNorm x)
    _ ≤ (K+‖D‖)*‖x‖ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) small) kp.le) le_rfl

end SpatialRDAttractor.Entry

