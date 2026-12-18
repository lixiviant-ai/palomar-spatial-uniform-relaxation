module

public import SpatialRelaxation.NeumannEdge

@[expose] public section
open Real Filter Topology
open scoped ENNReal
namespace SpatialRDAttractor.Entry

private theorem log_near_one {a u : ℝ} (ha : |a-1| ≤ u) (hu : u ≤ 1/4) :
    0 < a ∧ |log a| ≤ 2*u := by
  have lo := (abs_le.mp ha).1
  have hi := (abs_le.mp ha).2
  have un := (abs_nonneg _).trans ha
  have ap : 0 < a := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr ap)
  rw [log_inv] at h
  have v : a⁻¹ ≤ 2*u+1 := by
    rw [inv_eq_one_div,div_le_iff₀ ap]
    nlinarith only [lo,mul_nonneg un (show 0 ≤ a-1/2 by linarith)]
  exact ⟨ap,abs_le.mpr ⟨by linarith,by linarith [log_le_sub_one_of_pos ap]⟩⟩

private theorem upper_activity {a b t r M : ℝ} (mp : 0 < M) (rp : 0 ≤ r)
    (small : M*r ≤ 1/4) (ha : |a-1| ≤ M*r)
    (hb : |b-1| ≤ M*r) (gap : |a-b-t| ≤ M*r^2) :
    extendedCost a b ≤ ENNReal.ofReal (t^2/2 + (4*M^2+136*M^3)*r^3) := by
  obtain ⟨ap,la⟩ := log_near_one ha small
  obtain ⟨bp,lb⟩ := log_near_one hb small
  let y := log (a/b)
  have hy : |y| ≤ 4*M*r := by
    unfold y
    rw [log_div ap.ne' bp.ne']
    linarith only [la,lb,abs_sub (log a) (log b)]
  have v : |b| ≤ 2 := by rw [abs_of_pos bp]; linarith [(abs_le.mp hb).2]
  have e : |exp y-1-y-y^2/2| ≤ |y|^3 := by
    have d := Real.exp_bound (show |y| ≤ 1 by linarith) (n := 3) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at d
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp d).1,(abs_le.mp d).2,
      show 0 ≤ |y|^3 by positivity]
  have first : |(a-b-t)*y| ≤ 4*M^2*r^3 := by
    rw [abs_mul]
    exact (mul_le_mul gap hy (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have second : |(b-1)*y^2| ≤ 16*M^3*r^3 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hy 2)
      (by positivity) (by positivity)).trans_eq (by ring)
  have third : |b*(exp y-1-y-y^2/2)| ≤ 128*M^3*r^3 := by
    rw [abs_mul]
    exact (mul_le_mul v (e.trans (pow_le_pow_left₀ (abs_nonneg _) hy 3))
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have eq : b*exp y = a := by
    rw [show exp y = a/b from exp_log (div_pos ap bp),mul_div_cancel₀ _ bp.ne']
  rw [extendedCost_pos ap bp]
  apply ENNReal.ofReal_le_ofReal
  change a*y-a+b ≤ _
  linarith only [eq,sq_nonneg (t-y),(abs_le.mp first).2,
    (abs_le.mp second).1,(abs_le.mp third).1]

variable {S E : Type*} [Fintype S] {N : Network S E} {q : S → ℝ}

theorem edge_cubic_upper (N : Network S E) (hq : ∀ i, 0 < q i) (e : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : S → ℝ),
      extendedCost (activity q (N.src e) x) (activity q (N.dst e) x) ≤
        ENNReal.ofReal (2*(N.jumpPair q x e)^2 + C*‖x‖^3) := by
  obtain ⟨A,ap,ha⟩ := activity_taylor hq (N.src e)
  obtain ⟨B,bp,hb⟩ := activity_taylor hq (N.dst e)
  obtain ⟨K,kp,_⟩ := jump_bound N q e
  let M := A+B+K
  have mp : 0 < M := by unfold M; positivity
  refine ⟨4*M^2+136*M^3,by positivity,?_⟩
  have small : ∀ᶠ x in 𝓝 (0 : S → ℝ), M*‖x‖ ≤ 1/4 :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (Iic_mem_nhds (by norm_num : M*‖(0 : S → ℝ)‖ < 1/4))
  filter_upwards [ha,hb,small] with x a b hx
  let t := -2*N.jumpPair q x e
  have h₀ : |activity q (N.src e) x - 1| ≤ M*‖x‖ :=
    a.2.trans (mul_le_mul_of_nonneg_right (by unfold M;linarith) (norm_nonneg _))
  have h₁ : |activity q (N.dst e) x - 1| ≤ M*‖x‖ :=
    b.2.trans (mul_le_mul_of_nonneg_right (by unfold M;linarith) (norm_nonneg _))
  have h₂ : |activity q (N.src e) x - activity q (N.dst e) x - t| ≤ M*‖x‖^2 := by
    unfold t Network.jumpPair M
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp a.1).1,(abs_le.mp b.1).1,
      (abs_le.mp a.1).2,(abs_le.mp b.1).2,mul_nonneg kp.le (sq_nonneg ‖x‖)]
  rw [show 2*(N.jumpPair q x e)^2 = t^2/2 by unfold t; ring]
  exact upper_activity mp (norm_nonneg _) hx h₀ h₁ h₂

theorem dissipation_cubic_upper [Fintype E] (hq : N.Balanced q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : S → ℝ),
      N.extendedDissipation q (fun i => (√(q i)+x i)^2) ≤
        ENNReal.ofReal (2*(∑ i, x i*N.gramOp q x i) + C*‖x‖^3) := by
  choose C cp h using edge_cubic_upper N hq.1
  have fp (e) := N.fluxPos hq.1 e
  let D := ∑ e, N.flux q e*C e
  have dp : 0 ≤ D := Finset.sum_nonneg fun e _ => mul_nonneg (fp e).le (cp e).le
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr h] with x hx
  rw [N.gramOp_energy]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (show D ≤ D+1 by linarith)
      (show 0 ≤ ‖x‖^3 by positivity))))
  unfold D Network.extendedDissipation
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  have nn (e : E) (_ : e ∈ Finset.univ) :
      0 ≤ 2*(N.flux q e * (N.jumpPair q x e)^2) + N.flux q e*C e*‖x‖^3 := by
    have hf := fp e
    have := cp e
    positivity
  rw [ENNReal.ofReal_sum_of_nonneg nn]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show 2*(N.flux q e * (N.jumpPair q x e)^2) + N.flux q e*C e*‖x‖^3 =
    N.flux q e * (2*(N.jumpPair q x e)^2+C e*‖x‖^3) by ring,ENNReal.ofReal_mul (fp e).le]
  exact mul_le_mul_right (hx e) _

end SpatialRDAttractor.Entry

