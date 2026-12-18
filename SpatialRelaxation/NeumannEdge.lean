module

public import SpatialRelaxation.NeumannFenchel
public import SpatialRelaxation.NeumannJump
public import SpatialRelaxation.NeumannActivity

@[expose] public section
open Real Filter Topology
open scoped ENNReal
namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] {N : Network S E} {q : S → ℝ}

theorem edge_cubic (N : Network S E) (hq : ∀ i, 0 < q i) (e : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : S → ℝ),
      ENNReal.ofReal (2*(N.jumpPair q x e)^2 - C*‖x‖^3) ≤
        extendedCost (activity q (N.src e) x) (activity q (N.dst e) x) := by
  obtain ⟨A,ap,ha⟩ := activity_taylor hq (N.src e)
  obtain ⟨B,bp,hb⟩ := activity_taylor hq (N.dst e)
  obtain ⟨K,kp,hk⟩ := jump_bound N q e
  let M := A+B+K
  have mp : 0 < M := by unfold M; positivity
  refine ⟨M^2+3*M^3,by positivity,?_⟩
  have small : ∀ᶠ x in 𝓝 (0 : S → ℝ), M*‖x‖ ≤ 1 :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (Iic_mem_nhds (by simp : M*‖(0 : S → ℝ)‖ < 1))
  filter_upwards [ha,hb,small] with x a b hx
  let t := -2*N.jumpPair q x e
  have ht : |t| ≤ M*‖x‖ :=
    (hk x).trans (mul_le_mul_of_nonneg_right (by unfold M;linarith) (norm_nonneg _))
  have h₁ : |activity q (N.dst e) x - 1| ≤ M*‖x‖ :=
    b.2.trans (mul_le_mul_of_nonneg_right (by unfold M;linarith) (norm_nonneg _))
  have h₂ : |activity q (N.src e) x - activity q (N.dst e) x - t| ≤ M*‖x‖^2 := by
    unfold t Network.jumpPair M
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp a.1).1,(abs_le.mp b.1).1,
      (abs_le.mp a.1).2,(abs_le.mp b.1).2,mul_nonneg kp.le (sq_nonneg ‖x‖)]
  refine le_iSup_of_le t (ENNReal.ofReal_le_ofReal ?_)
  exact le_trans (le_of_eq (by unfold t;ring)) (fenchel_cubic mp (norm_nonneg _) ht hx h₁ h₂)

private theorem sum_ofReal_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, a i) ≤ ∑ i ∈ s, ENNReal.ofReal (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem dissipation_cubic [Fintype E] (hq : N.Balanced q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0 : S → ℝ),
      ENNReal.ofReal (2*(∑ i, x i*N.gramOp q x i) - C*‖x‖^3) ≤
        N.extendedDissipation q (fun i => (√(q i)+x i)^2) := by
  choose C cp h using edge_cubic N hq.1
  have fp (e) := N.fluxPos hq.1 e
  let D := ∑ e, N.flux q e*C e
  have dp : 0 ≤ D := Finset.sum_nonneg fun e _ => mul_nonneg (fp e).le (cp e).le
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr h] with x hx
  rw [N.gramOp_energy]
  refine le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) :
      D ≤ D+1) (show 0 ≤ ‖x‖^3 by positivity)) _)) ?_
  unfold D Network.extendedDissipation
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (sum_ofReal_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [show 2*(N.flux q e * (N.jumpPair q x e)^2) - N.flux q e*C e*‖x‖^3 =
    N.flux q e * (2*(N.jumpPair q x e)^2-C e*‖x‖^3) by ring,ENNReal.ofReal_mul (fp e).le]
  exact mul_le_mul_right (hx e) _

end SpatialRDAttractor.Entry

