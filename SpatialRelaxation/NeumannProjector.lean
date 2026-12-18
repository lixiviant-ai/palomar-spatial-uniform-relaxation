module

public import SpatialRelaxation.NeumannMean

/-! Linear projection onto compatible mean perturbations. -/

@[expose] public section

namespace SpatialRDAttractor.Network

variable {S E : Type*} [Fintype S] (N : Network S E)

private theorem projection_unique {q x y z : S → ℝ}
    (hy : N.meanMode q y) (hz : N.meanMode q z)
    (ny : N.normalMode q (x-y)) (nz : N.normalMode q (x-z)) : y = z := by
  have nn : N.normalMode q (y-z) := by
    intro e
    have a := ny e
    have b := nz e
    simp only [N.jumpPair_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at a b ⊢
    exact sub_eq_zero.mpr ((sub_eq_zero.mp a).symm.trans (sub_eq_zero.mp b))
  have h : ∑ i, (y-z) i * (y-z) i = 0 := by
    conv_lhs =>
      arg 2
      ext i
      rhs
      rw [Pi.sub_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, hy _ nn, hz _ nn, sub_zero]
  apply sub_eq_zero.mp
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg ((y-z) j))).mp h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp he).elim id id

theorem meanProjection_exists (q : S → ℝ) :
    ∃ P : (S → ℝ) →ₗ[ℝ] (S → ℝ), ∀ x, N.meanMode q (P x) ∧ N.normalMode q (x-P x) := by
  choose w hw hk using N.mean_decompose q
  let p := fun x => x - w x
  have n (x) : N.normalMode q (x - p x) := by
    simpa only [p,sub_sub_cancel] using hw x
  have add (x y) : p (x+y) = p x + p y := by
    apply N.projection_unique (hk (x+y)) _ (n (x+y))
    · intro e
      rw [add_sub_add_comm]
      have a := n x e
      have b := n y e
      rw [N.jumpPair_sum] at a b
      simp only [N.jumpPair_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    · intro v hv
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, p, hk x v hv, hk y v hv, add_zero]
  have smul (c : ℝ) (x) : p (c • x) = c • p x := by
    apply N.projection_unique (hk (c • x)) (N.meanMode_smul (hk x) c) (n _)
    intro e
    rw [← smul_sub]
    have a := n x e
    rw [N.jumpPair_sum] at a
    simp only [N.jumpPair_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact (congrArg (c*·) a).trans (mul_zero _)
  exact ⟨{ toFun := p, map_add' := add, map_smul' := smul }, fun x => ⟨hk x,n x⟩⟩

noncomputable def meanProjection (q : S → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (N.meanProjection_exists q).choose

theorem meanProjection_mem (q x : S → ℝ) : N.meanMode q (N.meanProjection q x) :=
  ((N.meanProjection_exists q).choose_spec x).1

theorem meanProjection_normal (q x : S → ℝ) : N.normalMode q (x - N.meanProjection q x) :=
  ((N.meanProjection_exists q).choose_spec x).2

theorem meanProjection_eq {q x : S → ℝ} (hx : N.meanMode q x) : N.meanProjection q x = x := by
  apply N.projection_unique (N.meanProjection_mem q x) hx (N.meanProjection_normal q x)
  intro e
  simp [N.jumpPair_sum]

theorem meanProjection_pythagoras (q x : S → ℝ) :
    (∑ i, (N.meanProjection q x i)^2) + (∑ i, (x i - N.meanProjection q x i)^2) =
      ∑ i, x i^2 := by
  have ortho := N.meanProjection_mem q x _ (N.meanProjection_normal q x)
  rw [← add_zero ((∑ i, (N.meanProjection q x i)^2) + _), ← mul_zero (2:ℝ), ← ortho,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  ring

theorem meanProjection_contract (q x : S → ℝ) :
    (∑ i, (N.meanProjection q x i)^2) ≤ ∑ i, x i^2 :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    sq_nonneg (x i - N.meanProjection q x i))).trans (N.meanProjection_pythagoras q x).le

theorem meanProjection_reaction [Fintype E] {q : S → ℝ} (hq : N.Balanced q) (x : S → ℝ) :
    N.meanProjection q (N.reactionOp q x) = N.reactionOp q (N.meanProjection q x) := by
  rw [N.meanProjection_eq (N.reactionOp_image q x)]
  funext i
  have h := congrFun (N.reactionOp_normal hq (N.meanProjection_normal q x)) i
  simp only [reactionOp,complexPair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
    sub_mul,Pi.zero_apply] at h
  exact sub_eq_zero.mp h

end SpatialRDAttractor.Network

