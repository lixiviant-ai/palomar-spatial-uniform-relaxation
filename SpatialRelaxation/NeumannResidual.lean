module

public import SpatialRelaxation.NeumannCut
public import SpatialRelaxation.Spectral

/-! The localized reaction error has zero first jet at balance. -/

@[expose] public section

open Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [Fintype E]

noncomputable def cutResidual (N : Network S E) (q : S → ℝ) (χ : (S → ℝ) → ℝ)
    (i : S) (z : S → ℝ) :=
  fderiv ℝ (cutCoordinate q χ i) z (N.field z) -
    N.reactionOp q (fun j => cutCoordinate q χ j z) i

variable {N : Network S E} {q : S → ℝ} {χ : (S → ℝ) → ℝ}

private theorem residual_line (hq : N.Balanced q) (onq : χ =ᶠ[𝓝 q] 1)
    (i : S) (v : S → ℝ) :
    HasDerivAt (fun t : ℝ => cutResidual N q χ i (q + t • v)) 0 0 := by
  let x := fun j => v j / √(q j)
  have eq (j : S) : √(q j) * x j = v j := by
    exact mul_div_cancel₀ _ (sqrt_pos.mpr (hq.1 j)).ne'
  have h := N.reactionOp_deriv hq x i
  simp only [eq] at h
  have ct : Tendsto (fun t : ℝ => q + t • v) (𝓝 0) (𝓝 q) := by
    have c : Continuous (fun t : ℝ => q + t • v) := by fun_prop
    have h0 : Tendsto (fun t : ℝ => q + t • v) (𝓝 0) (𝓝 (q + (0:ℝ) • v)) :=
      c.continuousAt
    rw [zero_smul, add_zero] at h0
    exact h0
  have h' := h.sub ((hasDerivAt_id' (0:ℝ)).mul_const (N.reactionOp q x i))
  rw [one_mul, sub_self] at h'
  apply h'.congr_of_eventuallyEq
  filter_upwards [ct.eventually (eventually_eventually_nhds.mpr onq)] with t ht
  have hχ : χ =ᶠ[𝓝 (q+t • v)] 1 := ht
  have a : (fun j => cutCoordinate q χ j (q+t • v)) = fun j => t*x j := by
    funext j
    simp only [cutCoordinate,hχ.self_of_nhds, Pi.one_apply, one_mul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, x, mul_div_assoc]
  rw [cutResidual, cutCoordinate_fderiv hχ, a]
  change _ - _ = N.field (q+t • v) i / √(q i) - t * N.reactionOp q x i
  congr 1
  unfold Network.reactionOp Network.complexPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_left_comm (_ / _) t, ← Finset.mul_sum]
  ring

theorem cut_residual_flat (hq : N.Balanced q) (sm : ContDiff ℝ ∞ χ)
    (kg : HasCompactSupport χ) (onq : χ =ᶠ[𝓝 q] 1) (i : S) :
    ContDiff ℝ 2 (cutResidual N q χ i) ∧ HasCompactSupport (cutResidual N q χ i) ∧
    cutResidual N q χ i q = 0 ∧ fderiv ℝ (cutResidual N q χ i) q = 0 := by
  have sc (j) : ContDiff ℝ ∞ (cutCoordinate q χ j) := by
    refine sm.mul ?_
    fun_prop
  have sr : ContDiff ℝ 2 (cutResidual N q χ i) := by
    refine (((sc i).fderiv_right (m := 2) (by simp)).clm_apply ?_).sub ?_
    · unfold Network.field Network.flux Network.monomial
      fun_prop
    · unfold Network.reactionOp Network.complexPair
      have sc' (j) : ContDiff ℝ 2 (cutCoordinate q χ j) := (sc j).of_le (by simp)
      fun_prop
  refine ⟨sr,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport χ) from kg)
    intro z hz
    by_contra h
    have off := notMem_tsupport_iff_eventuallyEq.mp h
    have a : cutCoordinate q χ i =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [off] with y hy
      simp [cutCoordinate,hy]
    apply hz
    rw [cutResidual,a.fderiv_eq]
    simp [Network.reactionOp,Network.complexPair,cutCoordinate,off.self_of_nhds]
  · have eq : N.field q i = 0 := by
      simp only [Network.field, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hq.2 (fun a => (a i : ℝ))).symm
    rw [cutResidual,cutCoordinate_fderiv onq,eq]
    simp [Network.reactionOp,Network.complexPair,cutCoordinate]
  · apply ContinuousLinearMap.ext
    intro v
    have line : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
    exact ((sr.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt_of_eq 0
      line (by simp)).unique (residual_line hq onq i v)

end SpatialRDAttractor.Entry

