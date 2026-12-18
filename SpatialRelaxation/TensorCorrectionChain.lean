module

public import SpatialRelaxation.EulerPlateauOuter
public import SpatialRelaxation.ConeTest
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
open Real Set SpatialRDAttractor.EntropyCutoff
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- Subtract the constant at infinity on the cone before compact extension.
The linear terms cancel in the derivative of the correction. -/
theorem tensor_correction_chain {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) (A : ℝ) :
    ∃ (F : (S → ℝ) → ℝ) (c : ℝ), ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
        F z + c = fderiv ℝ φ z (fun i => z i - A) - φ z ∧
        ∀ r, fderiv ℝ F z r = fderiv ℝ (fderiv ℝ φ) z r (fun i => z i-A) := by
  obtain ⟨L,hl,outer,same⟩ := euler_plateau_outer sm kg
  let R := max 0 (Real.log (1+(Fintype.card S : ℝ)*L)) + 1
  have hr : max 0 (Real.log (1+(Fintype.card S : ℝ)*L)) < R := lt_add_one _
  have rp := (max_lt_iff.mp hr).1
  let W := fun z : S → ℝ => z - fun _ => A
  let G := fun z : S → ℝ => fderiv ℝ φ z (W z) - φ z + φ (fun _ => L)
  have sd : ContDiff ℝ ∞ (fderiv ℝ φ) := sm.fderiv_right (by simp)
  have sw : ContDiff ℝ ∞ W := contDiff_id.sub contDiff_const
  have sg : ContDiff ℝ ∞ G := ((sd.clm_apply sw).sub sm).add contDiff_const
  have zero : ∀ z, 0 ≤ z → max (exp (2*R)) L < ‖z‖ → G z = 0 := by
    intro z hz h
    have big : ∃ i, L ≤ z i := by
      by_contra! hsmall
      apply (max_lt_iff.mp h).2.not_ge
      apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hl)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_of_nonneg (hz i)]
      exact (hsmall i).le
    obtain ⟨i,hi⟩ := big
    have lz : ‖z‖ ≤ ∑ j,z j := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => hz j)).mpr
      intro j
      rw [Real.norm_eq_abs,abs_of_nonneg (hz j)]
      exact Finset.single_le_sum (fun k _ => hz k) (Finset.mem_univ j)
    have hs : exp (2*R) ≤ 1+∑ j,z j :=
      (max_lt_iff.mp h).1.le.trans (lz.trans (le_add_of_nonneg_left one_pos.le))
    have hlog := (le_log_iff_exp_le ((exp_pos _).trans_le hs)).mpr hs
    have flat : eulerPlateau L R z = fun _ => L := by
      funext j
      unfold eulerPlateau logCap
      rw [chi_zero ((le_div_iff₀ rp).mpr hlog),mul_zero,add_zero]
    have value := same R hr z hz
    rw [flat] at value
    simp [G,(outer z i hi).1,value]
  obtain ⟨F,sF,kF,_,eq,eq1,_⟩ :=
    compact_cone_test isOpen_univ (subset_univ _) sg.contDiffOn _ zero
  refine ⟨F,-φ (fun _ => L),sF,kF,?_⟩
  intro z nn
  have hz : z ∈ Ici 0 := nn
  constructor
  · rw [eq hz]
    exact add_neg_cancel_right _ _
  intro r
  have dw : HasFDerivAt W (ContinuousLinearMap.id ℝ (S → ℝ)) z :=
    (hasFDerivAt_id z).sub_const _
  have dg : HasFDerivAt G _ z :=
    ((((sd.differentiable (by simp) z).hasFDerivAt.clm_apply dw).sub
      (sm.differentiable (by simp) z).hasFDerivAt).add_const (φ (fun _ => L)))
  rw [eq1 hz,dg.fderiv]
  simp [W]
  exact (map_sub (fderiv ℝ (fderiv ℝ φ) z r) z (fun _ => A)).symm

end SpatialRDAttractor.Entry
