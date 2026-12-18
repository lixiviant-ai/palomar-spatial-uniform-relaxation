module

public import SpatialRelaxation.EulerCapScale
public import SpatialRelaxation.ConeTest

@[expose] public section
open Real Set SpatialRDAttractor.EntropyCutoff
open scoped ContDiff
namespace SpatialRDAttractor.Entry

theorem euler_cap_extend {S : Type*} [Fintype S] (i : S) (A : ℝ) {R : ℝ} (rp : 0 < R) :
    let F := fun z : S → ℝ => (z i-A)*logCap R (1+∑ j,z j)
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ EqOn φ F (Ici 0) ∧
      EqOn (fderiv ℝ φ) (fderiv ℝ F) (Ici 0) ∧
      EqOn (fderiv ℝ (fderiv ℝ φ)) (fderiv ℝ (fderiv ℝ F)) (Ici 0) := by
  intro F
  let s := fun z : S → ℝ => 1+∑ j,z j
  have cs : ContDiff ℝ ∞ s := by unfold s; fun_prop
  have op : IsOpen {z | 0 < s z} := isOpen_lt continuous_const cs.continuous
  have hc : Ici 0 ⊆ {z | 0 < s z} := by
    intro z hz
    change 0 ≤ z at hz
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hz j)
  have sm : ContDiffOn ℝ ∞ F {z | 0 < s z} := by
    intro z hz
    have h : ContDiffAt ℝ ∞ (fun w : S → ℝ => w i-A) z := by fun_prop
    exact (h.mul ((logCap_smooth R (show 0 < s z from hz)).comp z cs.contDiffAt)).contDiffWithinAt
  have zero : ∀ z, 0 ≤ z → exp (2*R) < ‖z‖ → F z = 0 := by
    intro z hz h
    have lz : ‖z‖ ≤ ∑ j,z j := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => hz j)).mpr
      intro j
      rw [Real.norm_eq_abs,abs_of_nonneg (hz j)]
      exact Finset.single_le_sum (fun k _ => hz k) (Finset.mem_univ j)
    have hs : exp (2*R) ≤ s z := h.le.trans (lz.trans (le_add_of_nonneg_left one_pos.le))
    have hlog := (le_log_iff_exp_le (show 0 < s z from hc hz)).mpr hs
    unfold F logCap
    rw [chi_zero ((le_div_iff₀ rp).mpr hlog),mul_zero]
  obtain ⟨φ,hφ,kg,_,eq⟩ := compact_cone_test op hc sm _ zero
  exact ⟨φ,hφ,kg,eq⟩

end SpatialRDAttractor.Entry
