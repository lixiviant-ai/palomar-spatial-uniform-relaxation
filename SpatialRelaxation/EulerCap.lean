module

public import SpatialRelaxation.EulerCutJet
public import SpatialRelaxation.EulerHessianScale
public import SpatialRelaxation.EulerCapExtend
public import SpatialRelaxation.EulerRelativeTaylor
public import SpatialRelaxation.EulerFlux

@[expose] public section
open Real Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {S : Type*} [Fintype S]

private theorem floor_pair (z p r : S → ℝ) (nn : ∀ i, 0 ≤ z i) :
    (‖p‖^2+‖r‖^2)/(1+∑ j,z j) ≤ floorSum z p + floorSum z r := by
  have sn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nn j)
  have h : ‖z‖ ≤ ∑ j,z j := by
    refine (pi_norm_le_iff_of_nonneg sn).mpr fun i => ?_
    rw [Real.norm_of_nonneg (nn i)]
    exact Finset.single_le_sum (f := z) (fun j _ => nn j) (Finset.mem_univ i)
  apply (div_le_iff₀ (by positivity : 0 < 1+∑ j,z j)).mpr
  rw [mul_comm, mul_add]
  have a : ‖z‖+1 ≤ 1+∑ j,z j := by linarith
  exact add_le_add ((floorSum_bound nn p).trans (mul_le_mul_of_nonneg_right a
    (floorSum_nonneg nn p))) ((floorSum_bound nn r).trans
      (mul_le_mul_of_nonneg_right a (floorSum_nonneg nn r)))

theorem euler_cap (S : Type*) [Fintype S] (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ p, fderiv ℝ φ z p =
        p i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,p j)) ∧
      (∀ z p r, (∀ j, 0 ≤ z j) → |fderiv ℝ (fderiv ℝ φ) z p r| ≤
        (K/R)*(floorSum z p + floorSum z r)) ∧
      (∀ x y, (∀ j, 0 ≤ x j) → (∀ j, 0 ≤ y j) →
        |φ x - φ y - fderiv ℝ φ y (x-y)| ≤ (2*K/R)*∑ j, rel (y j+1) (x j+1)) := by
  obtain ⟨C,cp,cb⟩ := logCap_bounds
  obtain ⟨K,kp,hk⟩ := euler_hessian_scale cp A S
  refine ⟨K,kp,?_⟩
  intro R hr i
  have rp := zero_lt_one.trans_le hr
  obtain ⟨φ,sm,supp,eq,eq1,eq2⟩ := euler_cap_extend i A rp
  have sp (z : S → ℝ) (nn : ∀ j, 0 ≤ z j) : 0 < 1+∑ j,z j :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => nn j)
  have hb (z p r : S → ℝ) (nn : ∀ j, 0 ≤ z j) :
      |fderiv ℝ (fderiv ℝ φ) z p r| ≤ (K/R)*(floorSum z p + floorSum z r) := by
    have jet := euler_cut_jet i A (z := z) (logCap_smooth R (sp z nn)) p r
    rw [eq2 (show z ∈ Ici (0 : S → ℝ) from nn),jet.2]
    obtain ⟨a,b⟩ := cb R hr _ (sp z nn)
    exact (hk R rp z p r i nn _ _ a b).trans
      (mul_le_mul_of_nonneg_left (floor_pair z p r nn) (by positivity))
  refine ⟨φ,sm,supp,fun z nn => eq (show z ∈ Ici (0 : S → ℝ) from nn),?_,hb,?_⟩
  · intro z nn p
    rw [eq1 (show z ∈ Ici (0 : S → ℝ) from nn)]
    exact (euler_cut_jet i A (z := z) (logCap_smooth R (sp z nn)) p p).1
  · apply euler_relative_taylor sm
    intro z p nn
    exact (hb z p p nn).trans_eq (by ring)

end SpatialRDAttractor.Entry
