module

public import SpatialRelaxation.EulerCapScale

@[expose] public section
open Real Set Filter Topology SpatialRDAttractor.EntropyCutoff
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {A R : ℝ} {z : S → ℝ} {i : S}

/-- Interpolate between a concentration and the positive plateau A. -/
noncomputable def eulerPlateau (A R : ℝ) (z : S → ℝ) (i : S) :=
  A + (z i-A)*logCap R (1+∑ j, z j)

theorem eulerPlateau_nonneg (ha : 1 ≤ A) (nn : ∀ j, 0 ≤ z j) (R : ℝ) (i : S) :
    0 ≤ eulerPlateau A R z i := by
  have h : logCap R (1+∑ j, z j) ∈ Icc (0:ℝ) 1 := chi_bound _
  unfold eulerPlateau
  nlinarith only [mul_nonneg (nn i) h.1,
    mul_nonneg (zero_le_one.trans ha) (sub_nonneg.mpr h.2)]

theorem eulerPlateau_ge (R : ℝ) (hz : A ≤ z i) : A ≤ eulerPlateau A R z i :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz) (chi_bound _).1)

/-- Strict separation of the cutoff threshold from the box gives identity
on an ambient neighborhood, even at boundary points of the cone. -/
theorem eulerPlateau_eq (hr : max 0 (Real.log (1+(Fintype.card S : ℝ)*A)) < R)
    (nn : ∀ j, 0 ≤ z j) (ub : ∀ j, z j ≤ A) : eulerPlateau A R =ᶠ[𝓝 z] id := by
  have rp := (max_lt_iff.mp hr).1
  have sp : 0 < 1+∑ j, z j := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => nn j)
  have hsum : ∑ j, z j ≤ (Fintype.card S : ℝ)*A := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => ub j)
  have lt : Real.log (1+∑ j, z j) < R :=
    (Real.log_le_log sp (by gcongr)).trans_lt (max_lt_iff.mp hr).2
  have hc : ContinuousAt (fun w : S → ℝ => 1+∑ j, w j) z := by fun_prop
  have ht : Tendsto (fun w : S → ℝ => Real.log (1+∑ j, w j)) (𝓝 z)
      (𝓝 (Real.log (1+∑ j, z j))) := (hc.log sp.ne').tendsto
  filter_upwards [ht.eventually (gt_mem_nhds lt)] with w hw
  funext j
  change A + (w j-A)*chi (Real.log (1+∑ j, w j)/R) = w j
  rw [chi_one ((div_le_one rp).mpr (le_of_lt hw)),mul_one,add_sub_cancel]

end SpatialRDAttractor.Entry
