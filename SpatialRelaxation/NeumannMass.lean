module

public import SpatialRelaxation.NeumannMeanBound
public import SpatialRelaxation.NeumannOrient

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor

variable {S E : Type*} [Fintype S] {N : Network S E} {q : S → ℝ}

theorem Network.mean_mass_gap {m a : S → ℝ} (comp : N.meanMode q (m+a)) :
    (∑ i, m i^2) - (∑ i, (N.meanProjection q m i)^2) ≤ ∑ i, a i^2 := by
  have eq := N.meanProjection_eq comp
  rw [map_add] at eq
  have dist : (∑ i, (m i - N.meanProjection q m i)^2) =
      ∑ i, (a i - N.meanProjection q a i)^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun eq i
    simp only [Pi.add_apply] at h
    rw [show m i - N.meanProjection q m i = N.meanProjection q a i - a i by linarith only [h],
      sub_sq_comm]
  linarith only [dist,N.meanProjection_pythagoras q m,N.meanProjection_pythagoras q a,
    show 0 ≤ ∑ i, (N.meanProjection q a i)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _]

namespace Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)

/-- Only the normal part of the constant mode is discarded by projection.
Conservation bounds its squared norm by a fourth-order error. -/
theorem retained_mass_gap [Fintype E] [IsProbabilityMeasure (domainMeasure U)]
    (s : Finset b.ι) (hz : b.zero ∈ s) (hq : N.Balanced q)
    (u z : (Fin n → ℝ) → S → ℝ) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (root : ∀ᵐ x ∂domainMeasure U, ∀ i, z x i = √(u x i) - √(q i))
    (h : ∀ i, MemLp (fun x => z x i) 2 (domainMeasure U))
    (comp : N.SameClass (fun i => ∫ x, u x i ∂domainMeasure U) q) :
    let c := fun j i => ∫ x, b.e j x * z x i ∂domainMeasure U
    (∑ j ∈ s, ∑ i, (c j i)^2) - (∑ j ∈ s, ∑ i, (b.coordinateMap N q j (c j) i)^2) ≤
      (∑ i, (1/(2*√(q i)))^2) * (∫ x, ∑ i, z x i^2 ∂domainMeasure U)^2 := by
  classical
  intro c
  let m := fun i => ∫ x, z x i ∂domainMeasure U
  have cm : c b.zero = b.orientation • m := by
    funext i
    unfold c m
    rw [Pi.smul_apply,smul_eq_mul,← integral_const_mul]
    exact integral_congr_ae (b.constant.choose_spec.2.mono fun x hx => congrArg (· * z x i) hx)
  have pm : b.coordinateMap N q b.zero (c b.zero) = N.meanProjection q m :=
    b.coordinate_integral N q z
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem b.zero hz]
  · rw [pm,cm]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,b.orientation_sq,one_mul]
    exact (Network.mean_mass_gap (Network.root_mean_compatible hq u z nn root h comp)).trans
      (mean_correction_sq q z h)
  intro j _ hj
  rw [b.coordinate_other N q hj,sub_self]

end Entry.NeumannBasis
end SpatialRDAttractor

