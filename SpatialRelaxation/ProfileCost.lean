module

public import SpatialRelaxation.NeumannDynamics

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S]
    {N : Network S E} {q : S → ℝ} {b : NeumannBasis U} {s : Finset b.ι}
    {M : b.ι → ℝ} {Y : b.ι → S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

theorem profile_cost {h : ℝ} (hp : 0 ≤ h)
    (small : (∫ x, entropy q (u x) ∂domainMeasure U) ≤ h^2)
    (mp : ∀ j, 0 < M j)
    (ctl : ∀ j ∈ s, CoefficientControl N b j q (M j) u (Y j)) :
    (∀ j ∈ s, ∀ i, |Y j i| ≤ M j*h) ∧
    (∑ j ∈ s, ∑ i, Y j i^2) -
      (∑ j ∈ s, ∑ i, Y j i * b.coordinateMap N q j (fun k =>
         ∫ x, b.e j x * ((u x k-q k)/√(q k)) ∂domainMeasure U) i) ≤
      (∑ j ∈ s, ∑ _i : S, (M j)^2)*h^3 := by
  have size (j) (hj : j ∈ s) (i) : |Y j i| ≤ M j*h :=
    (ctl j hj i).1.trans (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hp,small⟩) (mp j).le)
  refine ⟨size,?_⟩
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq,← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  have a := (ctl j hj i).2.2.trans (mul_le_mul_of_nonneg_left small (mp j).le)
  exact (mul_le_mul (size j hj i) a (abs_nonneg _) (mul_nonneg (mp j).le hp)).trans_eq
    (by ring)

end SpatialRDAttractor.Entry

