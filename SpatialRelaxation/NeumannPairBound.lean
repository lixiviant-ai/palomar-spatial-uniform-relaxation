module

public import SpatialRelaxation.NeumannIntegrated

@[expose] public section

open Real

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]

theorem modalPair_bound (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : b.ι → ModePath S) (t : ℝ),
      modalPair N q d b s r y t ≤ K*(∑ j ∈ s, ∑ i, (y j).value t i^2) := by
  obtain ⟨A,ap,h⟩ := neumann_large (fun j => -blockMap N q d (b.μ j)) s 0 zero_lt_one
  refine ⟨|r|+4*A,by positivity,?_⟩
  intro y t
  let Y := fun j => (y j).value t
  let H := ∑ j ∈ s, ∑ i, (Y j i)^2
  have nn (j) : 0 ≤ ∑ i, (Y j i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ H := Finset.sum_nonneg fun j _ => nn j
  have hy (j) (hj : j ∈ s) (i) : |Y j i| ≤ 1*√H := by
    rw [one_mul]
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun k => (Y j k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun k _ => nn k) hj)
  have bound := h H Y hp hy
  simp only [mul_zero,zero_mul,zero_add,LinearMap.neg_apply,Pi.neg_apply,mul_neg,
    Finset.sum_neg_distrib,sub_neg_eq_add] at bound
  unfold modalPair
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self r) hp) bound

end SpatialRDAttractor.Entry

