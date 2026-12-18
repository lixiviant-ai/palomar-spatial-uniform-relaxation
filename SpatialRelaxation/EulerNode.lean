module

public import SpatialRelaxation.EulerTelescope

@[expose] public section
namespace SpatialRDAttractor.Entry

theorem euler_node_sum (x b : ℕ → ℝ) (m : ℕ) (off : b m = 0) :
    x 0*b 0 + ∑ j ∈ Finset.range m, x (j+1)*(b (j+1)-b j) =
      -(∑ j ∈ Finset.range m, (x (j+1)-x j)*b j) := by
  have e (j : ℕ) : x (j+1)*(b (j+1)-b j) =
      (x (j+1)*b (j+1)-x j*b j) - (x (j+1)-x j)*b j := by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun j => x j*b j),off]
  ring

theorem euler_node_chain {S : Type*} [Fintype S] (v : ℕ → S → ℝ) (a : ℕ → ℝ)
    (φ : (S → ℝ) → ℝ) (D : (S → ℝ) → (S → ℝ) → S → ℝ)
    (chain : ∀ x y, ∑ i, (y i-x i)*D x y i = φ y-φ x) (m : ℕ) (off : a m = 0) :
    let b := fun j i => a j * D (v j) (v (j+1)) i
    (∑ i, (v 0 i*b 0 i + ∑ j ∈ Finset.range m, v (j+1) i*(b (j+1) i-b j i))) =
      φ (v 0)*a 0 + ∑ j ∈ Finset.range m, φ (v (j+1))*(a (j+1)-a j) := by
  intro b
  have h (i : S) := euler_node_sum (fun j => v j i) (fun j => b j i) m (by simp [b,off])
  rw [euler_node_sum (fun j => φ (v j)) a m off]
  simp_rw [h]
  rw [Finset.sum_neg_distrib,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← chain,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold b
  ring

end SpatialRDAttractor.Entry
