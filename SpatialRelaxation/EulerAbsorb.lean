module

public import SpatialRelaxation.EulerPair

@[expose] public section
namespace SpatialRDAttractor.Entry

/-- A single coefficient controls the entire discrete variation budget.
The sum of reciprocal diffusivities also covers an empty index type. -/
theorem euler_absorb {S : Type*} [Fintype S] {d C : S → ℝ} {A M : ℝ}
    (dp : ∀ i, 0 < d i) (cp : ∀ i, 0 < C i) (an : 0 ≤ A) (mn : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ Y : ℝ) (J G B : S → ℝ), 0 < τ → 0 ≤ Y →
      (∀ i, 0 ≤ J i) → (∀ i, 0 ≤ G i) →
      (∀ i, B i ≤ τ*d i*(C i*(Y+∑ j, G j))) →
      A*τ + M*(∑ i, J i) + (∑ i, B i) ≤
        K*(τ*(1+Y) + ∑ i, (J i + τ*d i*G i)) := by
  let P := ∑ i, d i*C i
  let Q := ∑ i, (d i)⁻¹
  have pn : 0 ≤ P := Finset.sum_nonneg fun i _ => (mul_pos (dp i) (cp i)).le
  have qn : 0 ≤ Q := Finset.sum_nonneg fun i _ => (inv_pos.mpr (dp i)).le
  let K := 1+A+M+P+P*Q
  refine ⟨K,by unfold K; positivity,?_⟩
  intro τ Y J G B tp yn jn gn bound
  have b : (∑ i, B i) ≤ τ*P*(Y+∑ j, G j) := by
    unfold P
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (bound i).trans_eq ?_
    ring
  have g : τ*(∑ i, G i) ≤ Q*(∑ i, τ*d i*G i) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have q : (d i)⁻¹ ≤ Q :=
      Finset.single_le_sum (f := fun j => (d j)⁻¹)
        (fun j _ => (inv_pos.mpr (dp j)).le) (Finset.mem_univ i)
    calc
      _ = (d i)⁻¹*(τ*d i*G i) := by
        rw [mul_comm τ (d i),mul_assoc (d i),inv_mul_cancel_left₀ (dp i).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right q
        (mul_nonneg (mul_pos tp (dp i)).le (gn i))
  have pq := mul_nonneg pn qn
  have ka : A ≤ K := by unfold K; linarith
  have km : M ≤ K := by unfold K; linarith
  have kp : P ≤ K := by unfold K; linarith
  have kq : P*Q ≤ K := by unfold K; linarith
  have js : 0 ≤ ∑ i, J i := Finset.sum_nonneg fun i _ => jn i
  have gs : 0 ≤ ∑ i, τ*d i*G i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_pos tp (dp i)).le (gn i)
  rw [Finset.sum_add_distrib]
  linarith only [b,mul_le_mul_of_nonneg_left g pn,
    mul_le_mul_of_nonneg_right ka tp.le,mul_le_mul_of_nonneg_right km js,
    mul_le_mul_of_nonneg_right kp (mul_nonneg tp.le yn),
    mul_le_mul_of_nonneg_right kq gs]

end SpatialRDAttractor.Entry

