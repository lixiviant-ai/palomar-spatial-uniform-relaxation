module

public import SpatialRelaxation.NeumannProjection
public import SpatialRelaxation.NeumannSplit

/-! Finite spatial projection retains at most the full Gram energy. -/

@[expose] public section

open MeasureTheory

namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ}

theorem bessel_projection (s : Finset b.ι) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 (domainMeasure U)) :
    (∑ j ∈ s, (∫ x, b.e j x * f x ∂domainMeasure U)^2) ≤
      ∫ x, f x^2 ∂domainMeasure U := by
  have h := b.e.orthonormal.sum_inner_products_le (s := s) (hf.toLp f)
  have a (j) : inner ℝ (b.e j) (hf.toLp f) = ∫ x, b.e j x * f x ∂domainMeasure U := by
    rw [domainL2_inner]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])
  have d : ‖hf.toLp f‖^2 = ∫ x, f x^2 ∂domainMeasure U := by
    rw [domainL2_norm_sq]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])
  simpa only [a, d, Real.norm_eq_abs, sq_abs] using h

theorem gram_projection (s : Finset b.ι) (hq : N.Balanced q)
    (z : (Fin n → ℝ) → S → ℝ) (h : ∀ i, MemLp (fun x => z x i) 2 (domainMeasure U)) :
    let c := fun j i => ∫ x, b.e j x * z x i ∂domainMeasure U
    (∑ j ∈ s, ∑ i, c j i * N.gramOp q (c j) i) ≤
      ∫ x, ∑ i, z x i * N.gramOp q (z x) i ∂domainMeasure U := by
  intro c
  have jump (r) : MemLp (fun x => N.jumpPair q (z x) r) 2 (domainMeasure U) := by
    simp_rw [N.jumpPair_sum]
    exact memLp_finsetSum _ fun i _ => (h i).mul_const _
  have coeff (j r) : N.jumpPair q (c j) r =
      ∫ x, b.e j x * N.jumpPair q (z x) r ∂domainMeasure U := by
    simp only [N.jumpPair_sum, Finset.mul_sum, ← mul_assoc]
    have ig (i) : Integrable (fun x => b.e j x * z x i * N.scaledChange q r i)
        (domainMeasure U) := ((Lp.memLp (b.e j)).integrable_mul (h i)).mul_const _
    rw [integral_finsetSum _ (fun i _ => ig i)]
    simp only [c, integral_mul_const]
  simp_rw [N.gramOp_energy, coeff]
  rw [Finset.sum_comm, integral_finsetSum _
    (fun r _ => (jump r).integrable_sq.const_mul _)]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← Finset.mul_sum, integral_const_mul]
  have pos : 0 < N.flux q r :=
    mul_pos (N.positive r) (Finset.prod_pos fun i _ => pow_pos (hq.1 i) _)
  exact mul_le_mul_of_nonneg_left (b.bessel_projection s (jump r)) pos.le

end SpatialRDAttractor.Entry.NeumannBasis

