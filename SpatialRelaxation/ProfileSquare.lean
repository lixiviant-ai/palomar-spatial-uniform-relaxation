module

public import SpatialRelaxation.ProfileShape

@[expose] public section

open MeasureTheory Set
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} (b : NeumannBasis U)
    (s : Finset b.ι) (Y : b.ι → S → ℝ) (i : S)

theorem synthesis_mem :
    MemLp (fun x => b.synthesis s Y x i) 2 (domainMeasure U) :=
  memLp_finsetSum s fun j _ => (Lp.memLp (b.e j)).mul_const (b.shapeSign j * Y j i)

theorem synthesis_integrable [IsFiniteMeasure (domainMeasure U)] :
    Integrable (fun x => b.synthesis s Y x i) (domainMeasure U) :=
  (b.synthesis_mem s Y i).integrable (by norm_num)

theorem synthesis_sq_integrable :
    Integrable (fun x => (b.synthesis s Y x i)^2) (domainMeasure U) :=
  (b.synthesis_mem s Y i).integrable_sq

theorem synthesis_pair {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (domainMeasure U)) :
    (∫ x, f x * b.synthesis s Y x i ∂domainMeasure U) =
    ∑ j ∈ s, (∫ x, f x * b.e j x ∂domainMeasure U) * (b.shapeSign j * Y j i) := by
  have h (j) : Integrable (fun x => f x * b.e j x * (b.shapeSign j * Y j i))
      (domainMeasure U) := (hf.integrable_mul (Lp.memLp (b.e j))).mul_const _
  simp only [synthesis,Finset.mul_sum,← mul_assoc (f _) (b.e _ _)]
  rw [integral_finsetSum _ (fun j _ => h j)]
  simp only [integral_mul_const]

theorem synthesis_projection (j : b.ι) (hj : j ∈ s) :
    (∫ x, b.e j x * b.synthesis s Y x i ∂domainMeasure U) = b.shapeSign j * Y j i := by
  rw [b.synthesis_pair s Y i (Lp.memLp (b.e j)),Finset.sum_eq_single_of_mem j hj]
  · rw [← domainL2_inner,real_inner_self_eq_norm_sq,b.e.orthonormal.norm_eq_one,one_pow,one_mul]
  intro k _ ne
  rw [← domainL2_inner,b.e.orthonormal.2 ne.symm,zero_mul]

/-- Finite Parseval identity for the oriented spatial modes. -/
theorem synthesis_square :
    (∫ x, (b.synthesis s Y x i)^2 ∂domainMeasure U) = ∑ j ∈ s, (Y j i)^2 := by
  simp_rw [sq]
  rw [b.synthesis_pair s Y i (b.synthesis_mem s Y i)]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp_rw [mul_comm (b.synthesis s Y _ i) (b.e j _),b.synthesis_projection s Y i j hj]
  rw [← sq,mul_pow,b.shapeSign_sq,one_mul,sq]

end SpatialRDAttractor.Entry.NeumannBasis
