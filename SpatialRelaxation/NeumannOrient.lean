module

public import SpatialRelaxation.NeumannMap
public import SpatialRelaxation.NeumannProjector

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] (N : Network S E) (q : S → ℝ)

noncomputable def blockAction [Fintype E] (d : S → ℝ) (μ : ℝ) (x : S → ℝ) (i : S) :=
  N.reactionOp q x i - μ*d i*x i

namespace NeumannBasis
variable (b : NeumannBasis U)

noncomputable def orientation := b.constant.choose

theorem orientation_sq : b.orientation ^ 2 = 1 := by
  have a : |b.orientation| = 1 := b.constant.choose_spec.1
  rw [← sq_abs,a,one_pow]

/-- The zero eigenvector has arbitrary sign. Its projected coefficient
is oriented to the constant function one. -/
noncomputable def coordinateMap (j : b.ι) : (S → ℝ) →ₗ[ℝ] (S → ℝ) := by
  classical
  exact if j = b.zero then b.orientation • N.meanProjection q else LinearMap.id

theorem coordinate_zero (x : S → ℝ) :
    b.coordinateMap N q b.zero x = b.orientation • N.meanProjection q x := by
  simp [coordinateMap]

theorem coordinate_other {j : b.ι} (h : j ≠ b.zero) (x : S → ℝ) :
    b.coordinateMap N q j x = x := by simp [coordinateMap,h]

theorem coordinate_mean (x : S → ℝ) :
    N.meanMode q (b.coordinateMap N q b.zero x) := by
  rw [b.coordinate_zero]
  exact N.meanMode_smul (N.meanProjection_mem q x) _

theorem coordinate_integral (v : (Fin n → ℝ) → S → ℝ) :
    b.coordinateMap N q b.zero (fun k => ∫ x, b.e b.zero x * v x k ∂domainMeasure U) =
      N.meanProjection q (fun k => ∫ x, v x k ∂domainMeasure U) := by
  have eq : (fun k => ∫ x, b.e b.zero x * v x k ∂domainMeasure U) =
      b.orientation • (fun k => ∫ x, v x k ∂domainMeasure U) := by
    funext k
    rw [Pi.smul_apply,smul_eq_mul,← integral_const_mul]
    exact integral_congr_ae (b.constant.choose_spec.2.mono fun x hx => congrArg (· * v x k) hx)
  rw [eq,b.coordinate_zero,map_smul,smul_smul,← sq,b.orientation_sq,one_smul]

theorem coordinate_contract (j : b.ι) (x : S → ℝ) :
    (∑ i, (b.coordinateMap N q j x i)^2) ≤ ∑ i, x i^2 := by
  by_cases hj : j = b.zero
  · rw [hj,b.coordinate_zero]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,b.orientation_sq,one_mul]
    exact N.meanProjection_contract q x
  rw [b.coordinate_other N q hj]

variable {N q} [Fintype E]

theorem coordinate_action (hq : N.Balanced q) (j : b.ι) (d x : S → ℝ) :
    b.coordinateMap N q j (blockAction N q d (b.μ j) x) =
    blockAction N q d (b.μ j) (b.coordinateMap N q j x) := by
  by_cases h : j = b.zero
  · have z (w) : blockAction N q d (b.μ b.zero) w = N.reactionOp q w := by
      ext; simp [blockAction,b.freq_zero]
    rw [h,z,z,b.coordinate_zero,b.coordinate_zero,N.meanProjection_reaction hq]
    funext i
    simp only [Network.reactionOp,Network.complexPair,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [b.coordinate_other N q h,b.coordinate_other N q h]

end NeumannBasis
end SpatialRDAttractor.Entry

