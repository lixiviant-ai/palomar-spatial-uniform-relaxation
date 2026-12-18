module

public import SpatialRelaxation.NeumannMean
public import SpatialRelaxation.NeumannSplitBound

/-! Integrated Rayleigh bound in root coordinates, including the correction from
the exact conserved averages. -/

@[expose] public section

open MeasureTheory Real

namespace SpatialRDAttractor

variable {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X] {ν : Measure X}
    {N : Network S E} {q : S → ℝ}

theorem Entry.mean_correction_sq (q : S → ℝ) (z : X → S → ℝ)
    (h : ∀ i, MemLp (fun x => z x i) 2 ν) :
    (∑ i, ((∫ x, z x i^2 ∂ν) / (2*√(q i)))^2) ≤
      (∑ i, (1/(2*√(q i)))^2) * (∫ x, ∑ i, z x i^2 ∂ν)^2 := by
  rw [integral_finsetSum _ (fun i _ => (h i).integrable_sq), Finset.sum_mul]
  have nn (i : S) : 0 ≤ ∫ x, z x i^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  refine Finset.sum_le_sum fun i _ => ?_
  have le := Finset.single_le_sum (f := fun j => ∫ x, z x j^2 ∂ν)
    (fun j _ => nn j) (Finset.mem_univ i)
  rw [div_eq_mul_inv, mul_pow, one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn i) le 2) (sq_nonneg _)

theorem Network.root_mean_compatible [IsProbabilityMeasure ν]
    (hq : N.Balanced q) (u z : X → S → ℝ)
    (nn : ∀ᵐ x ∂ν, ∀ i, 0 ≤ u x i)
    (root : ∀ᵐ x ∂ν, ∀ i, z x i = √(u x i) - √(q i))
    (h : ∀ i, MemLp (fun x => z x i) 2 ν)
    (comp : N.SameClass (fun i => ∫ x, u x i ∂ν) q) :
    N.meanMode q ((fun i => ∫ x, z x i ∂ν) +
      (fun i => (∫ x, z x i^2 ∂ν) / (2*√(q i)))) := by
  let y := (fun i => ∫ x, z x i ∂ν) + (fun i => (∫ x, z x i^2 ∂ν) / (2*√(q i)))
  have hy : N.meanMode q ((2:ℝ) • y) := by
    rw [N.meanMode_iff_sameClass hq]
    have eq : (fun i => q i + √(q i) * ((2:ℝ) • y) i) = fun i => ∫ x, u x i ∂ν := by
      funext i
      have ei : (∫ x, u x i ∂ν) = ∫ x, q i + (2*√(q i))*z x i + z x i^2 ∂ν := by
        apply integral_congr_ae
        filter_upwards [nn,root] with x nx rx
        rw [rx i]
        nlinarith only [sq_sqrt (nx i), sq_sqrt (hq.1 i).le]
      have ii := ((h i).integrable (by norm_num)).const_mul (2*√(q i))
      have ij : Integrable (fun x => q i + (2*√(q i))*z x i) ν :=
        (integrable_const (q i)).add ii
      rw [ei, integral_add ij (h i).integrable_sq,
        integral_add (integrable_const _) ii, integral_const_mul,
        integral_const, probReal_univ, one_smul]
      simp only [y, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      have hpos := sqrt_pos.mpr (hq.1 i)
      field_simp
      ring
    rw [eq]
    exact comp
  have res := N.meanMode_smul hy (2:ℝ)⁻¹
  rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at res
  exact res

namespace Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {d : S → ℝ} {M l : ℝ} (b : NeumannBasis U)

theorem static_spatial_corrected
    (high : ∀ j, j ≠ b.zero → M ≤ b.μ j) (hd : ∀ i, 0 < d i)
    (ray : ∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*M*(∑ i, d i*x i^2))
    (hl : 0 ≤ l)
    (mean : ∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i)
    (z : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ)
    (grad : ∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i))
    (comp : N.meanMode q ((fun i => ∫ x, z x i ∂domainMeasure U) +
      (fun i => (∫ x, z x i^2 ∂domainMeasure U) / (2*√(q i))))) :
    2*l*(∫ x, ∑ i, z x i^2 ∂domainMeasure U) ≤
      4*(∑ i, d i*(∫ x, ∑ k, p x k i^2 ∂domainMeasure U)) +
      2*(∫ x, ∑ i, z x i * N.gramOp q (z x) i ∂domainMeasure U) +
      2*l*(∑ i, (1/(2*√(q i)))^2) * (∫ x, ∑ i, z x i^2 ∂domainMeasure U)^2 := by
  have r := (N.mean_penalty hl mean comp).trans
    (mul_le_mul_of_nonneg_left (mean_correction_sq q z (fun i => (grad i).1)) hl)
  refine (b.static_spatial_bound high hd ray z p grad).trans (add_le_add le_rfl ?_)
  linarith only [r]

end Entry.NeumannBasis

end SpatialRDAttractor

