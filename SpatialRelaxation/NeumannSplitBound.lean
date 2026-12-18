module

public import SpatialRelaxation.NeumannSplit
public import SpatialRelaxation.NeumannFirst

/-! Static quadratic dissipation. The only possible defect is that of
the spatial mean, for which compatibility in root coordinates is approximate. -/

@[expose] public section

open MeasureTheory

namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q d : S → ℝ}
    {M l : ℝ} (b : NeumannBasis U)

theorem fluctuation_bound
    (high : ∀ j, j ≠ b.zero → M ≤ b.μ j) (hd : ∀ i, 0 < d i)
    (ray : ∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*M*(∑ i, d i*x i^2))
    (z : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ)
    (grad : ∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i)) :
    let m := fun i => ∫ x, z x i ∂domainMeasure U
    let w := fun x => z x - m
    2*l*(∫ x, ∑ i, w x i^2 ∂domainMeasure U) ≤
      4*(∑ i, d i*(∫ x, ∑ k, p x k i^2 ∂domainMeasure U)) +
      2*(∫ x, ∑ i, w x i * N.gramOp q (w x) i ∂domainMeasure U) := by
  intro m w
  let ν := domainMeasure U
  have hw (i) : MemLp (fun x => w x i) 2 ν := (grad i).1.sub (memLp_const _)
  have ig := gram_integrable N q w hw
  have iw := integrable_finsetSum Finset.univ (fun i _ => (hw i).integrable_sq)
  have id (i) := (hw i).integrable_sq.const_mul (d i)
  have ip := integrable_finsetSum Finset.univ (fun i _ => id i)
  have eq : (∫ x, ∑ i, d i*w x i^2 ∂ν) =
      ∑ i, d i * ∫ x, w x i^2 ∂ν := by
    rw [integral_finsetSum _ (fun i _ => id i)]
    simp only [integral_const_mul]
  have r : l*(∫ x, ∑ i, w x i^2 ∂ν) ≤
      (∫ x, ∑ i, w x i * N.gramOp q (w x) i ∂ν) +
      2*M*(∫ x, ∑ i, d i*w x i^2 ∂ν) := by
    have rhs := ip.const_mul (2*M)
    rw [← integral_const_mul,← integral_const_mul,← integral_add ig rhs]
    exact integral_mono (iw.const_mul l) (ig.add rhs) (fun x => ray (w x))
  rw [eq] at r
  have diff : M*(∑ i, d i * ∫ x, w x i^2 ∂ν) ≤
      ∑ i, d i*(∫ x, ∑ k, p x k i^2 ∂ν) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (g := fun i => d i * (M * ∫ x, w x i^2 ∂ν))
      (fun i _ => mul_left_comm M (d i) _) |>.le.trans ?_
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (b.sharp_poincare high (grad i)) (hd i).le
  unfold ν at r diff
  linarith only [r,diff]

theorem static_spatial_bound
    (high : ∀ j, j ≠ b.zero → M ≤ b.μ j) (hd : ∀ i, 0 < d i)
    (ray : ∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*M*(∑ i, d i*x i^2))
    (z : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ)
    (grad : ∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i)) :
    let m := fun i => ∫ x, z x i ∂domainMeasure U
    2*l*(∫ x, ∑ i, z x i^2 ∂domainMeasure U) ≤
      4*(∑ i, d i*(∫ x, ∑ k, p x k i^2 ∂domainMeasure U)) +
      2*(∫ x, ∑ i, z x i * N.gramOp q (z x) i ∂domainMeasure U) +
      2*(l*(∑ i, m i^2) - ∑ i, m i * N.gramOp q m i) := by
  intro m
  obtain ⟨a,c⟩ := neumann_split N q z (fun i => (grad i).1)
  rw [a,c]
  have bound := b.fluctuation_bound high hd ray z p grad
  unfold m
  dsimp only at bound
  linarith only [bound]

end SpatialRDAttractor.Entry.NeumannBasis

