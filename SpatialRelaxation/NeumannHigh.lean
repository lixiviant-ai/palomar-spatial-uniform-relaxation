module

public import SpatialRelaxation.NeumannGram
public import SpatialRelaxation.NeumannDiffusion
public import SpatialRelaxation.NeumannOrient

/-! Quadratic dissipation retained by a finite family of reaction–diffusion
blocks, with a uniform lower bound on the omitted modes. -/

@[expose] public section

open MeasureTheory

namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q d : S → ℝ}

theorem coordinate_gram (N : Network S E) (q : S → ℝ) (j : b.ι) (x : S → ℝ) :
    let y := b.coordinateMap N q j x
    (∑ i, y i * N.gramOp q y i) = ∑ i, x i * N.gramOp q x i := by
  by_cases hj : j = b.zero
  · rw [hj,b.coordinate_zero]
    dsimp only
    rw [N.gramOp_energy,N.gramOp_energy]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h := N.meanProjection_normal q x e
    simp only [N.jumpPair_sum,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] at h
    simp only [N.jumpPair_sum,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,
      mul_pow,b.orientation_sq,one_mul,sub_eq_zero.mp h]
  rw [b.coordinate_other N q hj]

theorem coordinate_dissipation (hq : N.Balanced q) (j : b.ι) (d x : S → ℝ) :
    let y := b.coordinateMap N q j x
    (-4) * (∑ i, y i * blockAction N q d (b.μ j) y i) =
      4 * (∑ i, b.μ j * d i * (x i)^2) + 2 * (∑ i, x i * N.gramOp q x i) := by
  intro y
  have a := N.reactionOp_symmetric hq y y
  have g : (∑ i, y i * N.gramOp q y i) = ∑ i, x i * N.gramOp q x i :=
    b.coordinate_gram N q j x
  have eq : (∑ i, y i * (b.μ j*d i*y i)) = ∑ i, b.μ j*d i*(x i)^2 := by
    by_cases hj : j = b.zero
    · simp [hj,b.freq_zero]
    unfold y
    rw [b.coordinate_other N q hj]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [blockAction,mul_sub,Finset.sum_sub_distrib,eq]
  linarith only [a,g]

theorem high_dissipation (r : ℝ) (s : Finset b.ι) (hq : N.Balanced q)
    (hd : ∀ i, 0 < d i) (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    {z : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    (h : ∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i)) :
    let c := fun j i => ∫ x, b.e j x * z x i ∂domainMeasure U
    let y := fun j => b.coordinateMap N q j (c j)
    4*r*((∫ x, ∑ i, (z x i)^2 ∂domainMeasure U) - ∑ j ∈ s, ∑ i, (c j i)^2) -
      4*(∑ j ∈ s, ∑ i, y j i * blockAction N q d (b.μ j) (y j) i) ≤
      4*(∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂domainMeasure U)) +
      2*(∫ x, ∑ i, z x i * N.gramOp q (z x) i ∂domainMeasure U) := by
  intro c y
  have gram := b.gram_projection s hq z (fun i => (h i).1)
  have diff := b.diffusion_projection r s hd high h
  have eq : -4*(∑ j ∈ s, ∑ i, y j i * blockAction N q d (b.μ j) (y j) i) =
      4*(∑ j ∈ s, ∑ i, b.μ j * d i * (c j i)^2) +
      2*(∑ j ∈ s, ∑ i, c j i * N.gramOp q (c j) i) := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => b.coordinate_dissipation hq j d (c j)
  dsimp only at gram diff
  unfold c at eq ⊢
  linarith only [gram,diff,eq]

end SpatialRDAttractor.Entry.NeumannBasis

