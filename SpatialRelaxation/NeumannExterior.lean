module

public import SpatialRelaxation.NeumannHigh
public import SpatialRelaxation.NeumannMass

@[expose] public section
open MeasureTheory Real
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q d : S → ℝ}

/-- The discarded constant-mode mass is fourth order in the root
displacement. The retained quadratic form uses the same coordinates as
the projected evolution equation. -/
theorem exterior_energy [IsProbabilityMeasure (domainMeasure U)]
    {r : ℝ} (rp : 0 ≤ r) (s : Finset b.ι) (hz : b.zero ∈ s)
    (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    {u z : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (root : ∀ᵐ x ∂domainMeasure U, ∀ i, z x i = √(u x i) - √(q i))
    (h : ∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i))
    (comp : N.SameClass (fun i => ∫ x, u x i ∂domainMeasure U) q) :
    let y := fun j => b.coordinateMap N q j (fun i => ∫ x, b.e j x * z x i ∂domainMeasure U)
    let Z := ∫ x, ∑ i, (z x i)^2 ∂domainMeasure U
    4*r*(Z - ∑ j ∈ s, ∑ i, (y j i)^2) -
      4*(∑ j ∈ s, ∑ i, y j i * blockAction N q d (b.μ j) (y j) i) ≤
      4*(∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂domainMeasure U)) +
      2*(∫ x, ∑ i, z x i * N.gramOp q (z x) i ∂domainMeasure U) +
      4*r*(∑ i, (1/(2*√(q i)))^2)*Z^2 := by
  have g := b.retained_mass_gap s hz hq u z nn root (fun i => (h i).1) comp
  have a := b.high_dissipation r s hq hd high h
  dsimp only at g a ⊢
  linarith only [a,mul_le_mul_of_nonneg_left g (show 0 ≤ 4*r by positivity)]

end SpatialRDAttractor.Entry.NeumannBasis

