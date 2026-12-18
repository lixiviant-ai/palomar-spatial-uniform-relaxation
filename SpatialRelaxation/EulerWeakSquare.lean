module

public import SpatialRelaxation.EulerGradient

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

/-- The limit itself is an admissible weak test. The scalar square
inequality transfers the energy bound without any loss in its constant. -/
theorem euler_weak_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} {H : ℝ}
    (mu : ∀ j, MemLp (u j) 2 μ) (b : ∀ j, (∫ z, (u j z)^2 ∂μ) ≤ H)
    (y : Lp ℝ 2 μ) (weak : ∀ x : Lp ℝ 2 μ,
      Tendsto (fun j => ∫ z, u j z * x z ∂μ) atTop (𝓝 (∫ z, y z * x z ∂μ))) :
    (∫ z, (y z)^2 ∂μ) ≤ H := by
  have my := Lp.memLp y
  have est (j : ℕ) : 2 * (∫ z, u j z * y z ∂μ) ≤ H + ∫ z, (y z)^2 ∂μ := by
    refine le_trans ?_ (add_le_add_left (b j) _)
    rw [← integral_const_mul,← integral_add (mu j).integrable_sq my.integrable_sq]
    apply integral_mono (((mu j).integrable_mul my).const_mul 2)
      ((mu j).integrable_sq.add my.integrable_sq)
    intro z
    change 2 * (u j z * y z) ≤ (u j z)^2 + (y z)^2
    nlinarith only [sq_nonneg (u j z - y z)]
  have l := le_of_tendsto ((weak y).const_mul 2) (Eventually.of_forall est)
  simp only [← sq] at l
  linarith only [l]

end SpatialRDAttractor.Entry
