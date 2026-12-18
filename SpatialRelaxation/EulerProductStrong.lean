module

public import SpatialRelaxation.NeumannProductLimit

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

/-- A uniformly essentially bounded multiplier preserves strong L²
convergence when it converges almost everywhere. -/
theorem euler_product_strong {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : ℕ → X → ℝ} {a₀ b₀ : X → ℝ} {M : ℝ}
    (ma : ∀ j, AEStronglyMeasurable (a j) μ) (ma₀ : AEStronglyMeasurable a₀ μ)
    (ba : ∀ j, ∀ᵐ z ∂μ, |a j z| ≤ M) (ba₀ : ∀ᵐ z ∂μ, |a₀ z| ≤ M)
    (la : ∀ᵐ z ∂μ, Tendsto (fun j => a j z) atTop (𝓝 (a₀ z)))
    (mb : ∀ j, MemLp (b j) 2 μ) (mb₀ : MemLp b₀ 2 μ)
    (lb : Tendsto (fun j => ∫ z, (b j z-b₀ z)^2 ∂μ) atTop (𝓝 0)) :
    (∀ j, MemLp (fun z => a j z*b j z) 2 μ) ∧ MemLp (fun z => a₀ z*b₀ z) 2 μ ∧
      Tendsto (fun j => ∫ z, (a j z*b j z-a₀ z*b₀ z)^2 ∂μ) atTop (𝓝 0) := by
  refine ⟨fun j => bounded_mul_L2 (ma j) (ba j) (mb j),bounded_mul_L2 ma₀ ba₀ mb₀,?_⟩
  let c := fun j z => if |a j z| ≤ M then a j z else 0
  have eq (j) : a j =ᵐ[μ] c j := (ba j).mono fun _ hz => (ite_eq_left hz).symm
  have mc (j) := (ma j).congr (eq j)
  have bc (j z) : |c j z| ≤ |M| := by
    unfold c
    split
    · exact le_trans (by assumption) (le_abs_self _)
    · rw [abs_zero]
      exact abs_nonneg _
  have lc : ∀ᵐ z ∂μ, Tendsto (fun j => c j z) atTop (𝓝 (a₀ z)) := by
    filter_upwards [la,ae_all_iff.mpr eq] with z hz he
    exact hz.congr he
  refine (bounded_multiplier_limit mb mb₀ mc ma₀ bc lb lc).congr' (Eventually.of_forall fun j => ?_)
  apply integral_congr_ae
  filter_upwards [eq j] with z hz
  rw [hz]

end SpatialRDAttractor.Entry
