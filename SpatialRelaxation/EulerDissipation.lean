module

public import SpatialRelaxation.EulerLimit
public import SpatialRelaxation.EulerShifted
public import SpatialRelaxation.EulerLog

@[expose] public section
open MeasureTheory Set Real Topology Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {a r q K : ℝ}
    {f : DomainL2 U} {u : neumannForm U}

/-- The denominator floor is independent of the shift used in the logarithm. -/
theorem EulerStep.dissipation [IsFiniteMeasure (domainMeasure U)] (e : EulerStep a f u)
    (ap : 0 ≤ a) (rp : 0 < r) (qp : 0 < q)
    (bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K)
    (bu : ∀ᵐ x ∂domainMeasure U, formInclusion U u x ∈ Icc (0:ℝ) K) :
    (∫ x, rel q (formInclusion U u x) ∂domainMeasure U) +
    (∫ x, (√(f x)-√(formInclusion U u x))^2 ∂domainMeasure U) +
    a*eulerCost u r ≤ ∫ x, rel q (f x) ∂domainMeasure U := by
  have mf := (Lp.stronglyMeasurable f).measurable
  have mu := (Lp.stronglyMeasurable (formInclusion U u)).measurable
  have ir := euler_rel_int mu bu qp 0
  have ij := euler_jump_int mf mu bf bu 0
  simp only [add_zero] at ir ij
  rw [← integral_add ir ij]
  refine le_of_tendsto_of_tendsto
    ((euler_limit mf mu bf bu qp).add (tendsto_const_nhds (x := a*eulerCost u r)))
    (euler_rel_limit mf bf qp) ?_
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ r :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds rp)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [small,pos] with δ hδ dp
  exact e.shifted ap dp hδ qp bf bu (euler_log (form_gradient u) bu dp qp)

end SpatialRDAttractor.Entry
