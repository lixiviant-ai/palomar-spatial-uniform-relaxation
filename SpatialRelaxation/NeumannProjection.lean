module

public import SpatialRelaxation.NeumannBasis

@[expose] public section
open MeasureTheory Set Filter
open scoped InnerProduct
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)

/-- A finite projection error estimate directly for the representative
and weak gradient in the renormalized solution. -/
theorem projection (M : ℝ) (s : Finset b.ι) (high : ∀ i ∉ s, M ≤ b.μ i)
    {f : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) f a) :
    (∑ i ∈ s, b.μ i * (∫ x, b.e i x * f x ∂domainMeasure U)^2) +
      M*((∫ x, f x^2 ∂domainMeasure U) -
        ∑ i ∈ s, (∫ x, b.e i x * f x ∂domainMeasure U)^2) ≤
      ∫ x, ∑ k, (a x k)^2 ∂domainMeasure U := by
  obtain ⟨v,hv,ha⟩ := h.exists_form
  have m (i) : inner ℝ (b.e i) (formInclusion U v) =
      ∫ x, b.e i x * f x ∂domainMeasure U := by
    rw [domainL2_inner]
    exact integral_congr_ae (hv.mono fun x hx => by simp only [hx])
  have d : ‖formInclusion U v‖^2 = ∫ x, f x^2 ∂domainMeasure U := by
    rw [domainL2_norm_sq]
    exact integral_congr_ae (hv.mono fun x hx => by simp only [hx])
  have p := b.high_modes M s high v
  simp only [m,d] at p
  refine p.trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact Finset.sum_congr rfl fun k _ => congrArg (fun z : ℝ => z^2) (hx k)

theorem band (M : ℝ) : ∃ s : Finset b.ι, ∀ i, i ∈ s ↔ b.μ i ≤ M :=
  ⟨(b.finite M).toFinset,fun _ => Set.Finite.mem_toFinset _⟩

end SpatialRDAttractor.Entry.NeumannBasis

