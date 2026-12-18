module

public import SpatialRelaxation.EulerGridNode
public import SpatialRelaxation.EulerGrid

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- The squared norm of a step function on a complete mesh is exactly
the weighted sum of the nodal squared norms. One spatial null set suffices
for all representatives because the node family is countable. -/
theorem euler_sample_lift {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {τ T : ℝ}
    (tp : 0 < τ) (m : ℕ) (mt : (m:ℝ)*τ = T)
    {w : ℕ → (Fin n → ℝ) → ℝ} (mw : ∀ j, MemLp (w j) 2 (domainMeasure U)) :
    MemLp (fun z => w ⌊z.1/τ⌋₊ z.2) 2 (cylMeasure U T) ∧
    (∫ z, (w ⌊z.1/τ⌋₊ z.2)^2 ∂cylMeasure U T) =
      τ*∑ j ∈ Finset.range m, ∫ x, (w j x)^2 ∂domainMeasure U := by
  let r := fun j => (mw j).toLp (w j)
  have rep : Measurable (fun z : ℝ × (Fin n → ℝ) => r ⌊z.1/τ⌋₊ z.2) := by
    have mr : Measurable (fun z : (Fin n → ℝ) × ℕ => r z.2 z.1) :=
      measurable_from_prod_countable_left fun j => (Lp.stronglyMeasurable (r j)).measurable
    exact mr.comp (measurable_snd.prodMk (Nat.floor_mono.measurable.comp (measurable_fst.div_const τ)))
  have eq : ∀ᵐ z ∂cylMeasure U T, ∀ j, r j z.2 = w j z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun j => (mw j).coeFn_toLp)
  let f := fun z : ℝ × (Fin n → ℝ) => w ⌊z.1/τ⌋₊ z.2
  have h : AEStronglyMeasurable f (cylMeasure U T) :=
    rep.aestronglyMeasurable.congr (eq.mono fun z hz => hz ⌊z.1/τ⌋₊)
  let a := fun j => ∫ x, (w j x)^2 ∂domainMeasure U
  have i : Integrable (fun z => (f z)^2) (cylMeasure U T) := by
    have ms : AEStronglyMeasurable (fun z => (f z)^2) (cylMeasure U T) := by
      simp only [sq]
      exact h.mul h
    unfold cylMeasure at ms ⊢
    refine (integrable_prod_iff ms).mpr ⟨ae_of_all _ fun t => (mw ⌊t/τ⌋₊).integrable_sq,?_⟩
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [← mt]
    exact euler_grid_int tp a m
  refine ⟨(memLp_two_iff_integrable_sq h).mpr i,?_⟩
  change (∫ z, (f z)^2 ∂cylMeasure U T) = _
  unfold cylMeasure at i ⊢
  rw [integral_prod _ i,← mt]
  exact euler_grid tp a m

end SpatialRDAttractor.Entry
