module

public import SpatialRelaxation.EulerTestsAE

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

theorem euler_measurable_limit {X : Type*} [MeasurableSpace X] {S : Type*} [Fintype S]
    (u : ℕ → X → S → ℝ) (mu : ∀ j, Measurable (u j)) :
    ∃ v : X → S → ℝ, Measurable v ∧ (∀ x i, 0 ≤ v x i) ∧
      ∀ x, (∀ j i, 0 ≤ u j x i) → (∃ y, Tendsto (fun j => u j x) atTop (𝓝 y)) →
        Tendsto (fun j => u j x) atTop (𝓝 (v x)) := by
  let g := fun i (j : ℕ) (x : X) => ENNReal.ofReal (u j x i)
  have mg (i j) : Measurable (g i j) :=
    ((measurable_pi_apply i).comp (mu j)).ennreal_ofReal
  let v := fun x i => (liminf (fun j => g i j x) atTop).toReal
  have mv : Measurable v := Measurable.of_eval fun i =>
    (Measurable.liminf (mg i)).ennreal_toReal
  refine ⟨v,mv,fun _ _ => ENNReal.toReal_nonneg,?_⟩
  rintro x nn ⟨y,hy⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_pi_nhds.mp hy i
  have p : 0 ≤ y i := ge_of_tendsto h (Eventually.of_forall fun j => nn j i)
  have t : Tendsto (fun j => g i j x) atTop (𝓝 (ENNReal.ofReal (y i))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp h
  unfold v
  rw [t.liminf_eq,ENNReal.toReal_ofReal p]
  exact h

end SpatialRDAttractor.Entry
