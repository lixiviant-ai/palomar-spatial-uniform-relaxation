module

public import SpatialRelaxation.EulerGraph
public import SpatialRelaxation.EulerWeak
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

/-- Weak convergence of the entire cylindrical jet yields convergence
against arbitrary scalar tests in each component along the same indices. -/
theorem euler_jet_weak {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {T : ℝ}
    (v : ℕ → CylJet U T) {R : ℝ} (bd : ∀ j, ‖v j‖ ≤ R) :
    ∃ (w : CylJet U T) (σ : ℕ → ℕ), ‖w‖ ≤ R ∧ StrictMono σ ∧
      (∀ x : CylJet U T, Tendsto (fun j => inner ℝ (v (σ j)) x) atTop (𝓝 (inner ℝ w x))) ∧
      ∀ (i : Option (Fin n)) (x : Lp ℝ 2 (cylMeasure U T)),
        Tendsto (fun j => inner ℝ (v (σ j) i) x) atTop (𝓝 (inner ℝ (w i) x)) := by
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨w,σ,hw,hσ,lim⟩ := euler_weak v bd
  refine ⟨w,σ,hw,hσ,lim,?_⟩
  intro i x
  let y : CylJet U T := WithLp.toLp 2 (fun k => if k = i then x else 0)
  have eq (z : CylJet U T) : inner ℝ z y = inner ℝ (z i) x := by
    rw [PiLp.inner_apply,Finset.sum_eq_single i]
    · simp [y]
    · intro k _ hk
      simp [y,hk]
    simp
  simpa only [eq] using lim y

end SpatialRDAttractor.Entry
