module

public import SpatialRelaxation.EulerGraph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {T : ℝ}

/-- Strong convergence controls the value coordinate independently of
the uniform bounds on the derivative coordinates. -/
theorem euler_jet_bound (v : ℕ → CylJet U T) {B : ℝ} (bd : ∀ j i, ‖v j (some i)‖^2 ≤ B)
    {f : Lp ℝ 2 (cylMeasure U T)} (lim : Tendsto (fun j => v j none) atTop (𝓝 f)) :
    ∃ R : ℝ, ∀ j, ‖v j‖ ≤ R := by
  obtain ⟨A,ha⟩ := (lim.norm.pow 2).bddAbove_range
  refine ⟨Real.sqrt (∑ _i : Option (Fin n), max A B),?_⟩
  intro j
  apply Real.le_sqrt_of_sq_le
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | none => exact (ha (Set.mem_range_self j)).trans (le_max_left A B)
  | some i => exact (bd j i).trans (le_max_right A B)

/-- Identify the value of a weak jet limit by uniqueness of scalar limits. -/
theorem euler_jet_unique (v : ℕ → CylJet U T) (w : CylJet U T)
    {f : Lp ℝ 2 (cylMeasure U T)} (lim : Tendsto (fun j => v j none) atTop (𝓝 f))
    (weak : ∀ x : Lp ℝ 2 (cylMeasure U T),
      Tendsto (fun j => inner ℝ (v j none) x) atTop (𝓝 (inner ℝ (w none) x))) :
    w none = f := by
  exact ext_inner_right ℝ fun x => tendsto_nhds_unique (weak x) (lim.inner tendsto_const_nhds)

end SpatialRDAttractor.Entry
