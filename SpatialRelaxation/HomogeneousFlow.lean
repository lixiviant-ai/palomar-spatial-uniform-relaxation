module

public import SpatialRelaxation.HomogeneousDiagonal
public import SpatialRelaxation.HomogeneousWeak

@[expose] public section

open MeasureTheory Set

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo hi B : ℝ} {u : ℝ → S → ℝ}

/-- A nonnegative mass-action orbit is an admitted solution with spatially
constant concentrations, scalar diffusion and zero transport. -/
theorem homogeneous_admitted (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (hl : 0 < lo) (lh : lo ≤ hi)
    (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi) (ct : Continuous u)
    (nn : ∀ t ≥ (0:ℝ), ∀ i, 0 ≤ u t i)
    (ode : ∀ t ≥ (0:ℝ), HasDerivAt u (N.field (u t)) t)
    (bound : entropy q (u 0) ≤ B) (cls : N.SameClass (u 0) q) :
    (homogeneousFlow d u).Admitted U N q lo hi B := by
  let _ := domainProbability op bd conn.nonempty
  exact homogeneous_admitted_of_weak op bd conn hl lh hd ct nn bound cls
    (homogeneous_weak ct ode _)

end SpatialRDAttractor.Entry

