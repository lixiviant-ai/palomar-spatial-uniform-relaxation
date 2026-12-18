module

public import SpatialRelaxation.Network
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace SpatialRDAttractor.Network

/-- A single finite family of conservation laws detects compatibility for all
pairs of means. This lets us intersect the regular time sets for their entropy
tilts without taking an uncountable intersection. -/
theorem invariantBasis {S I : Type*} [Fintype S] (N : Network S I) :
    ∃ B : Finset (S → ℝ), (∀ w ∈ B, N.Invariant w) ∧ ∀ u v : S → ℝ,
      (∀ w ∈ B, (∑ i, w i * u i) = ∑ i, w i * v i) → N.SameClass u v := by
  obtain ⟨B, sub, _, span, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ {w | N.Invariant w}
  refine ⟨B, fun w hw => sub hw, ?_⟩
  intro u v h w hw
  have mem : w ∈ Submodule.span ℝ (B : Set (S → ℝ)) := by
    rw [span]
    exact Submodule.subset_span hw
  clear hw
  induction mem using Submodule.span_induction with
  | mem x hx =>
    simp only [mul_sub, Finset.sum_sub_distrib, h x hx, sub_self]
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ihx, ihy, add_zero]
  | smul a x _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih, mul_zero]

end SpatialRDAttractor.Network
