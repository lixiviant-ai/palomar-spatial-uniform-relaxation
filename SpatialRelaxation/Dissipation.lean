module

public import SpatialRelaxation.Equilibrium
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-! A variational representation of the extended edge entropy. The formula
is a supremum of continuous functions, so the boundary cases are included
in the lower semicontinuity argument without any logarithm at zero. -/

@[expose] public section

open Real Filter Topology
open scoped ENNReal

namespace SpatialRDAttractor

/-- Extended relative entropy of a directed edge. On nonnegative inputs
the value is b at zero source and infinity at a positive source with zero target. -/
noncomputable def extendedCost (a b : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, ENNReal.ofReal (a * t - b * (exp t - 1))

theorem extendedCost_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    extendedCost a b = ENNReal.ofReal (directedCost a b) := by
  apply le_antisymm
  · apply iSup_le
    intro t
    apply ENNReal.ofReal_le_ofReal
    have h := Real.add_one_le_exp (t - log (a/b))
    rw [exp_sub, exp_log (div_pos ha hb)] at h
    have h' := (le_div_iff₀ (div_pos ha hb)).mp h
    rw [← mul_div_assoc, div_le_iff₀ hb] at h'
    unfold directedCost
    linarith only [h']
  · refine le_iSup_of_le (log (a/b)) ?_
    rw [exp_log (div_pos ha hb), mul_sub b, mul_div_cancel₀ _ hb.ne']
    unfold directedCost
    exact le_of_eq (by congr 1; ring)

theorem extendedCost_zero_source {b : ℝ} (hb : 0 ≤ b) :
    extendedCost 0 b = ENNReal.ofReal b := by
  apply le_antisymm
  · apply iSup_le
    intro t
    apply ENNReal.ofReal_le_ofReal
    linarith only [mul_nonneg hb (exp_pos t).le]
  · have ht : Tendsto (fun t : ℝ => 0 * t - b * (exp t - 1)) atBot (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := (0:ℝ))).sub
        ((tendsto_const_nhds (x := b)).mul (tendsto_exp_atBot.sub_const 1))
    apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
    exact Eventually.of_forall fun t => le_iSup (fun s : ℝ =>
      ENNReal.ofReal (0 * s - b * (exp s - 1))) t

theorem extendedCost_zero_target {a : ℝ} (ha : 0 < a) :
    extendedCost a 0 = ⊤ := by
  apply top_unique
  apply le_of_tendsto ENNReal.tendsto_ofReal_atTop
  apply Eventually.of_forall
  intro t
  refine le_iSup_of_le (t/a) ?_
  simp [mul_div_cancel₀ _ ha.ne']

namespace Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

/-- Reaction part of the entropy dissipation on the closed cone. -/
noncomputable def extendedDissipation (q z : S → ℝ) : ℝ≥0∞ :=
  ∑ e, ENNReal.ofReal (N.flux q e) *
    extendedCost (monomial (z/q) (N.src e)) (monomial (z/q) (N.dst e))

theorem extendedDissipation_pos {q z : S → ℝ} (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 < z i) :
    N.extendedDissipation q z = ENNReal.ofReal (N.dissipation z q) := by
  have hp (a : S → ℕ) : 0 < monomial (z/q) a :=
    monomialPos (fun i => div_pos (hz i) (hq i)) _
  unfold extendedDissipation dissipation
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro e _
    rw [extendedCost_pos (hp _) (hp _), ENNReal.ofReal_mul (N.fluxPos hq e).le]
  · intro e _
    exact mul_nonneg (N.fluxPos hq e).le
      ((sq_nonneg _).trans (rootEntropy (hp _) (hp _)))

theorem extendedDissipation_lsc {q : S → ℝ} (hq : ∀ i, 0 < q i) :
    LowerSemicontinuous (N.extendedDissipation q) := by
  unfold extendedDissipation extendedCost
  apply lowerSemicontinuous_sum
  intro e _
  simp only [ENNReal.mul_iSup, ← ENNReal.ofReal_mul (N.fluxPos hq e).le]
  apply lowerSemicontinuous_iSup
  intro t
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  unfold monomial
  simp only [Pi.div_apply]
  fun_prop

/-- Lower bound for the reaction term in Fatou's lemma. This works
for any positive approximants, not just a uniform additive shift. -/
theorem extendedDissipation_liminf {q z : S → ℝ} (hq : ∀ i, 0 < q i)
    {α : Type*} {l : Filter α} {u : α → S → ℝ}
    (hpos : ∀ j i, 0 < u j i) (hu : Tendsto u l (𝓝 z)) :
    N.extendedDissipation q z ≤ liminf (fun j => ENNReal.ofReal (N.dissipation (u j) q)) l := by
  have h := (N.extendedDissipation_lsc hq).le_liminf z
  have h' : (fun j => ENNReal.ofReal (N.dissipation (u j) q)) =
      N.extendedDissipation q ∘ u := by
    funext j
    exact (N.extendedDissipation_pos hq (hpos j)).symm
  rw [h']
  exact h.trans hu.liminf_le_liminf_comp

end Network
end SpatialRDAttractor

