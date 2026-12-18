module

public import SpatialRelaxation.ApproximateBudget
public import SpatialRelaxation.DissipationLimit
public import SpatialRelaxation.FatouPair

/-! Removing the cutoff at arbitrary regular endpoints by joint Fatou comparison. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SpatialRDAttractor.Entry
open EntropyCutoff

variable {n : ℕ} {S E X Y : Type*} [Fintype S] [Fintype E] {q : S → ℝ}
    {N : Network S E} {lo hi : ℝ} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]

/-- Pointwise dissipation, including the infinite values of the closed-cone
reaction cost. The square-root gradient gives the factor four. -/
noncomputable def totalLoss (N : Network S E) (q z : S → ℝ)
    (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) : ℝ≥0∞ :=
  N.extendedDissipation q z +
    ENNReal.ofReal (4 * ∑ k, ∑ i, p k i * diffusion A p k i)

namespace TestSequence
variable (f : TestSequence N q n lo hi)

theorem loss_liminf (hq : ∀ i, 0 < q i) {z : S → ℝ} (hz : ∀ i, 0 ≤ z i)
    {A : S → Fin n → Fin n → ℝ} (ha : Elliptic lo hi A) (p : Fin n → S → ℝ)
    (zero : ∀ k i, z i = 0 → p k i = 0) :
    totalLoss N q z p A ≤ liminf (fun j => ENNReal.ofReal (f.debit j z p A)) atTop := by
  have h₁ := N.shiftedDissipation_liminf hq hz f.positive scale_top f.tendsto_zero
  have h₂ := ENNReal.tendsto_ofReal
    (tendsto_slope_gradient hq hz A p zero scale_top f.tendsto_zero)
  refine (add_le_add h₁ h₂.liminf_eq.symm.le).trans ((ennreal_liminf_add _ _ _).trans ?_)
  refine liminf_le_liminf ?_
  refine Eventually.of_forall fun j => ?_
  have hp (i : S) : 0 < z i + f.ε j := add_pos_of_nonneg_of_pos (hz i) (f.positive j)
  have hr := (N.defectNonneg hq _).trans (N.defectBound hq hp)
  have hs := (slope_range (scale j) (shiftedH q z (f.ε j))).1
  have hg := ha.shiftedGradient_nonneg hz (f.positive j) p
  rw [← ENNReal.ofReal_add (mul_nonneg hs hr) (mul_nonneg hs hg), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (f.debit_ge j hz ha p)

/-- The terminal integral is a nonnegative Lebesgue integral, so the
inequality proves its finiteness rather than presupposing it. -/
theorem entropy_budget {w r : X → S → ℝ}
    {z : Y → S → ℝ} {P : Y → Fin n → S → ℝ} {D : Y → S → Fin n → Fin n → ℝ}
    (hq : ∀ i, 0 < q i) (hw : Measurable w) (hr : Measurable r)
    (hwn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ w x i) (hrn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ r x i)
    (he : Integrable (fun x => entropy q (w x)) μ)
    (mz : Measurable z) (mp : Measurable P) (ma : Measurable D)
    (ell : ∀ᵐ y ∂ν, Elliptic lo hi (D y)) (en : Integrable (fun y => ‖P y‖^2) ν)
    (nn : ∀ᵐ y ∂ν, ∀ i, 0 ≤ z y i)
    (zero : ∀ᵐ y ∂ν, ∀ k i, z y i = 0 → P y k i = 0)
    (id : ∀ j, (∫ x, f.g j (r x) ∂μ) = (∫ x, f.g j (w x) ∂μ) +
      ∫ y, rate N (f.g j) (z y) (P y) (D y) ∂ν) :
    (∫⁻ x, ENNReal.ofReal (entropy q (r x)) ∂μ) +
      (∫⁻ y, totalLoss N q (z y) (P y) (D y) ∂ν) ≤
      ENNReal.ofReal (∫ x, entropy q (w x) ∂μ) := by
  refine fatouPair (f := fun j x => f.slice j (r x))
    (g := fun j y => f.debit j (z y) (P y) (D y)) ?_ ?_ ?_ ?_ ?_ ?_
    (f.budget_limit hq hw hr hwn he mz mp ma ell en id)
  · exact fun j => (f.test_int j hr).add (integrable_const _)
  · exact fun j => (f.error_int hq mz en j).sub (integrable_rate N mz mp ma ell en
      (f.smooth j) (HasCompactSupport.fderiv ℝ (f.compact j)))
  · intro j
    filter_upwards [hrn] with x hx
    rw [f.slice_eq j hx]
    exact (phi_bounds (scale_pos j) (show 0 ≤ shiftedH q (r x) (f.ε j) from
      Finset.sum_nonneg fun i _ => rel_nonneg (add_nonneg (hx i) (f.positive j).le) (hq i))).1
  · intro j
    filter_upwards [nn,ell] with y hy ha
    exact (shiftedLoss_nonneg hq hy (f.positive j) ha (P y)).trans (f.debit_ge j hy ha _)
  · filter_upwards [hrn] with x hx
    have a := endpoint_tendsto hq hx scale_top f.tendsto_zero (Eventually.of_forall f.positive)
    have b : Tendsto (fun j => f.slice j (r x)) atTop (𝓝 (entropy q (r x))) :=
      a.congr' (Eventually.of_forall fun j => (f.slice_eq j hx).symm)
    exact (ENNReal.tendsto_ofReal b).liminf_eq.symm.le
  · filter_upwards [nn,ell,zero] with y hy ha hv
    exact f.loss_liminf hq hy ha (P y) hv

end TestSequence
end SpatialRDAttractor.Entry
