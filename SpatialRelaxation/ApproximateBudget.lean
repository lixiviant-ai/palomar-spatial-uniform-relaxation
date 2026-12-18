module

public import SpatialRelaxation.DiagonalTest
public import SpatialRelaxation.TensorLimitIntegral
public import SpatialRelaxation.EntropyEndpoint

/-! Two nonnegative terms for Fatou's lemma. The rate is signed, so we subtract it
from its integrable upper error before passing to the limit. -/

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
open EntropyCutoff

variable {n : ℕ} {S E X : Type*} [Fintype S] [Fintype E] {q : S → ℝ}
    {N : Network S E} {lo hi : ℝ} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

namespace TestSequence

variable (f : TestSequence N q n lo hi)

/-- Truncated entropy on one slice, with the constant restored. -/
noncomputable def slice (j : ℕ) (z : S → ℝ) := f.g j z + plateau (scale j)

/-- The two error terms in the local estimate. -/
noncomputable def error (j : ℕ) (z : S → ℝ) (p : Fin n → S → ℝ) :=
  (scale j)⁻¹ + if scale j ≤ shiftedH q z (f.ε j) then f.C * ‖p‖^2 else 0

/-- The measurable majorant of the truncated loss used in Fatou's lemma. -/
noncomputable def debit (j : ℕ) (z : S → ℝ) (p : Fin n → S → ℝ)
    (A : S → Fin n → Fin n → ℝ) :=
  f.error j z p - rate N (f.g j) z p A

theorem debit_ge (j : ℕ) {z : S → ℝ} (hz : ∀ i, 0 ≤ z i)
    {A : S → Fin n → Fin n → ℝ} (ha : Elliptic lo hi A) (p : Fin n → S → ℝ) :
    shiftedLoss N q (scale j) (f.ε j) z p A ≤ f.debit j z p A := by
  rw [debit, le_sub_iff_add_le, add_comm]
  exact f.bound j z hz A ha p

theorem slice_eq (j : ℕ) {z : S → ℝ} (hz : ∀ i, 0 ≤ z i) :
    f.slice j z = phi (scale j) (shiftedH q z (f.ε j)) := by
  rw [slice,f.value j z hz,sub_add_cancel]

theorem test_int (j : ℕ) {v : X → S → ℝ} (hv : Measurable v) :
    Integrable (fun x => f.g j (v x)) μ := by
  obtain ⟨C,hC⟩ := (f.compact j).exists_bound_of_continuous (f.smooth j).continuous
  exact (integrable_const C).mono' ((f.smooth j).continuous.measurable.comp hv).aestronglyMeasurable
    (Eventually.of_forall fun x => hC (v x))

theorem slice_limit (hq : ∀ i, 0 < q i) {v : X → S → ℝ} (hv : Measurable v)
    (hz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) (he : Integrable (fun x => entropy q (v x)) μ) :
    Tendsto (fun j => ∫ x, f.slice j (v x) ∂μ) atTop (𝓝 (∫ x, entropy q (v x) ∂μ)) := by
  apply (endpoint_integral hq hv.aemeasurable hz he scale_top f.tendsto_zero
    (Eventually.of_forall f.positive)).congr'
  exact Eventually.of_forall fun j => integral_congr_ae
    (hz.mono fun _ h => (f.slice_eq j h).symm)

variable {v : X → S → ℝ} {p : X → Fin n → S → ℝ} {A : X → S → Fin n → Fin n → ℝ}

theorem error_int (hq : ∀ i, 0 < q i) (hv : Measurable v)
    (hp : Integrable (fun x => ‖p x‖^2) μ) (j : ℕ) :
    Integrable (fun x => f.error j (v x) (p x)) μ := by
  have ms : MeasurableSet {x | scale j ≤ shiftedH q (v x) (f.ε j)} :=
    measurableSet_le measurable_const ((continuous_shiftedH hq _).measurable.comp hv)
  exact (integrable_const _).add ((hp.const_mul f.C).indicator ms)

theorem error_limit (hq : ∀ i, 0 < q i) (hv : Measurable v)
    (hp : Integrable (fun x => ‖p x‖^2) μ) :
    Tendsto (fun j => ∫ x, f.error j (v x) (p x) ∂μ) atTop (𝓝 0) := by
  have e := integral_cutoff_error hq hv hp f.C scale_top f.tendsto_zero
  have c : Tendsto (fun j => (scale j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp scale_top
  have t := (c.const_mul (μ.real univ)).add e
  rw [mul_zero,zero_add] at t
  apply t.congr'
  refine Eventually.of_forall fun j => ?_
  have ms : MeasurableSet {x | scale j ≤ shiftedH q (v x) (f.ε j)} :=
    measurableSet_le measurable_const ((continuous_shiftedH hq _).measurable.comp hv)
  have i : Integrable (fun x => if scale j ≤ shiftedH q (v x) (f.ε j) then
      f.C * ‖p x‖ ^ 2 else 0) μ := (hp.const_mul f.C).indicator ms
  dsimp only
  unfold error
  rw [integral_add (integrable_const _) i,integral_const,smul_eq_mul]


/-- No integrability of the terminal entropy is assumed. -/
theorem budget_limit {w r : X → S → ℝ} {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {z : Y → S → ℝ}
    {P : Y → Fin n → S → ℝ} {D : Y → S → Fin n → Fin n → ℝ}
    (hq : ∀ i, 0 < q i) (hw : Measurable w) (hr : Measurable r)
    (hwn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ w x i) (he : Integrable (fun x => entropy q (w x)) μ)
    (mz : Measurable z) (mp : Measurable P) (ma : Measurable D)
    (ell : ∀ᵐ y ∂ν, Elliptic lo hi (D y)) (en : Integrable (fun y => ‖P y‖^2) ν)
    (id : ∀ j, (∫ x, f.g j (r x) ∂μ) = (∫ x, f.g j (w x) ∂μ) +
      ∫ y, rate N (f.g j) (z y) (P y) (D y) ∂ν) :
    Tendsto (fun j => (∫ x, f.slice j (r x) ∂μ) +
      ∫ y, f.debit j (z y) (P y) (D y) ∂ν) atTop (𝓝 (∫ x, entropy q (w x) ∂μ)) := by
  have t := (f.slice_limit hq hw hwn he).add (f.error_limit hq mz en)
  rw [add_zero] at t
  apply t.congr'
  refine Eventually.of_forall fun j => ?_
  have iv := integrable_rate N mz mp ma ell en (f.smooth j)
    (HasCompactSupport.fderiv ℝ (f.compact j))
  dsimp only
  unfold slice debit
  rw [integral_add (f.test_int j hw) (integrable_const _),
    integral_add (f.test_int j hr) (integrable_const _), integral_sub (f.error_int hq mz en j) iv,
    id j]
  ring

end TestSequence
end SpatialRDAttractor.Entry
