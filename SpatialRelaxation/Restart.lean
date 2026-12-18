module

public import SpatialRelaxation.Average

/-! Countable simultaneous testing and regular restarts of (2.3). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]

/-- Local data used in the spatial average identity. The remaining Sobolev,
drift and domain requirements of the paper are unnecessary for this step. -/
structure AverageData (μ : Measure (Fin n → ℝ)) (N : Network S E)
    (A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (u₀ : (Fin n → ℝ) → S → ℝ) (u : ℝ → (Fin n → ℝ) → S → ℝ)
    (p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ) (lo hi : ℝ) : Prop where
  weak : WeakIdentity μ N A b u₀ u p
  bounded : ∃ U, Bornology.IsBounded U ∧ ∀ᵐ x ∂μ, x ∈ U
  mu : Measurable (Function.uncurry u)
  mp : Measurable (Function.uncurry p)
  ma : Measurable (Function.uncurry A)
  ell : ∀ T : ℝ, 0 < T → ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, Elliptic lo hi (A z.1 z.2)
  energy : ∀ T : ℝ, 0 < T → Integrable (fun z : ℝ × (Fin n → ℝ) => ‖p z.1 z.2‖^2)
    ((volume.restrict (Ioc 0 T)).prod μ)

/-- Prescribed initial trace, even when the measurable representative at zero differs. -/
noncomputable def traceAt {X : Type*} (u₀ : X) (u : ℝ → X) (t : ℝ) :=
  if t = 0 then u₀ else u t

variable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {lo hi : ℝ}

/-- A common full-measure set of nonnegative endpoints, including zero.
Both times can be chosen after the set is fixed, for every test in the family. -/
theorem AverageData.restart (h : AverageData μ N A b u₀ u p lo hi)
    {J : Type*} [Countable J] (φ : J → (S → ℝ) → ℝ)
    (sm : ∀ j, ContDiff ℝ ∞ (φ j)) (kg : ∀ j, HasCompactSupport (φ j)) :
    ∃ R : Set ℝ, 0 ∈ R ∧ (∀ᵐ t : ℝ, 0 ≤ t → t ∈ R) ∧
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t → ∀ j,
        (∫ x, φ j (traceAt u₀ u t x) ∂μ) =
          (∫ x, φ j (traceAt u₀ u a x) ∂μ) +
          ∫ z, rate N (φ j) (u z.1 z.2) (p z.1 z.2) (A z.1 z.2)
            ∂(volume.restrict (Ioc a t)).prod μ := by
  obtain ⟨U,bd,supp⟩ := h.bounded
  let V := fun j (z : ℝ × (Fin n → ℝ)) => rate N (φ j) (u z.1 z.2) (p z.1 z.2) (A z.1 z.2)
  let W := fun j s => ∫ x, V j (s,x) ∂μ
  let F := fun j t => ∫ x, φ j (traceAt u₀ u t x) ∂μ
  let R := {t : ℝ | 0 ≤ t ∧ ∀ j, F j t = F j 0 + ∫ s in (0:ℝ)..t, W j s}
  refine ⟨R, ⟨le_rfl, fun j => by simp⟩, ?_, ?_⟩
  · have e := ae_all_iff.mpr fun j =>
      (h.weak.endpoints bd supp h.mu h.mp h.ma h.ell h.energy (sm j) (kg j)).2
    filter_upwards [e] with t ht tp
    refine ⟨tp,fun j => ?_⟩
    by_cases z : t = 0
    · simp [z]
    simpa [F,traceAt,z,W,V] using ht j tp
  intro a ha t ht hat j
  change F j t = F j a + ∫ z, V j z ∂(volume.restrict (Ioc a t)).prod μ
  have tp := lt_add_one t
  have hp : 0 < t+1 := ht.1.trans_lt tp
  have vi : Integrable (V j) ((volume.restrict (Ioc 0 (t+1))).prod μ) :=
    integrable_rate N h.mu h.mp h.ma (h.ell _ hp) (h.energy _ hp)
      (sm j) (HasCompactSupport.fderiv ℝ (kg j))
  have sub : Ioc a t ⊆ Ioc 0 (t+1) := Ioc_subset_Ioc ha.1 tp.le
  have vi' : Integrable (V j) ((volume.restrict (Ioc a t)).prod μ) :=
    vi.mono_measure (Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl)
  have i₁ : IntervalIntegrable (W j) volume 0 a := by
    rw [intervalIntegrable_iff, uIoc_of_le ha.1]
    exact vi.integral_prod_left.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl (hat.trans tp.le)) le_rfl)
  have i₂ : IntervalIntegrable (W j) volume a t := by
    rw [intervalIntegrable_iff, uIoc_of_le hat]
    exact vi'.integral_prod_left
  rw [integral_prod _ vi', ht.2 j, ha.2 j, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, intervalIntegral.integral_of_le hat]
end SpatialRDAttractor.Entry
