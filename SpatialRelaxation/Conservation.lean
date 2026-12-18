module

public import SpatialRelaxation.TiltPrinciple
public import SpatialRelaxation.TiltIntegral
public import SpatialRelaxation.InvariantBasis

/-! Conservation of every linear invariant without a positive conservation law.
The test family uses integer multiples of a finite basis of invariant vectors.
This bypasses direct testing by unbounded concentrations. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {q : S → ℝ}
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {lo hi : ℝ}

/-- For each fixed invariant, integer tilts leave the complex balance equations
unchanged up to a common rescaling at each complex. The difference of two
entropy integrals is affine in the tilt, so its sign forces constant moment. -/
theorem AverageData.moment (h : AverageData μ N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy q (u₀ x)) μ)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ u t x i)
    (zero : ∀ T : ℝ, 0 < T → ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ,
      ∀ k i, u z.1 z.2 i = 0 → p z.1 z.2 k i = 0)
    {w : S → ℝ} (hw : N.Invariant w) :
    ∀ᵐ t, 0 ≤ t →
      (∑ i, w i * (∫ x, u t x i ∂μ)) = ∑ i, w i * (∫ x, u₀ x i ∂μ) := by
  let v := fun (j : ℤ) (i : S) => (j : ℝ) * w i
  have inv (j : ℤ) : N.Invariant (v j) := by
    intro e
    unfold v
    simp only [mul_assoc, ← Finset.mul_sum, hw e, mul_zero]
  have allj := ae_all_iff.mpr fun j => h.entropyDecrease (N.tiltBalanced hq (inv j)) hh mi ini
    (tilt_integrable hq.1 mi.aemeasurable ini fin (v j)) nn zero
  filter_upwards [allj, nn, h.entropyDecrease hq hh mi ini fin nn zero] with t ht hn he tp
  apply moment_rigidity (a := ∫ x, entropy q (u t x) ∂μ) (b := ∫ x, entropy q (u₀ x) ∂μ)
  intro j
  have mt : Measurable (u t) := h.mu.comp (measurable_const.prodMk measurable_id)
  have d := (ht j tp).2
  rw [tilt_integral hq.1 mt.aemeasurable (hn tp) (he tp).1 (v j),
    tilt_integral hq.1 mi.aemeasurable ini fin (v j), add_le_add_iff_right] at d
  simpa only [v,mul_assoc,← Finset.mul_sum] using d

/-- The means remain in the initial class on one set of full measure,
simultaneously for all real linear invariants. -/
theorem AverageData.conservation (h : AverageData μ N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy q (u₀ x)) μ)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ u t x i)
    (zero : ∀ T : ℝ, 0 < T → ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ,
      ∀ k i, u z.1 z.2 i = 0 → p z.1 z.2 k i = 0) :
    ∀ᵐ t, 0 ≤ t → N.SameClass (fun i => ∫ x, u t x i ∂μ) (fun i => ∫ x, u₀ x i ∂μ) := by
  obtain ⟨B,hB,reduce⟩ := N.invariantBasis
  have hv := ae_all_iff.mpr fun w : B => h.moment hq hh mi ini fin nn zero (hB w w.property)
  filter_upwards [hv] with t ht tp
  exact reduce _ _ fun w hw => ht ⟨w,hw⟩ tp

end SpatialRDAttractor.Entry
