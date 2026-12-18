module

public import SpatialRelaxation.BudgetLimit

/-! Regular-time entropy inequality for the renormalized equation.
The square-root gradient level-set property is isolated as a spatial input. -/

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

/-- Nonnegative initial data with finite entropy need not be bounded.
A common set of regular endpoints works for all restart intervals. -/
theorem AverageData.entropyInequality (h : AverageData μ N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy q (u₀ x)) μ)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ u t x i)
    (zero : ∀ T : ℝ, 0 < T → ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ,
      ∀ k i, u z.1 z.2 i = 0 → p z.1 z.2 k i = 0) :
    ∃ R : Set ℝ, 0 ∈ R ∧ (∀ᵐ t : ℝ, 0 ≤ t → t ∈ R) ∧
      (∀ t ∈ R, Integrable (fun x => entropy q (traceAt u₀ u t x)) μ) ∧
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t →
        (∫⁻ x, ENNReal.ofReal (entropy q (traceAt u₀ u t x)) ∂μ) +
        (∫⁻ z, totalLoss N q (u z.1 z.2) (p z.1 z.2) (A z.1 z.2)
          ∂(volume.restrict (Ioc a t)).prod μ) ≤
        ENNReal.ofReal (∫ x, entropy q (traceAt u₀ u a x) ∂μ) := by
  obtain ⟨f⟩ := testSequence_exists (n := n) (lo := lo) hq hh
  obtain ⟨Q,h₀,hQ,restart⟩ := h.restart f.g f.smooth f.compact
  let R := {t : ℝ | t ∈ Q ∧ 0 ≤ t ∧ ∀ᵐ x ∂μ, ∀ i, 0 ≤ traceAt u₀ u t x i}
  have r₀ : 0 ∈ R := ⟨h₀,le_rfl,by simpa [traceAt] using ini⟩
  have full : ∀ᵐ t : ℝ, 0 ≤ t → t ∈ R := by
    filter_upwards [hQ,nn] with t ht hn tp
    by_cases e : t = 0
    · exact e.symm ▸ r₀
    exact ⟨ht tp,tp,by simpa [traceAt,e] using hn tp⟩
  have meas (t : ℝ) : Measurable (traceAt u₀ u t) := by
    unfold traceAt
    split
    · exact mi
    exact h.mu.comp (measurable_const.prodMk measurable_id)
  have bound (a : ℝ) (ha : a ∈ R) (t : ℝ) (ht : t ∈ R) (hat : a ≤ t)
      (ia : Integrable (fun x => entropy q (traceAt u₀ u a x)) μ) :
      (∫⁻ x, ENNReal.ofReal (entropy q (traceAt u₀ u t x)) ∂μ) +
        (∫⁻ z, totalLoss N q (u z.1 z.2) (p z.1 z.2) (A z.1 z.2)
          ∂(volume.restrict (Ioc a t)).prod μ) ≤
        ENNReal.ofReal (∫ x, entropy q (traceAt u₀ u a x) ∂μ) := by
    have hp : 0 < t+1 := ht.2.1.trans_lt (lt_add_one _)
    have sub : (volume.restrict (Ioc a t)).prod μ ≤
        (volume.restrict (Ioc 0 (t+1))).prod μ :=
      Measure.prod_mono (Measure.restrict_mono
        (Ioc_subset_Ioc ha.2.1 (lt_add_one t).le) le_rfl) le_rfl
    refine f.entropy_budget hq.1 (meas a) (meas t) ha.2.2 ht.2.2 ia h.mu h.mp h.ma
      (ae_mono sub (h.ell _ hp)) ((h.energy _ hp).mono_measure sub) ?_
      (ae_mono sub (zero _ hp)) (restart a ha.1 t ht.1 hat)
    have s : MeasurableSet {z : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ u z.1 z.2 i} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const ((measurable_pi_apply i).comp h.mu)
    apply (Measure.ae_prod_iff_ae_ae s).mpr
    filter_upwards [ae_restrict_of_ae nn,ae_restrict_mem measurableSet_Ioc] with r hr m
    exact hr (ha.2.1.trans m.1.le)
  have allInt (t : ℝ) (ht : t ∈ R) :
      Integrable (fun x => entropy q (traceAt u₀ u t x)) μ := by
    have bnd := bound 0 r₀ t ht ht.2.1 (by simpa [traceAt] using fin)
    have pos : 0 ≤ᵐ[μ] fun x => entropy q (traceAt u₀ u t x) :=
      ht.2.2.mono fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
    exact ⟨((continuous_entropy hq.1).measurable.comp (meas t)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal pos).mpr
        ((le_self_add.trans bnd).trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨R,r₀,full,allInt,fun a ha t ht hat => bound a ha t ht hat (allInt a ha)⟩

end SpatialRDAttractor.Entry
