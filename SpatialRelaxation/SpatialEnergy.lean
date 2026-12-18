module

public import SpatialRelaxation.Conservation
public import SpatialRelaxation.SobolevZero

/-! Energy and compatibility on one set of regular endpoints, including the initial trace. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {q : S → ℝ}
    {U : Set (Fin n → ℝ)} {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {lo hi : ℝ}

theorem cylinderZero (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (mu : Measurable (Function.uncurry u))
    (mp : Measurable (Function.uncurry p))
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p)
    (T : ℝ) (_ht : 0 < T) :
    ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (domainMeasure U),
      ∀ k i, u z.1 z.2 i = 0 → p z.1 z.2 k i = 0 := by
  let _ := domainProbability op bd ne
  have ms : MeasurableSet {z : ℝ × (Fin n → ℝ) |
      ∀ k i, u z.1 z.2 i = 0 → p z.1 z.2 k i = 0} := by
    simp only [imp_iff_not_or,ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun i => ?_
    have a := measurableSet_eq_fun ((measurable_pi_apply i).comp mu) (measurable_const (a := (0:ℝ)))
    have b := measurableSet_eq_fun ((measurable_pi_apply i).comp
      ((measurable_pi_apply k).comp mp)) (measurable_const (a := (0:ℝ)))
    exact a.compl.union b
  apply (Measure.ae_prod_iff_ae_ae ms).mpr
  have g := ae_mono (Measure.restrict_mono (show Ioc 0 T ⊆ Ioi 0 from fun _ hx => hx.1)
    (le_refl (volume : Measure ℝ))) grad
  filter_upwards [g] with t ht
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun i => ?_
  have mv : Measurable (fun x => Real.sqrt (u t x i)) :=
    Real.continuous_sqrt.measurable.comp ((measurable_pi_apply i).comp
      (mu.comp (measurable_const.prodMk measurable_id)))
  filter_upwards [(ht i).zeroSet op bd ne mv k] with x hx
  intro hz
  exact hx (by simp [hz])

/-- Proposition 2.1 for a balanced reference q. No boundedness or strict positivity
of the initial concentrations is required. This implication needs only openness
and boundedness of the domain with the strong Sobolev approximation convention. -/
theorem spatialEnergy (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy q (u₀ x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p) :
    let μ := domainMeasure U
    ∃ R : Set ℝ, 0 ∈ R ∧ (∀ᵐ t : ℝ, 0 ≤ t → t ∈ R) ∧
      (∀ t ∈ R, Integrable (fun x => entropy q (traceAt u₀ u t x)) μ ∧
        (∀ i, Integrable (fun x => traceAt u₀ u t x i) μ) ∧
        N.SameClass (fun i => ∫ x, traceAt u₀ u t x i ∂μ) (fun i => ∫ x, u₀ x i ∂μ)) ∧
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t →
        (∫⁻ x, ENNReal.ofReal (entropy q (traceAt u₀ u t x)) ∂μ) +
        (∫⁻ z, totalLoss N q (u z.1 z.2) (p z.1 z.2) (A z.1 z.2)
          ∂(volume.restrict (Ioc a t)).prod μ) ≤
        ENNReal.ofReal (∫ x, entropy q (traceAt u₀ u a x) ∂μ) := by
  let _ := domainProbability op bd ne
  have zero := cylinderZero op bd ne h.mu h.mp grad
  obtain ⟨Q,q₀,full,integ,budget⟩ := h.entropyInequality hq hh mi ini fin nn zero
  have cons := h.conservation hq hh mi ini fin nn zero
  let μ := domainMeasure U
  let R := {t : ℝ | t ∈ Q ∧ (∀ᵐ x ∂μ, ∀ i, 0 ≤ traceAt u₀ u t x i) ∧
    N.SameClass (fun i => ∫ x, traceAt u₀ u t x i ∂μ) (fun i => ∫ x, u₀ x i ∂μ)}
  have base : 0 ∈ R := by
    refine ⟨q₀,by simpa [traceAt] using ini,?_⟩
    intro w _
    simp [traceAt]
  refine ⟨R,base,?_,?_,fun a ha t ht => budget a ha.1 t ht.1⟩
  · filter_upwards [full,nn,cons] with t ht hn hc tp
    by_cases e : t = 0
    · exact e.symm ▸ base
    exact ⟨ht tp,by simpa [traceAt,e] using hn tp,by simpa [traceAt,e] using hc tp⟩
  intro t ht
  have m : Measurable (traceAt u₀ u t) := by
    unfold traceAt
    split
    · exact mi
    exact h.mu.comp (measurable_const.prodMk measurable_id)
  exact ⟨integ t ht.1,entropy_integrable_coord hq.1 m.aemeasurable ht.2.1 (integ t ht.1),ht.2.2⟩

end SpatialRDAttractor.Entry
