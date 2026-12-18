module

public import SpatialRelaxation.PresenceBudget
public import SpatialRelaxation.PresenceGradLimit

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

variable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}

/-- Time monotonicity, absence of production at zeros, and vanishing
spatial gradients for a common family on every regular interval. -/
theorem AverageData.presenceRestart (h : AverageData μ N A b u₀ u p lo hi)
    (w : PresenceFamily N n hi i) (hlo : 0 < lo)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂μ, ∀ k, 0 ≤ u₀ x k)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ k, 0 ≤ u t x k) :
    ∃ R : Set ℝ, 0 ∈ R ∧ (∀ᵐ t : ℝ, 0 ≤ t → t ∈ R) ∧
    ∀ a ∈ R, ∀ t ∈ R, a ≤ t →
      let ν := (volume.restrict (Ioc a t)).prod μ
      presenceMean μ (traceAt u₀ u a) i ≤ presenceMean μ (traceAt u₀ u t) i ∧
      (∀ᵐ y ∂ν, u y.1 y.2 i = 0 → N.production (u y.1 y.2) i = 0) ∧
      ∃ g : ℕ → ℝ × (Fin n → ℝ) → ℝ, (∀ j, Integrable (g j) ν) ∧
        (∀ j, ∀ᵐ y ∂ν, 0 ≤ g j y) ∧
        (∀ j, ∀ᵐ y ∂ν, shellFirst (w.f j) (u y.1 y.2)
          (gradient (u y.1 y.2) (p y.1 y.2)) ≤ g j y) ∧
        Tendsto (fun j => ∫ y, g j y ∂ν) atTop (𝓝 0) ∧
        ∃ s : ℕ → ℕ, StrictMono s ∧ Summable (fun j => ∫ y, g (s j) y ∂ν) := by
  obtain ⟨Q,h₀,hQ,restart⟩ := h.restart w.g w.sg w.kg
  let R := {t : ℝ | t ∈ Q ∧ 0 ≤ t ∧ ∀ᵐ x ∂μ, ∀ k, 0 ≤ traceAt u₀ u t x k}
  have base : 0 ∈ R := ⟨h₀,le_rfl,by simpa [traceAt] using ini⟩
  refine ⟨R,base,?_,?_⟩
  · filter_upwards [hQ,nn] with t ht hn tp
    by_cases e : t = 0
    · exact e.symm ▸ base
    exact ⟨ht tp,tp,by simpa [traceAt,e] using hn tp⟩
  intro a ha t ht hat
  have meas (r : ℝ) : Measurable (traceAt u₀ u r) := by
    unfold traceAt
    split
    · exact mi
    exact h.mu.comp (measurable_const.prodMk measurable_id)
  let ν := (volume.restrict (Ioc a t)).prod μ
  have hp : 0 < t+1 := ht.2.1.trans_lt (lt_add_one _)
  have sub : ν ≤ (volume.restrict (Ioc 0 (t+1))).prod μ :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc ha.2.1 (lt_add_one t).le) le_rfl) le_rfl
  have nz : ∀ᵐ y ∂ν, ∀ k, 0 ≤ u y.1 y.2 k := by
    have s : MeasurableSet {z : ℝ × (Fin n → ℝ) | ∀ k, 0 ≤ u z.1 z.2 k} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun k =>
        measurableSet_le measurable_const ((measurable_pi_apply k).comp h.mu)
    apply (Measure.ae_prod_iff_ae_ae s).mpr
    filter_upwards [ae_restrict_of_ae nn,ae_restrict_mem measurableSet_Ioc] with r hr m
    exact hr (ha.2.1.trans m.1.le)
  have ell := ae_mono sub (h.ell _ hp)
  have en := (h.energy _ hp).mono_measure sub
  obtain ⟨gain,absent,integ,conv⟩ := w.budget (meas a) (meas t) ha.2.2 ht.2.2
    h.mu h.mp h.ma ell en nz (restart a ha.1 t ht.1 hat)
  refine ⟨gain,absent,w.gradient_majorants (z := Function.uncurry u) hlo en integ conv ?_⟩
  intro j
  filter_upwards [nz,ell] with y hy he
  exact (w.lower j hy (p y.1 y.2) he).2.2

end SpatialRDAttractor.Entry
