module

public import SpatialRelaxation.LocalCaps

@[expose] public section

open MeasureTheory Filter Topology Set

namespace SpatialRDAttractor.Entry

variable {S X : Type*} [Fintype S] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ}
    {z : S → ℝ} {u : ℕ → X → S → ℝ}

/-- Continuity of an integrated bounded kernel at a constant profile.
The kernel need only be continuous relative to the physical cone at
the diagonal. The same proof permits zero coordinates of z. -/
theorem kernel_limit (F : (Fin k → S → ℝ) → ℝ)
    (mf : Measurable F)
    (cont : ContinuousWithinAt F {y | ∀ a i, 0 ≤ y a i} (fun _ => z))
    {C : ℝ} (bd : ∀ y, (∀ a i, 0 ≤ y a i) → |F y| ≤ C)
    (mu : ∀ j, Measurable (u j)) (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (iu : ∀ j i, Integrable (fun x => u j x i) μ)
    (lim : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, F (fun a => u j (x a)) ∂Measure.pi (fun _ : Fin k => μ))
      atTop (𝓝 (F (fun _ => z))) := by
  let ν := Measure.pi (fun _ : Fin k => μ)
  let v (j : ℕ) (x : Fin k → X) (a : Fin k) := u j (x a)
  have cone (j) : ∀ᵐ x ∂ν, ∀ a i, 0 ≤ v j x a i :=
    eventually_all.mpr fun a => (measurePreserving_eval (fun _ : Fin k => μ) a).quasiMeasurePreserving.ae (nn j)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  rw [eventually_atTop]
  by_contra! bad
  choose s hs far using bad
  have ts : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  obtain ⟨σ,mono,ae⟩ := slice_constant_subseq (μ := μ) (u := u ∘ s) (z := z)
    (fun j => iu (s j)) (fun i => (lim i).comp ts)
  have point : ∀ᵐ x ∂ν, ∀ a, Tendsto (fun j => u (s (σ j)) (x a)) atTop (𝓝 z) :=
    eventually_all.mpr fun a =>
      (measurePreserving_eval (fun _ : Fin k => μ) a).quasiMeasurePreserving.ae ae
  have h : Tendsto (fun j => ∫ x, F (v (s (σ j)) x) ∂ν) atTop
      (𝓝 (∫ _ : Fin k → X, F (fun _ => z) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_
      (integrable_const _) ?_ ?_
    · intro j
      have mv : Measurable (v (s (σ j))) :=
        Measurable.of_eval fun a => (mu (s (σ j))).comp (measurable_pi_apply a)
      exact (mf.comp mv).aestronglyMeasurable
    · intro j
      filter_upwards [cone (s (σ j))] with x hx
      exact (Real.norm_eq_abs _).le.trans (bd _ hx)
    · filter_upwards [point,ae_all_iff.mpr cone] with x hx cx
      exact cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_pi_nhds.mpr hx,Eventually.of_forall fun j => cx (s (σ j))⟩)
  rw [integral_const,probReal_univ,one_smul] at h
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp h ε ep).exists
  exact (far (σ j)).not_gt hj

end SpatialRDAttractor.Entry
