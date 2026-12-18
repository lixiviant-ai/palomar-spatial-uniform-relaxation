module

public import SpatialRelaxation.FlowUnit

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

/-- The variation constant is uniform in both endpoints and the flow.
The short subinterval uses the full unit budget by nonnegativity. -/
theorem moment_variation [IsProbabilityMeasure (domainMeasure U)]
    (hq : N.Balanced q) (hl : 0 < lo) (hi B : ℝ)
    (sm : ContDiff ℝ ∞ ζ) (kg : HasCompactSupport ζ) (k : Option (S × Bool)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : SpatialFlow S n} {R : Set ℝ} {a t δ : ℝ},
      f.Admitted U N q lo hi B → f.Regular U N q B ζ R →
      a ∈ R → t ∈ R → t ∈ Ioc a (a+1) → 0 < δ →
      f.loss U N q a (a+1) ≤ ENNReal.ofReal δ →
      |(∫ x, momentTest ζ k (f.u t x) ∂domainMeasure U) -
        (∫ x, momentTest ζ k (f.u a x) ∂domainMeasure U)| ≤ C * (δ + √δ) := by
  obtain ⟨hs,hk⟩ := moment_regular sm kg k
  obtain ⟨C,hc,b⟩ := moment_rate_finite n hq hl hi hs (HasCompactSupport.fderiv ℝ hk)
  refine ⟨C,hc,?_⟩
  intro f R a t δ h r ha ht tm hd loss
  rw [r.restart a ha t ht tm.1.le k,add_sub_cancel_left]
  let μ := domainMeasure U
  let ν := (volume.restrict (Ioc a t)).prod μ
  let ν' := (volume.restrict (Ioc a (a+1))).prod μ
  have sub : ν ≤ ν' :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl tm.2) le_rfl) le_rfl
  let _ := unit_probability a
  have len : ν.real univ ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top ν' univ) (sub univ)).trans
      (by simp [ν',μ])
  obtain ⟨nn,en,ell⟩ := h.unit_data (r.positive a ha)
  exact b len h.data.mu h.data.mp h.data.ma (ae_mono sub nn)
    (en.mono_measure sub) (ae_mono sub ell) hd.le ((lintegral_mono' sub (le_refl _)).trans loss)

end SpatialFlow
end SpatialRDAttractor.Entry
