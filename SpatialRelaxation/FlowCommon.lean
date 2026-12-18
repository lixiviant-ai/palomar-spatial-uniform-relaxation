module

public import SpatialRelaxation.FlowEarly

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

variable {γ : ℝ}
namespace Failure
variable (h : Failure U N q lo hi B γ)
variable (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo)

include op bd conn lip hq hl


/-- The analytic inputs are pointwise on a positive part of the plateau
and an error bound for the correction. The cap index can depend on A but
must precede the choice of trajectory. -/
theorem common_cap (Z : Finset S) (r : ℝ) (P : Set (S → ℝ)) (mp : MeasurableSet P)
    (near : ∀ z ∈ h.limits, BoundaryState N q B h.ε z →
      (∑ i ∈ Z, z i) ≤ r → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∑ i, |v i - z i|) < ρ → v ∈ P)
    (k : ℕ) (G : ℕ → ℕ → ℝ → ℝ)
    (main : ℕ → ℕ → ℝ → (Fin k → Fin n → ℝ) → ℝ)
    (local_estimate : ∀ d : ℝ, 0 < d → ∃ e : ℕ, ∀ j t, h.valid j t →
      let μ := Measure.pi (fun _ : Fin k => domainMeasure U)
      Integrable (main e j t) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ main e j t x) ∧
      (∀ᵐ x ∂μ, (∀ a, (h.g j).u t (x a) ∈ P ∧ ∀ i, d < (h.g j).u t (x a) i) →
          3/4 ≤ main e j t x) ∧
      (∫ x, main e j t x ∂μ) - 1/4 ≤ G e j t) :
    ∀ᶠ A : ℕ in atTop, ∃ e : ℕ, ∀ᶠ j in atTop, ∀ t, h.valid j t →
      t ∈ Icc (A:ℝ) (A+1) → (∑ i ∈ Z, h.mean j t i) ≤ r → 1/4 ≤ G e j t := by
  let _ := domainProbability op bd conn.nonempty
  let η := (1/4 : ℝ) / ((k:ℝ)+1)
  have ep : 0 < η := by unfold η; positivity
  have small : k * η ≤ 1/4 := by
    unfold η
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [h.early_region op bd conn lip hq hl Z r P ep near] with A win
  obtain ⟨d,dp,good⟩ := win
  obtain ⟨e,est⟩ := local_estimate d dp
  refine ⟨e,?_⟩
  filter_upwards [good] with j gj
  intro t vt it low
  have mu : Measurable ((h.g j).u t) :=
    (h.ad j).data.mu.comp (measurable_const.prodMk measurable_id)
  have mg : MeasurableSet {x | (h.g j).u t x ∈ P ∧ ∀ i, d < (h.g j).u t x i} := by
    refine (mu mp).inter ?_
    change MeasurableSet {x | ∀ i, d < (h.g j).u t x i}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).comp mu)
  obtain ⟨fi,nn,plat,cor⟩ := est j t vt
  have lb := product_plateau mg (gj t vt it low) small fi nn plat
  linarith

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
