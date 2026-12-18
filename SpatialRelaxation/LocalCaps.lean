module

public import SpatialRelaxation.FlowCommon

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

def Slice (U : Set (Fin n → ℝ)) (v : (Fin n → ℝ) → S → ℝ) : Prop :=
  Measurable v ∧ (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ v x i) ∧
    ∀ i, Integrable (fun x => v x i) (domainMeasure U)

def Box (q : S → ℝ) (B : ℝ) (Z : Finset S) (δ s : ℝ) (y : S → ℝ) : Prop :=
  (∀ i, 0 ≤ y i ∧ y i ≤ meanCeiling q B) ∧
  (∀ i ∉ Z, δ ≤ y i) ∧ (∑ i ∈ Z, y i) < s

/-- Local analytic estimates needed from the boundary construction.
The cap is indexed by a countable sequence, common to all trajectories.
Its cost is measured on the actual interval. -/
structure LocalCaps (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B : ℝ) (Z : Finset S) (δ : ℝ) where
  s : ℝ
  sp : 0 < s
  C : ℝ
  cp : 0 < C
  P : Set (S → ℝ)
  mp : MeasurableSet P
  near : ∀ z, Box q B Z δ s z → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∑ i, |v i - z i|) < ρ → v ∈ P
  G : ℕ → ((Fin n → ℝ) → S → ℝ) → ℝ
  k : ℕ
  main : ℕ → ((Fin n → ℝ) → S → ℝ) → (Fin k → Fin n → ℝ) → ℝ
  plateau : ∀ d : ℝ, 0 < d → ∃ e : ℕ, ∀ v, Slice U v →
    let μ := Measure.pi (fun _ : Fin k => domainMeasure U)
    Integrable (main e v) μ ∧ (∀ᵐ x ∂μ, 0 ≤ main e v x) ∧
    (∀ᵐ x ∂μ, (∀ a, v (x a) ∈ P ∧ ∀ i, d < v (x a) i) → 3/4 ≤ main e v x) ∧
    (∫ x, main e v x ∂μ) - 1/4 ≤ G e v
  endpoint : ∀ e z, Box q B Z δ s z → N.SameClass z q → N.EdgeEqual z q →
    ((∑ i ∈ Z, z i) = 0 → G e (fun _ => z) = 0) ∧
    (0 < (∑ i ∈ Z, z i) → 0 < G e (fun _ => z)) ∧
    ∀ v : ℕ → (Fin n → ℝ) → S → ℝ, (∀ j, Slice U (v j)) →
      (∀ i, Tendsto (fun j => ∫ x, |v j x i - z i| ∂domainMeasure U) atTop (𝓝 0)) →
      Tendsto (fun j => G e (v j)) atTop (𝓝 (G e (fun _ => z)))
  budget : ∀ (f : SpatialFlow S n) D, f.Admitted U N q lo hi B →
    f.EnergyTimes U N q B D →
    ∃ Q : Set ℝ, (∀ᵐ t : ℝ, 0 < t → t ∈ Q) ∧
      ∀ e c b, c ∈ Q → b ∈ Q → c ∈ D → b ∈ D → c ≤ b →
      (∀ t ∈ D, t ∈ Icc c b → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u t x i) →
      (∀ᵐ t : ℝ, t ∈ Icc c b → Box q B Z δ s (fun i => ∫ x, f.u t x i ∂domainMeasure U)) →
      G e (f.u c) ≤ G e (f.u b) + C * (f.loss U N q c b).toReal

theorem Failure.slice [IsProbabilityMeasure (domainMeasure U)] (h : Failure U N q lo hi B γ)
    (hq : N.Balanced q) {j : ℕ} {t : ℝ} (ht : h.valid j t) : Slice U ((h.g j).u t) := by
  have m : Measurable ((h.g j).u t) :=
    (h.ad j).data.mu.comp (measurable_const.prodMk measurable_id)
  have nn := (h.reg j).nn t ht.1
  exact ⟨m,nn,entropy_integrable_coord hq.1 m.aemeasurable nn ((h.reg j).fin _ ht.1)⟩

end SpatialFlow
end SpatialRDAttractor.Entry
