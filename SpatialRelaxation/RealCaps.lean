module

public import SpatialRelaxation.MeanTube

@[expose] public section

open MeasureTheory Filter Topology Real Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry.SpatialFlow

/-- A family of bounded profile functionals with a single regular set
for all small real caps. The entropy bound H is quantified only after
the choice of the tube, cutoff, cap family and budget constant. -/
structure RealCaps {S E : Type*} [Fintype S] [Fintype E] {d : ℕ}
    (U : Set (Fin d → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B : ℝ) (A : Finset S) (κ : ℝ) where
  s : ℝ
  sp : 0 < s
  ε : ℝ
  ep : 0 < ε
  C : ℝ
  cp : 0 < C
  θ : (S → ℝ) → ℝ
  compact : HasCompactSupport θ
  smooth : ContDiff ℝ ∞ θ
  range : ∀ x, θ x ∈ Icc (0:ℝ) 1
  near : ∀ z, MeanTube B A (2*κ) s z → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∑ i, |v i - z i|) < ρ → θ v = 1
  k : ℕ
  kp : 0 < k
  J : ℝ → (Fin k → S → ℝ) → ℝ
  G : ℝ → ((Fin d → ℝ) → S → ℝ) → ℝ
  main : ∀ δ > (0:ℝ), δ ≤ ε → ContinuousOn (J δ) (Ici 0) ∧
    ∀ v, 0 ≤ v → J δ v ∈ Icc (0:ℝ) 5
  plateau : ∀ K : Set (Fin k → S → ℝ), IsCompact K →
    (∀ v ∈ K, ∀ j, θ (v j) = 1 ∧ ∀ i, 0 < v j i) →
    TendstoUniformlyOn J (fun _ => 1) (𝓝[>] 0) K
  bounded : ∃ L ≥ (0:ℝ), ∀ δ > (0:ℝ), δ ≤ ε → ∀ v, Slice U v →
    |G δ v| ≤ 5 + L ∧
    |G δ v - ∫ y, J δ (v ∘ y) ∂Measure.pi (fun _ : Fin k => domainMeasure U)| ≤ L / (1+|log δ|)
  start : ∀ v : (Fin d → ℝ) → S → ℝ, Measurable v → (∀ᵐ x ∂domainMeasure U, ∀ i, 0 < v x i) →
    Tendsto (fun δ => G δ v) (𝓝[>] 0) (𝓝 ((∫ x, θ (v x) ∂domainMeasure U)^k))
  fixed : ∀ δ > (0:ℝ), δ ≤ ε → ∀ z : S → ℝ, 0 ≤ z →
    ∀ v : ℕ → (Fin d → ℝ) → S → ℝ, (∀ j, Slice U (v j)) →
    (∀ i, Tendsto (fun j => ∫ x, |v j x i - z i| ∂domainMeasure U) atTop (𝓝 0)) →
    Tendsto (fun j => G δ (v j)) atTop (𝓝 (G δ (fun _ => z)))
  signs : ∀ δ > (0:ℝ), δ ≤ ε → ∀ z, MeanTube B A (2*κ) s z → N.EdgeEqual z q →
    ((∑ i ∈ A, z i) = 0 → G δ (fun _ => z) = 0) ∧
    (0 < (∑ i ∈ A, z i) → 0 < G δ (fun _ => z))
  budget : ∀ {H : ℝ} (f : SpatialFlow S d), f.Admitted U N q lo hi H →
    (∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u t x i) →
    ∃ Q : Set ℝ, (∀ᵐ t : ℝ, 0 < t → t ∈ Q) ∧
      ∀ δ > (0:ℝ), δ ≤ ε → ∀ l ∈ Q, ∀ u ∈ Q, l ≤ u →
      (∀ᵐ t : ℝ, t ∈ Icc l u → MeanTube B A (2*κ) s (fun i => ∫ x, f.u t x i ∂domainMeasure U)) →
      G δ (f.u l) ≤ G δ (f.u u) + C * (f.loss U N q l u).toReal

end SpatialRDAttractor.Entry.SpatialFlow

