module

public import SpatialRelaxation.TimeLaw
public import SpatialRelaxation.Network
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Sqrt

/-! The weak identity (2.1) and the time distribution of each spatial average.
All differentiations of tests are ambient. No test is required to vanish on
the spatial boundary. This module only uses the equation, so its conclusions
do not yet require ellipticity, a Sobolev extension or a conservation law. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]

/-- Concentration gradient reconstructed from the weak gradient of each square root. -/
noncomputable def gradient (z : S → ℝ) (p : Fin n → S → ℝ) (k : Fin n) (i : S) :=
  2 * √(z i) * p k i

/-- Row k of the species fluxes. The first matrix index is the output direction. -/
noncomputable def diffusion (A : S → Fin n → Fin n → ℝ) (g : Fin n → S → ℝ)
    (k : Fin n) (i : S) := ∑ l, A i k l * g l i

/-- Local rate of a concentration test after the spatial divergence is removed. -/
noncomputable def rate (N : Network S E) (φ : (S → ℝ) → ℝ) (z : S → ℝ)
    (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) :=
  fderiv ℝ φ z (N.field z) -
    ∑ k, fderiv ℝ (fderiv ℝ φ) z (gradient z p k) (diffusion A (gradient z p) k)

/-- The renormalized no-flux equation alone. Data, ellipticity, drift,
gradient and energy conditions are separate from this test identity. -/
def WeakIdentity (μ : Measure (Fin n → ℝ)) (N : Network S E)
    (A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (u₀ : (Fin n → ℝ) → S → ℝ) (u : ℝ → (Fin n → ℝ) → S → ℝ)
    (p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ) : Prop :=
  ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport (fderiv ℝ φ) →
    ∀ T > (0:ℝ), ∀ η : ℝ × (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t ≥ T, ∀ x, η (t,x) = 0) →
      (∫ t in (0:ℝ)..T, ∫ x, η (t,x) * rate N φ (u t x) (p t x) (A t x) -
        ∑ k : Fin n, fderiv ℝ η (t,x) (0,Pi.single k 1) *
          fderiv ℝ φ (u t x) (diffusion (A t x) (gradient (u t x) (p t x)) k) ∂μ) =
      -(∫ x, η (0,x) * φ (u₀ x) ∂μ) -
        ∫ t in (0:ℝ)..T, ∫ x, (fderiv ℝ η (t,x) (1,0) +
          fderiv ℝ η (t,x) (0,b t x)) * φ (u t x) ∂μ

variable {μ : Measure (Fin n → ℝ)} {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {U : Set (Fin n → ℝ)}

/-- Using a spatial cutoff locally equal to one eliminates both boundary
flux terms and transport, including on a domain with irregular boundary. -/
theorem WeakIdentity.average (h : WeakIdentity μ N A b u₀ u p)
    (bd : Bornology.IsBounded U) (supp : ∀ᵐ x ∂μ, x ∈ U)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport (fderiv ℝ φ)) :
    TimeLaw (fun t => ∫ x, φ (u t x) ∂μ)
      (fun t => ∫ x, rate N φ (u t x) (p t x) (A t x) ∂μ) (∫ x, φ (u₀ x) ∂μ) := by
  intro T tp ψ c k off
  obtain ⟨η,s,g,d,e⟩ := spaceTimeProbe bd c k off
  have q := h φ sm kg T tp η s g d
  refine Eq.trans ?_ (q.trans ?_)
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [supp] with x hx
    obtain ⟨a,_,v⟩ := e t x hx
    simp only [a,v,zero_mul,Finset.sum_const_zero,sub_zero]
  apply congrArg₂ (· - ·)
  · rw [neg_mul,← integral_const_mul]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [supp] with x hx
    rw [(e 0 x hx).1]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [supp] with x hx
  rw [(e t x hx).2.1, (e t x hx).2.2, add_zero]

end SpatialRDAttractor.Entry
