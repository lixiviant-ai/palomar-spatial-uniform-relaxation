module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Normalized volume and the ambient approximation convention for Sobolev
gradients, adapted from the Apache-2.0 conservative companion, Spatial.Gradients. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- Restricted Lebesgue measure divided by the volume of the domain. -/
noncomputable def domainMeasure {n : ℕ} (U : Set (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  (volume U)⁻¹ • volume.restrict U

section
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Coordinate partial derivative obtained by evaluating the Fréchet derivative on a unit vector. -/
noncomputable def coordGradient (f : (K → ℝ) → ℝ) (x : K → ℝ) (i : K) :=
  fderiv ℝ f x (Pi.single i 1)

/-- Strong Sobolev gradient in the completion of ambient C¹ functions
with the L² norm of values and all coordinate partial derivatives. -/
def SobolevGradient (μ : Measure (K → ℝ)) (v : (K → ℝ) → ℝ)
    (w : (K → ℝ) → K → ℝ) : Prop :=
  MemLp v 2 μ ∧ (∀ i, MemLp (fun x => w x i) 2 μ) ∧
    ∃ f : ℕ → (K → ℝ) → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧ (∀ j, MemLp (f j) 2 μ) ∧
      (∀ j i, MemLp (fun x => coordGradient (f j) x i) 2 μ) ∧
      Tendsto (fun j => ∫ x, (v x-f j x)^2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, ∑ i, (coordGradient (f j) x i - w x i)^2 ∂μ) atTop (𝓝 0)

end

section
variable {S K Ω : Type*} [Fintype K] [MeasurableSpace Ω]

/-- At almost every positive time, for every species, the spatial square root and the
corresponding column of `p` satisfy the specified gradient relation. -/
def RootGradientLaw (Grad : (Ω → ℝ) → (Ω → K → ℝ) → Prop)
    (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ i, Grad (fun x => √(u t x i)) (fun x k => p t x k i)

end

end SpatialRDAttractor.Entry
