module

/- Adapted from spatial-global-attractor, Spatial/Gradients.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier. Imports are
   local to this package and the domain estimates are supplied separately. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gradient terms for the renormalized no-flux identity

These definitions also occur verbatim in the independent statement file.
Keeping them together gives both presentations the same order of elaboration.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialBarrier

/-! ## Terms in the renormalized identity -/

section
variable {S K : Type*} [Fintype S] [Fintype K]

/-- Spatial gradient of the concentrations reconstructed as `2 √uᵢ pₖᵢ`, where `p` is
the gradient of the square roots. Rows are directions and columns are species. -/
noncomputable def rootGradient (z : S → ℝ) (p : K → S → ℝ) : K → S → ℝ :=
  fun k i => 2 * Real.sqrt (z i) * p k i

/-- For a concentration test `φ`, the reaction derivative minus the Hessian contraction
with the concentration gradient and its diffusivity-weighted counterpart. -/
noncomputable def localVelocity (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (φ : (S → ℝ) → ℝ) (u : S → ℝ) (g : K → S → ℝ) : ℝ :=
  fderiv ℝ φ u (R u) -
    ∑ k, fderiv ℝ (fderiv ℝ φ) u (g k) (fun i => d i * g k i)

end

namespace Entry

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

end Entry

end SpatialBarrier
