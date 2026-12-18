module

public import Mathlib

@[expose] public section

/-!
# Global attraction and uniform relaxation in complex-balanced reaction–diffusion systems

Can a finite-entropy solution approach a boundary equilibrium when every siphon is
seeded? Which families converge uniformly? The concentrations have an initial trace,
a measurable space-time version and a continuous L¹ representative. Only the last
one has a prescribed value at every time. Space integrals use normalized volume.

* Theorems 1.1 and 1.2 treat existence, attraction, eventual support and uniformity.
* Section 5 gives the static rate, sharp diagonal envelope and matching perturbations.
* The classical consequence uses the scalar Green formulation of the Neumann equation.

**What is not stated here.** The proof library also proves the entropy and barrier
estimates, the two asymptotic expansions and the worked interval estimates. The
finite-volume comparisons, physical parameter choices and historical discussion are
not formalized. Classical existence and geometric derivation of Green's identity
are outside the claims.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ContDiff NNReal ENNReal

namespace SpatialRDAttractor

/-- A finite reaction list indexed by `I` on species `S`. Source and product complexes have
natural multiplicities. Each arrow has a positive rate constant. Parallel and self arrows are allowed. -/
structure Network (S I : Type*) where
  src : I → S → ℕ
  dst : I → S → ℕ
  k : I → ℝ
  positive : ∀ e, 0 < k e

namespace Network
variable {S I : Type*} [Fintype S] [Fintype I]

/-- The product of species concentrations raised to their stoichiometric powers. -/
noncomputable def monomial (u : S → ℝ) (a : S → ℕ) := ∏ i, u i ^ a i

variable (N : Network S I)

/-- The mass-action rate of an arrow, evaluated at its source complex. -/
noncomputable def flux (u : S → ℝ) (e : I) := N.k e * monomial u (N.src e)

/-- Net production of species `i`, summing flux times net change over reactions. -/
noncomputable def field (u : S → ℝ) (i : S) :=
  ∑ e, N.flux u e * ((N.dst e i : ℝ) - (N.src e i : ℝ))

/-- Strict positivity and equality of incoming and outgoing flux at each complex.
Testing against arbitrary functions includes the indicator of each individual complex. -/
def Balanced (q : S → ℝ) : Prop :=
  (∀ i, 0 < q i) ∧ ∀ f : (S → ℕ) → ℝ,
    ∑ e, N.flux q e * f (N.src e) = ∑ e, N.flux q e * f (N.dst e)

/-- A weight vector annihilating the change of every reaction. -/
def Invariant (w : S → ℝ) : Prop :=
  ∀ e, ∑ i, w i * ((N.dst e i : ℝ) - (N.src e i : ℝ)) = 0

/-- Two states agree on every linear conservation law. -/
def SameClass (u q : S → ℝ) : Prop :=
  ∀ w, N.Invariant w → ∑ i, w i * (u i - q i) = 0

end Network

namespace Network
variable {S I : Type*} (N : Network S I)

/-- An arrow producing any member of a siphon must consume a member of that siphon. -/
def Siphon (Z : Finset S) : Prop :=
  Z.Nonempty ∧ ∀ e, (∃ i ∈ Z, 0 < N.dst e i) → ∃ i ∈ Z, 0 < N.src e i

/-- The initial means put strictly positive total mass in each siphon. -/
def Seeded (m : S → ℝ) : Prop :=
  ∀ Z : Finset S, N.Siphon Z → 0 < ∑ i ∈ Z, m i

/-- Every input of the arrow belongs to the given support. -/
def Enabled (P : Set S) (e : I) : Prop :=
  ∀ i, 0 < N.src e i → i ∈ P

/-- No enabled arrow can produce a species outside this set. -/
def ClosedSupport (P : Set S) : Prop :=
  ∀ e, N.Enabled P e → ∀ i, 0 < N.dst e i → i ∈ P

/-- Least closed support containing the initial set. -/
def closure (P : Set S) : Set S :=
  {i | ∀ Q : Set S, P ⊆ Q → N.ClosedSupport Q → i ∈ Q}

/-- Retain exactly the enabled arrows, with their original labels as
subtype elements. The ambient space still includes the inactive species. -/
def active (P : Set S) : Network S {e // N.Enabled P e} where
  src e := N.src e.val
  dst e := N.dst e.val
  k e := N.k e.val
  positive e := N.positive e.val

end Network

/-- Relative entropy of one concentration. At zero this equals q. -/
noncomputable def rel (q x : ℝ) := x * log (x/q) - x + q

section
variable {S I : Type*} [Fintype S] [Fintype I]

/-- Sum of the relative entropies over all species. -/
noncomputable def entropy (q u : S → ℝ) := ∑ i, rel (q i) (u i)

/-- Closed-cone reaction cost, infinite when a is positive and b vanishes. -/
noncomputable def extendedCostSpec (a b : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, ENNReal.ofReal (a * t - b * (exp t - 1))

namespace Network
variable (N : Network S I)

/-- Sum of directed costs weighted by the equilibrium fluxes. -/
noncomputable def extendedDissipationSpec (q z : S → ℝ) : ℝ≥0∞ :=
  ∑ e, ENNReal.ofReal (N.flux q e) *
    extendedCostSpec (monomial (z/q) (N.src e)) (monomial (z/q) (N.dst e))

end Network
end

namespace Entry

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
def SobolevGradientSpec (μ : Measure (K → ℝ)) (v : (K → ℝ) → ℝ)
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
def RootGradientLawSpec (Grad : (Ω → ℝ) → (Ω → K → ℝ) → Prop)
    (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ i, Grad (fun x => √(u t x i)) (fun x k => p t x k i)

end

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]

/-- Lipschitz graph charts, with f equal to height minus graph height.
Translation by t times the transverse direction increases f by t. -/
def LipschitzBoundary (U : Set (Fin n → ℝ)) : Prop :=
  ∀ p ∈ frontier U, ∃ (u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (K : ℝ≥0) (R : ℝ),
    0 < R ∧ LipschitzWith K f ∧ (∀ x t, f (x + t • u) = f x + t) ∧
    ∀ x ∈ ball p R, (x ∈ U ↔ 0 < f x)

/-- Product of time measure on [0,T) and normalized spatial volume. -/
noncomputable def cylMeasure (U : Set (Fin n → ℝ)) (T : ℝ) :=
  (volume.restrict (Ico (0:ℝ) T)).prod (domainMeasure U)

/-- Each species tensor is symmetric, with fixed positive lower and upper
bounds on the quadratic form relative to the Euclidean squared length. -/
structure Elliptic (lo hi : ℝ) (A : S → Fin n → Fin n → ℝ) : Prop where
  positive : 0 < lo
  ordered : lo ≤ hi
  symm : ∀ i k l, A i k l = A i l k
  lower : ∀ i (v : Fin n → ℝ), lo * (∑ k, v k ^ 2) ≤
    ∑ k, v k * (∑ l, A i k l * v l)
  upper : ∀ i (v : Fin n → ℝ), (∑ k, v k * (∑ l, A i k l * v l)) ≤
    hi * (∑ k, v k ^ 2)

/-- Concentration gradient reconstructed from the weak gradient of each square root. -/
noncomputable def gradientSpec (z : S → ℝ) (p : Fin n → S → ℝ) (k : Fin n) (i : S) :=
  2 * √(z i) * p k i

/-- Row k of the species fluxes. The first matrix index is the output direction. -/
noncomputable def diffusion (A : S → Fin n → Fin n → ℝ) (g : Fin n → S → ℝ)
    (k : Fin n) (i : S) := ∑ l, A i k l * g l i

/-- Local rate of a concentration test after the spatial divergence is removed. -/
noncomputable def rateSpec (N : Network S E) (φ : (S → ℝ) → ℝ) (z : S → ℝ)
    (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) :=
  fderiv ℝ φ z (N.field z) -
    ∑ k, fderiv ℝ (fderiv ℝ φ) z (gradientSpec z p k) (diffusion A (gradientSpec z p) k)

/-- The renormalized no-flux equation alone. Data, ellipticity, drift,
gradient and energy conditions are separate from this test identity. -/
def WeakIdentitySpec (μ : Measure (Fin n → ℝ)) (N : Network S E)
    (A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (u₀ : (Fin n → ℝ) → S → ℝ) (u : ℝ → (Fin n → ℝ) → S → ℝ)
    (p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ) : Prop :=
  ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport (fderiv ℝ φ) →
    ∀ T > (0:ℝ), ∀ η : ℝ × (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t ≥ T, ∀ x, η (t,x) = 0) →
      (∫ t in (0:ℝ)..T, ∫ x, η (t,x) * rateSpec N φ (u t x) (p t x) (A t x) -
        ∑ k : Fin n, fderiv ℝ η (t,x) (0,Pi.single k 1) *
          fderiv ℝ φ (u t x) (diffusion (A t x) (gradientSpec (u t x) (p t x)) k) ∂μ) =
      -(∫ x, η (0,x) * φ (u₀ x) ∂μ) -
        ∫ t in (0:ℝ)..T, ∫ x, (fderiv ℝ η (t,x) (1,0) +
          fderiv ℝ η (t,x) (0,b t x)) * φ (u t x) ∂μ

/-- Local data used in the spatial average identity. The remaining Sobolev,
drift and domain requirements of the paper are unnecessary for this step. -/
structure TrajectoryData (μ : Measure (Fin n → ℝ)) (N : Network S E)
    (A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (u₀ : (Fin n → ℝ) → S → ℝ) (u : ℝ → (Fin n → ℝ) → S → ℝ)
    (p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ) (lo hi : ℝ) : Prop where
  weak : WeakIdentitySpec μ N A b u₀ u p
  bounded : ∃ U, Bornology.IsBounded U ∧ ∀ᵐ x ∂μ, x ∈ U
  mu : Measurable (Function.uncurry u)
  mp : Measurable (Function.uncurry p)
  ma : Measurable (Function.uncurry A)
  ell : ∀ T : ℝ, 0 < T → ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, Elliptic lo hi (A z.1 z.2)
  energy : ∀ T : ℝ, 0 < T → Integrable (fun z : ℝ × (Fin n → ℝ) => ‖p z.1 z.2‖^2)
    ((volume.restrict (Ioc 0 T)).prod μ)

/-- Data of one trajectory, allowing the diffusion and drift to change
between members of a family. -/
structure SpatialFlow (S : Type*) (n : ℕ) where
  A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ
  b : ℝ → (Fin n → ℝ) → Fin n → ℝ
  initial : (Fin n → ℝ) → S → ℝ
  u : ℝ → (Fin n → ℝ) → S → ℝ
  p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ

namespace SpatialFlow
section
variable (f : SpatialFlow S n)

/-- Assumptions on one member of the uniform family, before imposing
any lower bound on the seed margin. -/
structure Admissible (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B : ℝ) : Prop where
  data : TrajectoryData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi
  mi : Measurable f.initial
  ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i
  fin : Integrable (fun x => entropy q (f.initial x)) (domainMeasure U)
  nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i
  grad : RootGradientLawSpec (SobolevGradientSpec (domainMeasure U)) f.u f.p
  initial_bound : (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ B
  cls : N.SameClass (fun i => ∫ x, f.initial x i ∂domainMeasure U) q

/-- Relative entropy of the measurable profile at time t. -/
noncomputable def energy (U : Set (Fin n → ℝ)) (q : S → ℝ) (t : ℝ) :=
  ∫ x, entropy q (f.u t x) ∂domainMeasure U

end

/-- Summed L¹ error of the measurable profile at time t. -/
noncomputable def distanceTo (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ) (t : ℝ) :=
  ∑ i, ∫ x, |f.u t x i-q i| ∂domainMeasure U

/-- Nonnegative measurable profile with finite mass in each component. -/
def SliceSpec (U : Set (Fin n → ℝ)) (v : (Fin n → ℝ) → S → ℝ) : Prop :=
  Measurable v ∧ (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ v x i) ∧
    ∀ i, Integrable (fun x => v x i) (domainMeasure U)

/-- Only local boundedness and measurability of the transport are used
to construct the continuous trace from the weak identity. -/
def DriftBound (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) : Prop :=
  Measurable (Function.uncurry f.b) ∧
    ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (domainMeasure U),
      ‖f.b z.1 z.2‖ ≤ L

/-- Continuous L¹ trace with the prescribed initial value, agreeing almost everywhere in time. -/
def RepresentsSpec (f : SpatialFlow S n) (U : Set (Fin n → ℝ))
    (v : S → ℝ → Lp ℝ 1 (domainMeasure U)) : Prop :=
  ∀ i, Continuous (v i) ∧ (⇑(v i 0) =ᵐ[domainMeasure U] fun x => f.initial x i) ∧
    ∀ᵐ t : ℝ, 0 < t → ⇑(v i t) =ᵐ[domainMeasure U] fun x => f.u t x i

/-- Compatibility is computed using only enabled arrows. -/
def FaceEquilibrium (N : Network S E) (P : Set S) (m q : S → ℝ) : Prop :=
  (∀ i ∈ P, 0 < q i) ∧ (∀ i ∉ P, q i = 0) ∧
  (N.active P).SameClass q m ∧ N.field q = 0

/-- Every siphon initially has mass at least γ. -/
def Margin (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (N : Network S E) (γ : ℝ) : Prop :=
  ∀ Z, N.Siphon Z → γ ≤ ∑ i ∈ Z, ∫ x, f.initial x i ∂domainMeasure U

end SpatialFlow

/-- One strictly positive lower bound works for every mean and every siphon. -/
def SeedMargin (N : Network S E) (M : Set (S → ℝ)) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ m ∈ M, ∀ Z : Finset S, N.Siphon Z → γ ≤ ∑ i ∈ Z, m i

/-- The time is common to every initial profile, solution and coefficient
choice in the family. The observable takes entropy and L¹ error as arguments. -/
def UniformFamilySpec (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B : ℝ) (M : Set (S → ℝ)) (coef : SpatialFlow S n → Prop)
    (obs : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
    ∀ f : SpatialFlow S n, f.Admissible U N q lo hi B → f.DriftBound U → coef f →
      (fun i => ∫ x, f.initial x i ∂domainMeasure U) ∈ M →
      (∃ v, f.RepresentsSpec U v) ∧ ∀ v, f.RepresentsSpec U v → ∀ t ≥ T,
        obs (∫ x, entropy q (fun i => v i t x) ∂domainMeasure U)
          (∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) < ε

/-- Isotropic diffusion with species-dependent diffusivities. -/
noncomputable def spatialDiagonal (n : ℕ) (d : S → ℝ) (i : S) (k l : Fin n) :=
  if k = l then d i else 0

/-- Pointwise dissipation, including the infinite values of the closed-cone
reaction cost. The square-root gradient gives the factor four. -/
noncomputable def totalLossSpec (N : Network S E) (q z : S → ℝ)
    (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) : ℝ≥0∞ :=
  N.extendedDissipationSpec q z +
    ENNReal.ofReal (4 * ∑ k, ∑ i, p k i * diffusion A p k i)

/-- Spatial integral of the total dissipation for diagonal diffusion. -/
noncomputable def sliceLossSpec (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ)
    (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ) :=
  ∫⁻ x, totalLossSpec N q (u x) (p x) (spatialDiagonal n d) ∂domainMeasure U

/-- Compatible profile with finite entropy and Sobolev square roots. -/
def QuotientSliceSpec (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ) : Prop :=
  (∀ᵐ z ∂domainMeasure U, ∀ i, 0 ≤ u z i) ∧
  (∀ i, SobolevGradientSpec (domainMeasure U) (fun z => √(u z i)) (fun z k => p z k i)) ∧
  Integrable (fun z => entropy q (u z)) (domainMeasure U) ∧
  N.SameClass (fun i => ∫ z, u z i ∂domainMeasure U) q

/-- Limiting infimum of loss divided by entropy near q, with positive recovery profiles. -/
def StaticQuotientSpec (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ) (l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ δ : ℝ, 0 < δ ∧ ∀ u p, QuotientSliceSpec U N q u p →
      let H := ∫ z, entropy q (u z) ∂domainMeasure U
      0 < H → H < δ →
      ENNReal.ofReal (l-ε) ≤ sliceLossSpec U N q d u p / ENNReal.ofReal H) ∧
    ∀ τ : ℝ, 0 < τ → ∃ u p, QuotientSliceSpec U N q u p ∧ Measurable u ∧
      (∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i) ∧
      let H := ∫ z, entropy q (u z) ∂domainMeasure U
      0 < H ∧ H < τ ∧ sliceLossSpec U N q d u p / ENNReal.ofReal H ≤ ENNReal.ofReal (l+ε)

/-- Bounds for entropy and L¹ error at every nonnegative time on the continuous representative. -/
def SpatialFlow.HasEnvelopeSpec (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (ρ : ℝ) (k : ℕ) (C D ε : ℝ) : Prop :=
  (∃ v, f.RepresentsSpec U v) ∧ ∀ v, f.RepresentsSpec U v → ∀ t : ℝ, 0 ≤ t →
    let z := fun x i => v i t x
    SpatialFlow.SliceSpec U z ∧ Integrable (fun x => entropy q (z x)) (domainMeasure U) ∧
    (∫ x, entropy q (z x) ∂domainMeasure U) ≤ ε^2*C*(1+t)^(2*k)*exp (-(2*ρ)*t) ∧
    (∑ i, ∫ x, |z x i-q i| ∂domainMeasure U) ≤ D*(ε*((1+t)^k*exp (-ρ*t)))

/-- Classical concentrations with continuous ambient extensions of the value,
time derivative and spatial differential. The scalar Green identity is the
linear Neumann formulation at each time, with no nonlinear test assumption. -/
structure GreenSolution (U : Set (Fin n → ℝ)) (N : Network S E) (d : S → ℝ)
    (u V : ℝ → (Fin n → ℝ) → S → ℝ) : Prop where
  cu : Continuous (Function.uncurry u)
  cv : Continuous (Function.uncurry V)
  cx : ∀ t : ℝ, ContDiff ℝ 1 (u t)
  cg : Continuous (fun z : ℝ × (Fin n → ℝ) => fderiv ℝ (u z.1) z.2)
  dt : ∀ t ≥ (0:ℝ), ∀ x ∈ U, HasDerivAt (fun r => u r x) (V t x) t
  nn : ∀ t ≥ (0:ℝ), ∀ x ∈ U, ∀ i, 0 ≤ u t x i
  green : ∀ t ≥ (0:ℝ), ∀ i, ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 ψ →
    (∫ x, ψ x * (V t x i - N.field (u t x) i) ∂domainMeasure U) =
      -(∫ x, ∑ k, coordGradient ψ x k * (d i * fderiv ℝ (u t) x (Pi.single k 1) i)
        ∂domainMeasure U)

namespace SpatialFlow

/-- A finite-entropy trace whose entropy and summed L¹ error are both below ε. -/
def TailBoundSpec (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (v : S → ℝ → Lp ℝ 1 (domainMeasure U)) (t ε : ℝ) : Prop :=
  let z := fun x i => v i t x
  SliceSpec U z ∧ Integrable (fun x => entropy q (z x)) (domainMeasure U) ∧
    (∫ x, entropy q (z x) ∂domainMeasure U) < ε ∧
    (∑ i, ∫ x, |z x i - q i| ∂domainMeasure U) < ε

end SpatialFlow

end Entry
namespace Network
noncomputable section
variable {S I : Type*} [Fintype S]

/-- Pair a complex with an entropy-coordinate displacement. -/
def complexPairSpec (q x : S → ℝ) (a : S → ℕ) : ℝ :=
  ∑ i, (a i : ℝ) / Real.sqrt (q i) * x i

variable (N : Network S I)

/-- The scaled reaction vector rₑ. -/
def scaledChange (q : S → ℝ) (e : I) (i : S) : ℝ :=
  ((N.dst e i : ℝ) - N.src e i) / Real.sqrt (q i)

/-- The component along the scaled reaction vector. -/
def jumpPairSpec (q x : S → ℝ) (e : I) : ℝ :=
  complexPairSpec q x (N.dst e) - complexPairSpec q x (N.src e)

/-- Orthogonal complement of the stoichiometric space in entropy coordinates. -/
def normalModeSpec (q x : S → ℝ) : Prop := ∀ e, N.jumpPairSpec q x e = 0

/-- Admissible mean perturbations in entropy coordinates. -/
def meanModeSpec (q x : S → ℝ) : Prop :=
  ∀ w, N.normalModeSpec q w → ∑ i, w i * x i = 0

/-- Complex mode space. Conservation laws constrain the zero frequency only. -/
def modeSpaceSpec (q : S → ℝ) (μ : ℝ) : Submodule ℂ (S → ℂ) := by
  have meanMode_smul {x : S → ℝ} (h : N.meanModeSpec q x) (c : ℝ) :
      N.meanModeSpec q (c • x) := by
    intro w hw
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (w _) c,← Finset.mul_sum,h _ hw,mul_zero]
  have compatible_add {x y : S → ℝ} (a : N.meanModeSpec q x) (b : N.meanModeSpec q y) :
      N.meanModeSpec q (fun j => x j + y j) := by
    intro w hw
    simp only [mul_add,Finset.sum_add_distrib,a _ hw,b _ hw,add_zero]
  exact {
    carrier := {z | μ = 0 → N.meanModeSpec q (fun j => (z j).re) ∧ N.meanModeSpec q (fun j => (z j).im)}
    zero_mem' := by
      intro _
      constructor <;> intro w _ <;> simp
    add_mem' := by
      intro z w hz hw h
      obtain ⟨a,b⟩ := hz h
      obtain ⟨c,d⟩ := hw h
      exact ⟨compatible_add a c,compatible_add b d⟩
    smul_mem' := by
      intro t z hz h
      obtain ⟨a,b⟩ := hz h
      have negProduct (a b : ℝ) : -(a*b) = -a*b := (neg_mul a b).symm
      simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,sub_eq_add_neg,negProduct]
      exact ⟨compatible_add (meanMode_smul a t.re) (meanMode_smul b (-t.im)),
        compatible_add (meanMode_smul b t.re) (meanMode_smul a t.im)⟩ }

/-- Orthogonal projection onto compatible mean displacements. -/
noncomputable def meanProjectionSpec (q : S → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) := by
  have jumpPair_sum (q x : S → ℝ) (e : I) :
      N.jumpPairSpec q x e = ∑ i, x i * N.scaledChange q e i := by
    unfold jumpPairSpec complexPairSpec scaledChange
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have meanMode_smul {q x : S → ℝ} (h : N.meanModeSpec q x) (c : ℝ) :
      N.meanModeSpec q (c • x) := by
    intro w hw
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (w _) c,← Finset.mul_sum,h _ hw,mul_zero]
  have mean_decompose (q m : S → ℝ) :
      ∃ w, N.normalModeSpec q w ∧ N.meanModeSpec q (m-w) := by
    let V : Submodule ℝ (EuclideanSpace ℝ S) :=
      { carrier := {x | N.normalModeSpec q (fun i => x i)}
        zero_mem' := by
          intro e
          simp [jumpPair_sum]
        add_mem' := by
          intro x y hx hy e
          simp only [jumpPair_sum, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
          have a := hx e
          have b := hy e
          rw [jumpPair_sum] at a b
          exact (congrArg₂ (· + ·) a b).trans (add_zero _)
        smul_mem' := by
          intro c x hx e
          simp only [jumpPair_sum, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          have a := hx e
          rw [jumpPair_sum] at a
          exact (congrArg (c * ·) a).trans (mul_zero _) }
    let x : EuclideanSpace ℝ S := WithLp.toLp 2 m
    refine ⟨fun i => V.starProjection x i, V.starProjection_apply_mem x, ?_⟩
    intro v hv
    let y : EuclideanSpace ℝ S := WithLp.toLp 2 v
    have h : inner ℝ y (x - V.starProjection x) = 0 :=
      (Submodule.sub_starProjection_mem_orthogonal (K := V) x) y hv
    simp only [PiLp.inner_apply, Real.inner_apply] at h
    exact h
  have projection_unique {q x y z : S → ℝ}
      (hy : N.meanModeSpec q y) (hz : N.meanModeSpec q z)
      (ny : N.normalModeSpec q (x-y)) (nz : N.normalModeSpec q (x-z)) : y = z := by
    have nn : N.normalModeSpec q (y-z) := by
      intro e
      have a := ny e
      have b := nz e
      simp only [jumpPair_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at a b ⊢
      exact sub_eq_zero.mpr ((sub_eq_zero.mp a).symm.trans (sub_eq_zero.mp b))
    have h : ∑ i, (y-z) i * (y-z) i = 0 := by
      conv_lhs =>
        arg 2
        ext i
        rhs
        rw [Pi.sub_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, hy _ nn, hz _ nn, sub_zero]
    apply sub_eq_zero.mp
    funext i
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg ((y-z) j))).mp h i (Finset.mem_univ i)
    exact (mul_eq_zero.mp he).elim id id
  have meanProjection_exists (q : S → ℝ) :
      ∃ P : (S → ℝ) →ₗ[ℝ] (S → ℝ), ∀ x, N.meanModeSpec q (P x) ∧ N.normalModeSpec q (x-P x) := by
    choose w hw hk using mean_decompose q
    let p := fun x => x - w x
    have n (x) : N.normalModeSpec q (x - p x) := by
      simpa only [p,sub_sub_cancel] using hw x
    have add (x y) : p (x+y) = p x + p y := by
      apply projection_unique (hk (x+y)) _ (n (x+y))
      · intro e
        rw [add_sub_add_comm]
        have a := n x e
        have b := n y e
        rw [jumpPair_sum] at a b
        simp only [jumpPair_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib, a, b, add_zero]
      · intro v hv
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, p, hk x v hv, hk y v hv, add_zero]
    have smul (c : ℝ) (x) : p (c • x) = c • p x := by
      apply projection_unique (hk (c • x)) (meanMode_smul (hk x) c) (n _)
      intro e
      rw [← smul_sub]
      have a := n x e
      rw [jumpPair_sum] at a
      simp only [jumpPair_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      exact (congrArg (c*·) a).trans (mul_zero _)
    exact ⟨{ toFun := p, map_add' := add, map_smul' := smul }, fun x => ⟨hk x,n x⟩⟩
  exact (meanProjection_exists q).choose

variable [Fintype I]

/-- The reaction linearization A acting on a displacement. -/
def reactionOpSpec (q x : S → ℝ) (i : S) : ℝ :=
  ∑ e, N.flux q e * complexPairSpec q x (N.src e) * N.scaledChange q e i

/-- Complexification of the mode operator A − μD, before restricting the constant block. -/
def complexBlockSpec (q d : S → ℝ) (μ : ℝ) : Module.End ℂ (S → ℂ) where
  toFun z i :=
    (∑ e, (N.flux q e : ℂ) *
      (∑ j, (((N.src e j : ℝ) / Real.sqrt (q j) : ℝ) : ℂ) * z j) *
      (N.scaledChange q e i : ℂ)) - ((μ * d i : ℝ) : ℂ) * z i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
    ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · ring

/-- Eigenvalues with compatible vectors on the constant block, unrestricted otherwise. -/
def modeSpectrumSpec (q d : S → ℝ) (μ : ℝ) : Set ℂ :=
  {c | ∃ z, (N.complexBlockSpec q d μ).HasEigenvector c z ∧
    (μ = 0 → N.meanModeSpec q (fun j => (z j).re) ∧ N.meanModeSpec q (fun j => (z j).im))}

/-- Restriction of the complex reaction and diffusion operator to admissible modes. -/
def modeEndSpec (q d : S → ℝ) (μ : ℝ) : Module.End ℂ (N.modeSpaceSpec q μ) := by
  have jumpPair_sum (q x : S → ℝ) (e : I) :
      N.jumpPairSpec q x e = ∑ i, x i * N.scaledChange q e i := by
    unfold jumpPairSpec complexPairSpec scaledChange
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have pair_sum (q x : S → ℝ) (c : I → ℝ) :
      ∑ i, x i * (∑ e, c e * N.scaledChange q e i) =
        ∑ e, c e * N.jumpPairSpec q x e := by
    simp only [Finset.mul_sum, jumpPair_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have reactionOp_image (q x : S → ℝ) : N.meanModeSpec q (N.reactionOpSpec q x) := by
    intro w hw
    unfold reactionOpSpec
    rw [pair_sum]
    exact Finset.sum_eq_zero fun e _ => by rw [hw e, mul_zero]
  have complexBlock_real {q d : S → ℝ} {μ : ℝ} (z : S → ℂ) (i : S) :
      (N.complexBlockSpec q d μ z i).re =
        N.reactionOpSpec q (fun j => (z j).re) i - μ * d i * (z i).re := by
    simp [complexBlockSpec, reactionOpSpec, complexPairSpec, Complex.re_sum, Complex.mul_re, Complex.mul_im]
  have complexBlock_imaginary {q d : S → ℝ} {μ : ℝ} (z : S → ℂ) (i : S) :
      (N.complexBlockSpec q d μ z i).im =
        N.reactionOpSpec q (fun j => (z j).im) i - μ * d i * (z i).im := by
    simp [complexBlockSpec, reactionOpSpec, complexPairSpec, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  have complexBlock_mem_modeSpace (q d : S → ℝ) (μ : ℝ) (z : S → ℂ) :
      N.complexBlockSpec q d μ z ∈ N.modeSpaceSpec q μ := by
    intro h
    simp only [complexBlock_real,complexBlock_imaginary,h,zero_mul,sub_zero]
    exact ⟨reactionOp_image q _,reactionOp_image q _⟩
  exact (N.complexBlockSpec q d μ).restrict (p := N.modeSpaceSpec q μ)
    (fun z _ => complexBlock_mem_modeSpace q d μ z)

end
end Network
namespace Entry
noncomputable section
variable {n : ℕ} {U : Set (Fin n → ℝ)}

section
variable (U : Set (Fin n → ℝ))

/-- Real square-integrable functions with normalized spatial volume. -/
abbrev DomainL2Spec := Lp ℝ 2 (domainMeasure U)

/-- Hilbert product of one value and its spatial derivative components. -/
abbrev JetL2Spec := WithLp 2 (DomainL2Spec U × PiLp 2 (fun _ : Fin n => DomainL2Spec U))

/-- Restrict the value projection to a subspace of the jet space. -/
def restrictJetValueSpec (P : Submodule ℝ (JetL2Spec U)) : P →L[ℝ] DomainL2Spec U :=
  (WithLp.fstL 2 ℝ _ _).comp P.subtypeL

/-- Values and first derivatives of ambient C¹ functions. -/
def smoothJetSetSpec : Set (JetL2Spec U) := {v | ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f ∧
    v.fst =ᵐ[domainMeasure U] f ∧
    ∀ i, v.snd i =ᵐ[domainMeasure U] (fun x => coordGradient f x i)}

theorem jetZero : (0 : JetL2Spec U) ∈ smoothJetSetSpec U := by
    refine ⟨0,contDiff_const,Lp.coeFn_zero ℝ 2 (domainMeasure U),fun i => ?_⟩
    change ⇑(0 : DomainL2Spec U) =ᵐ[domainMeasure U] _
    simp [coordGradient]
    exact Lp.coeFn_zero ℝ 2 (domainMeasure U)

theorem jetAdd {v w : JetL2Spec U} : v ∈ smoothJetSetSpec U → w ∈ smoothJetSetSpec U → v+w ∈ smoothJetSetSpec U := by
    rintro ⟨f,hf,a,b⟩ ⟨g,hg,c,d⟩
    refine ⟨f+g,hf.add hg,(Lp.coeFn_add v.fst w.fst).trans (a.add c),fun i => ?_⟩
    refine (Lp.coeFn_add (v.snd i) (w.snd i)).trans (((b i).add (d i)).trans ?_)
    apply Eventually.of_forall
    intro x
    simp [coordGradient,fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]

theorem jetScale (r : ℝ) {v : JetL2Spec U} : v ∈ smoothJetSetSpec U → r • v ∈ smoothJetSetSpec U := by
    rintro ⟨f,hf,a,b⟩
    refine ⟨r • f,hf.const_smul r,(Lp.coeFn_smul r v.fst).trans (a.const_smul r),fun i => ?_⟩
    refine (Lp.coeFn_smul r (v.snd i)).trans (((b i).const_smul r).trans ?_)
    apply Eventually.of_forall
    intro x
    simp [coordGradient,fderiv_const_smul (hf.differentiable one_ne_zero x)]

/-- Ambient C¹ jets whose values and coordinate derivatives are square integrable. -/
def smoothJetsSpec : Submodule ℝ (JetL2Spec U) where
  carrier := smoothJetSetSpec U
  zero_mem' := jetZero U
  add_mem' := jetAdd U
  smul_mem' := jetScale U

/-- The closed graph giving the Neumann form domain its Hilbert norm. -/
def neumannFormSpec : Submodule ℝ (JetL2Spec U) := (smoothJetsSpec U).topologicalClosure

/-- Forget the derivative components. -/
def formInclusionSpec : neumannFormSpec U →L[ℝ] DomainL2Spec U :=
  restrictJetValueSpec U (neumannFormSpec U)

end

/-- The form representatives retain the gradients. Indexing by finite
sublevel sets avoids any choice of order within repeated eigenvalues. -/
structure SpectralBasis (U : Set (Fin n → ℝ)) where
  ι : Type
  e : HilbertBasis ι ℝ (DomainL2Spec U)
  μ : ι → ℝ
  w : ι → neumannFormSpec U
  nonneg : ∀ i, 0 ≤ μ i
  value : ∀ i, formInclusionSpec U (w i) = e i
  weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (formInclusionSpec U v)
  finite : ∀ M : ℝ, {i | μ i ≤ M}.Finite
  zero : ι
  freq_zero : μ zero = 0
  constant : ∃ c : ℝ, |c| = 1 ∧ ⇑(e zero) =ᵐ[domainMeasure U] fun _ => c
  others : ∀ i, i ≠ zero → μ i ≠ 0 ∧ (∫ x, e i x ∂domainMeasure U) = 0

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The least stabilized kernel exponent, or equivalently the size
of the largest Jordan block at c in finite dimension. -/
noncomputable def jordanSize (A : Module.End ℂ V) (c : ℂ) : ℕ :=
  A.maxGenEigenspaceIndex c

end
variable {S E : Type*} [Fintype S]
namespace SpectralBasis
variable (N : Network S E) (q : S → ℝ) (b : SpectralBasis U)

/-- Sign of the normalized constant eigenfunction. -/
noncomputable def orientationSpec := b.constant.choose

/-- The zero eigenvector has arbitrary sign. Its projected coefficient
is oriented to the constant function one. -/
noncomputable def coordinateMapSpec (j : b.ι) : (S → ℝ) →ₗ[ℝ] (S → ℝ) := by
  classical
  exact if j = b.zero then b.orientationSpec • N.meanProjectionSpec q else LinearMap.id

/-- Choose the sign that orients the constant eigenfunction toward one. -/
noncomputable def shapeSignSpec (j : b.ι) : ℝ := by
  classical
  exact if j = b.zero then b.orientationSpec else 1

/-- Single normalized Neumann perturbation in entropy coordinates. -/
noncomputable def seedDataSpec (q : S → ℝ) (j : b.ι) (x : S → ℝ) (a : ℝ)
    (z : Fin n → ℝ) (i : S) :=
  q i + √(q i)*(b.e j z * (b.shapeSignSpec j * (a*x i)))

end SpectralBasis
variable [Fintype E]

/-- The degree is one less than the maximal Jordan size among the slow blocks.
The band contains every mode on the spectral boundary. -/
def SpectralBand (N : Network S E) (q d : S → ℝ) (b : SpectralBasis U)
    (s : Finset b.ι) (ρ : ℝ) (k : ℕ) : Prop :=
  b.zero ∈ s ∧ 0 < ρ ∧
  (∀ i, ∀ z ∈ N.modeSpectrumSpec q d (b.μ i), ρ ≤ -z.re) ∧
  (∀ i, ∀ z ∈ N.modeSpectrumSpec q d (b.μ i), z.re = -ρ →
    i ∈ s ∧ jordanSize (N.modeEndSpec q d (b.μ i)) z ≤ k+1) ∧
  ∃ i ∈ s, ∃ z ∈ N.modeSpectrumSpec q d (b.μ i), z.re = -ρ ∧
    jordanSize (N.modeEndSpec q d (b.μ i)) z = k+1

/-- Matching late-time lower bounds in L¹ and entropy for every continuous representative. -/
def AttainsRateSpec (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (ρ : ℝ) (k : ℕ) : Prop :=
  ∃ R C D : ℝ, 0 < R ∧ 0 < C ∧ 0 < D ∧
    ∀ v, f.RepresentsSpec U v → ∀ t ≥ R,
      C*((1+t)^k*exp (-ρ*t)) ≤ (∑ i, ∫ x, |v i t x-q i| ∂domainMeasure U) ∧
      D*((1+t)^(2*k)*exp (-(2*ρ)*t)) ≤
        ∫ x, entropy q (fun i => v i t x) ∂domainMeasure U

end

end Entry
end SpatialRDAttractor

namespace SpatialRelaxation

open SpatialRDAttractor SpatialRDAttractor.Entry SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi Z B γ : ℝ} {q d r : S → ℝ} {M : Set (S → ℝ)} {f : SpatialFlow S n}
    {u₀ : (Fin n → ℝ) → S → ℝ}
    {u V : ℝ → (Fin n → ℝ) → S → ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}

/-- **Theorem 1.1, existence.** Prescribe a measurable uniformly elliptic tensor and
a bounded drift annihilating ambient gradients. For unseeded data a solution
can be chosen to remain on a proper closed face. -/
theorem prescribed_existence (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi)
    (ma : Measurable (Function.uncurry A))
    (ell : ∀ T, ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z.1 z.2))
    (mb : Measurable (Function.uncurry b))
    (hb : ∀ t ≥ 0, ∀ x ∈ U, ∀ k, |b t x k| ≤ Z)
    (div : ∀ t ≥ 0, ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∑ k, ∫ x, b t x k * coordGradient f x k ∂domainMeasure U) = 0)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U)) :
    let m := fun i => ∫ x, u₀ x i ∂domainMeasure U
    let P := N.closure {i | 0 < m i}
    ∃ u p, TrajectoryData (domainMeasure U) N A b u₀ u p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
      RootGradientLawSpec (SobolevGradientSpec (domainMeasure U)) u p ∧
      (¬ N.Seeded m → P ≠ univ ∧ N.ClosedSupport P ∧
        (∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u₀ x i = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u t x i = 0)) := by
  sorry

/-- **Theorem 1.1, seeded data.** The compatible positive equilibrium is unique.
Every solution converges to it in entropy and L¹ at ordinary times on
its continuous representative and at almost every late time on the raw profile. -/
theorem seeded_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    {r : S → ℝ} (hr : N.Balanced r) (hl : 0 < lo) (hh : 0 < hi)
    (data : TrajectoryData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i)
    (fin : Integrable (fun x => entropy r (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i)
    (grad : RootGradientLawSpec (SobolevGradientSpec (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U)
    (hs : N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U)) :
    let m := fun i => ∫ x, f.initial x i ∂domainMeasure U
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      (∀ u, (∀ i, 0 < u i) → N.SameClass u m → N.field u = 0 → u = q) ∧
      (∃ v, f.RepresentsSpec U v ∧
        (∀ w, f.RepresentsSpec U w → ∀ i, ∀ t ≥ (0:ℝ), v i t = w i t) ∧
        Tendsto (fun t => ∫ x, entropy q (fun i => v i t x) ∂domainMeasure U) atTop (𝓝 0) ∧
        Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ᵐ t : ℝ, T ≤ t → SliceSpec U (f.u t) ∧ f.energy U q t < ε ∧ f.distanceTo U q t < ε := by
  sorry

/-- **Theorem 1.1, eventual support.** After stabilization, the restart mean
selects the unique equilibrium in the active class. The support may exceed
the least closed support of the initial data. -/
theorem active_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hr : N.Balanced r) (hl : 0 < lo) (hh : 0 < hi)
    (data : TrajectoryData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i)
    (fin : Integrable (fun x => entropy r (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i)
    (grad : RootGradientLawSpec (SobolevGradientSpec (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U) :
    ∃ v, f.RepresentsSpec U v ∧
      (∀ w, f.RepresentsSpec U w → ∀ i, ∀ t ≥ (0:ℝ), v i t = w i t) ∧
      ∃ P : Set S, N.ClosedSupport P ∧
      N.closure {i | 0 < ∫ x, f.initial x i ∂domainMeasure U} ⊆ P ∧
      ∃ T a : ℝ, 0 < T ∧ T < a ∧
      (∀ᵐ t : ℝ, T ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u t x i ↔ i ∈ P) ∧
      (∀ i, ⇑(v i a) =ᵐ[domainMeasure U] fun x => f.u a x i) ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u a x i ↔ i ∈ P) ∧
      ∃ q, FaceEquilibrium N P (fun i => ∫ x, f.u a x i ∂domainMeasure U) q ∧
        (∀ y, FaceEquilibrium N P (fun i => ∫ x, f.u a x i ∂domainMeasure U) y → y = q) ∧
        Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0) := by
  sorry

/-- **Theorem 1.2.** For each fixed admissible tensor and drift, a common
positive seed margin is necessary and sufficient separately for uniform
entropy relaxation and uniform L¹ convergence over the given means. -/
theorem prescribed_criterion (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi)
    (ma : Measurable (Function.uncurry A))
    (ell : ∀ T, ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z.1 z.2))
    (mb : Measurable (Function.uncurry b))
    (hb : ∀ t ≥ 0, ∀ x ∈ U, ∀ k, |b t x k| ≤ Z)
    (div : ∀ t ≥ 0, ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∑ k, ∫ x, b t x k * coordGradient f x k ∂domainMeasure U) = 0)
    (hb₀ : 0 ≤ B)
    (hm : ∀ m ∈ M, (∀ i, 0 ≤ m i) ∧ N.SameClass m q ∧ entropy q m ≤ B) :
    let coef := fun f : SpatialFlow S n => f.A = A ∧ f.b = b
    (SeedMargin N M ↔ UniformFamilySpec U N q lo hi B M coef (fun e _ => e)) ∧
    (SeedMargin N M ↔ UniformFamilySpec U N q lo hi B M coef (fun _ l => l)) := by
  sorry

/-- **Theorem 1.2, common time.** With a common positive seed margin and
entropy budget, one time works for both errors and every admitted trajectory,
including varying coefficients. No common drift bound enters that time. -/
theorem uniform_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ w : SpatialFlow S n, w.Admissible U N q lo hi B → w.Margin U N γ →
      w.DriftBound U → (∃ v, w.RepresentsSpec U v) ∧
      ∀ v, w.RepresentsSpec U v → ∀ t ≥ T, TailBoundSpec U q v t ε := by
  sorry

/-- **Section 5.1, static entropy rate.** The limiting static quotient gives an exponential
entropy bound and half the exponent in L¹. For arbitrary tensors use the
ellipticity floor in the quotient. Diagonal diffusion permits its actual values. -/
theorem tensor_exponential [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i) :
    ∃ l : ℝ, 0 < l ∧ StaticQuotientSpec U N q d l ∧
    ∀ B : ℝ, 0 ≤ B → ∀ γ : ℝ, 0 < γ →
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n,
      f.Admissible U N q lo hi B → f.Margin U N γ → f.DriftBound U →
      (f.A = (fun _ _ => spatialDiagonal n d) ∨ d = (fun _ => lo)) →
      f.HasEnvelopeSpec U q (l/2) 0 C D 1 := by
  sorry

/-- **Theorem 5.1, upper bounds.** For fixed diagonal diffusion without drift, the slowest compatible
Neumann modes and their largest Jordan blocks determine a common upper
envelope. It is uniform for a fixed seed margin and scales with the
amplitude of sufficiently small perturbations. -/
theorem sharp_envelope [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : SpectralBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ) (δ : ℝ),
    SpectralBand N q d b s ρ k ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ B : ℝ, 0 ≤ B →
    (∀ γ : ℝ, 0 < γ → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n,
      f.Admissible U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      f.Margin U N γ → f.HasEnvelopeSpec U q ρ k C D 1) ∧
    (∀ f : SpatialFlow S n, f.Admissible U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U) →
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ f.HasEnvelopeSpec U q ρ k C D 1) ∧
    (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n, f.Admissible U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε^2 ≤ δ →
      (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ ε^2 →
      f.HasEnvelopeSpec U q ρ k C D ε) := by
  sorry

/-- **Theorem 5.1, sharpness.** A single Neumann mode gives arbitrarily small positive perturbations
attaining the spectral exponent and polynomial degree. Solutions exist
for these traces and all admitted solutions with these traces and
coefficients obey matching upper and lower bounds. -/
theorem sharp_attainment [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
 :
    ∃ (b : SpectralBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
    SpectralBand N q d b s ρ k ∧
    ∃ (j : b.ι) (x : S → ℝ) (δ K W C D : ℝ), j ∈ s ∧ x ≠ 0 ∧
    0 < δ ∧ 0 < K ∧ 0 < W ∧ 0 < C ∧ 0 < D ∧
    ∀ a : ℝ, 0 < a → a ≤ δ →
      let u := b.seedDataSpec q j x a
      Measurable u ∧ (∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i ∧ |u z i-q i| ≤ a*K) ∧
      N.SameClass (fun i => ∫ z, u z i ∂domainMeasure U) q ∧
      Integrable (fun z => entropy q (u z)) (domainMeasure U) ∧
      (∫ z, entropy q (u z) ∂domainMeasure U) ≤ (W*a)^2 ∧ (W*a)^2 ≤ 1 ∧
      b.coordinateMapSpec N q j (fun i =>
        ∫ z, b.e j z * ((u z i-q i)/√(q i)) ∂domainMeasure U) = a • x ∧
      (∃ f : SpatialFlow S n, f.initial = u ∧ f.Admissible U N q lo hi 1 ∧
        f.b = 0 ∧ f.A = (fun _ _ => spatialDiagonal n d) ∧
        f.HasEnvelopeSpec U q ρ k C D (W*a) ∧ AttainsRateSpec f U q ρ k) ∧
      ∀ f : SpatialFlow S n, f.initial = u → f.Admissible U N q lo hi 1 →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      f.HasEnvelopeSpec U q ρ k C D (W*a) ∧ AttainsRateSpec f U q ρ k := by
  sorry

/-- **Classical consequence of Theorems 1.1 and 5.1.** Start strictly positive
on the closure and assume the scalar Neumann Green identities and regularity
in GreenSolution. The original concentrations converge in entropy and L¹ to the
unique compatible positive equilibrium. A global range bound also gives the
spectral upper bound pointwise from time one, without a positive lower bound. -/
theorem classical_green_sup [Nonempty S] (hn : 0 < n)
    (h : GreenSolution U N d u V)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (init : ∀ x ∈ closure U, ∀ i, 0 < u 0 x i) :
    let m := fun i => ∫ x, u 0 x i ∂domainMeasure U
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      (∀ y, (∀ i, 0 < y i) → N.SameClass y m → N.field y = 0 → y = q) ∧
      Tendsto (fun t => ∫ x, entropy q (u t x) ∂domainMeasure U) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ i, ∫ x, |u t x i - q i| ∂domainMeasure U) atTop (𝓝 0) ∧
      ∃ (b : SpectralBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
        SpectralBand N q d b s ρ k ∧
        ∀ R : ℝ, 0 < R → (∀ t ≥ (0:ℝ), ∀ x ∈ U, ‖u t x‖ ≤ R) →
        ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, ∀ i,
          |u t x i-q i| ≤ M*((1+t)^k*exp (-ρ*t)) := by
  sorry

end SpatialRelaxation
