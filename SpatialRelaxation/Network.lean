module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SpatialRDAttractor

/-! ## Finite mass-action kinetics -/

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
end SpatialRDAttractor
