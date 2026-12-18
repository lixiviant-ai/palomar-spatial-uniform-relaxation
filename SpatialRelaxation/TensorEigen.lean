module

public import SpatialRelaxation.TensorBoundCore
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Ring

/-! Orthogonal direction frames for the individual species tensors. -/

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*} {lo hi : ℝ} {A : S → Fin n → Fin n → ℝ}

/-- The basis may be chosen separately for each species at each point.
No measurable choice of these bases is required. -/
theorem Elliptic.eigen (h : Elliptic lo hi A) (a : S) :
    ∃ (e : Fin n → Fin n → ℝ) (v : Fin n → ℝ),
      (∀ l, lo ≤ v l ∧ v l ≤ hi) ∧
      (∀ j k, ∑ l, e l j * e l k = if j = k then 1 else 0) ∧
      ∀ j k, A a j k = ∑ l, v l * e l j * e l k := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (A a)
  have sym : M.IsHermitian := by
    ext j k
    simpa [M] using h.symm a k j
  let e := fun l j => sym.eigenvectorBasis l j
  have orth (j k : Fin n) : ∑ l, e l j * e l k = if j = k then 1 else 0 := by
    have eq := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j k)
      (Unitary.coe_mul_star_self sym.eigenvectorUnitary)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, e] using eq
  have norm (l : Fin n) : ∑ k, e l k ^ 2 = 1 := by
    have eq := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B l l)
      (Unitary.coe_star_mul_self sym.eigenvectorUnitary)
    simpa [Matrix.mul_apply, Matrix.star_apply, e, sq] using eq
  have ev (l j : Fin n) : ∑ r, A a j r * e l r = sym.eigenvalues l * e l j :=
    congrFun (sym.mulVec_eigenvectorBasis l) j
  refine ⟨e, sym.eigenvalues, ?_, orth, ?_⟩
  · intro l
    have q : (∑ j, e l j * ∑ r, A a j r * e l r) = sym.eigenvalues l := by
      simp_rw [ev]
      calc
        _ = ∑ j, sym.eigenvalues l * e l j ^ 2 := Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [← Finset.mul_sum,norm l,mul_one]
    simpa only [q,norm,mul_one] using And.intro (h.lower a (e l)) (h.upper a (e l))
  intro j k
  simp_rw [← ev, Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orth]
  simp
end SpatialRDAttractor.Entry
