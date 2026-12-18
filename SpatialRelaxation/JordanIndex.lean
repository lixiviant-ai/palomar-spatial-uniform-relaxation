module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The least stabilized kernel exponent, or equivalently the size
of the largest Jordan block at c in finite dimension. -/
noncomputable def jordanSize (A : Module.End ℂ V) (c : ℂ) : ℕ :=
  A.maxGenEigenspaceIndex c

variable {A : Module.End ℂ V} {c : ℂ}

theorem jordanSize_le {k : ℕ} (h : A.genEigenspace c k = A.maxGenEigenspace c) :
    jordanSize A c ≤ k := by
  unfold jordanSize
  apply Nat.sInf_le
  intro n hn
  change A.genEigenspace c k = A.genEigenspace c n
  exact le_antisymm ((A.genEigenspace c).monotone (by simpa using hn))
    (h.symm ▸ A.genEigenspace_le_maximal c n)

variable [FiniteDimensional ℂ V]

theorem jordanSize_eq (A : Module.End ℂ V) (c : ℂ) :
    A.genEigenspace c (jordanSize A c) = A.maxGenEigenspace c :=
  (A.maxGenEigenspace_eq c).symm

theorem jordanSize_kill {x : V} (hx : x ∈ A.maxGenEigenspace c) :
    ((A - c • 1) ^ jordanSize A c) x = 0 := by
  rw [← jordanSize_eq,Module.End.mem_genEigenspace_nat,LinearMap.mem_ker] at hx
  exact hx

theorem jordanSize_pos (h : A.HasEigenvalue c) : 0 < jordanSize A c := by
  by_contra! hn
  have e := (jordanSize_eq A c).symm
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,Module.End.genEigenspace_zero] at e
  exact (Module.End.hasEigenvalue_iff.mp h)
    (le_bot_iff.mp (Module.End.eigenspace_le_maxGenEigenspace.trans_eq e))

theorem jordanSize_witness (h : A.HasEigenvalue c) :
    ∃ x ∈ A.maxGenEigenspace c, ((A - c • 1) ^ (jordanSize A c - 1)) x ≠ 0 := by
  by_contra! bad
  have b : jordanSize A c ≤ jordanSize A c - 1 := by
    apply jordanSize_le
    refine le_antisymm (A.genEigenspace_le_maximal c _) ?_
    intro x hx
    rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker]
    exact bad x hx
  have p := jordanSize_pos h
  omega

end SpatialRDAttractor.Entry
