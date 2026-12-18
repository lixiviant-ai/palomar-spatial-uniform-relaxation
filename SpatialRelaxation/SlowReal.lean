module

public import SpatialRelaxation.SlowGroup
public import SpatialRelaxation.JordanRestriction

/-! Conjugate pairs of primary projections for the real modal operator. -/

@[expose] public section

open scoped ComplexConjugate

namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S]

noncomputable def modeConj (N : Network S E) (q : S → ℝ) (μ : ℝ) :
    N.modeSpace q μ →L[ℝ] N.modeSpace q μ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ⟨fun j => conj (z.val j), by
      rw [N.mem_modeSpace]
      intro h
      obtain ⟨a,b⟩ := (N.mem_modeSpace q μ z.val).mp z.property h
      refine ⟨a,?_⟩
      intro v hv
      simp only [Complex.conj_im,mul_neg,Finset.sum_neg_distrib,b v hv,neg_zero]⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      funext i
      exact map_add (conj : ℂ →+* ℂ) (x.val i) (y.val i)
    map_smul' := by
      intro a x
      apply Subtype.ext
      funext i
      change conj (a • x.val i) = a • conj (x.val i)
      simp [Complex.real_smul] }

variable {N : Network S E} {q d : S → ℝ} {μ : ℝ}

theorem modeConj_apply (x : N.modeSpace q μ) (i : S) :
    (modeConj N q μ x).val i = conj (x.val i) := rfl

theorem modeConj_involutive (x : N.modeSpace q μ) :
    modeConj N q μ (modeConj N q μ x) = x := by
  apply Subtype.ext
  funext i
  simp [modeConj_apply]

theorem modeConj_smul (c : ℂ) (x : N.modeSpace q μ) :
    modeConj N q μ (c • x) = conj c • modeConj N q μ x := by
  apply Subtype.ext
  funext i
  change conj (c * x.val i) = conj c * conj (x.val i)
  exact map_mul _ _ _

variable [Fintype E]

theorem modeConj_end (d : S → ℝ) (x : N.modeSpace q μ) :
    modeConj N q μ (N.modeEnd q d μ x) = N.modeEnd q d μ (modeConj N q μ x) := by
  apply Subtype.ext
  funext i
  simp [modeConj_apply,N.modeEnd_apply,Network.complexBlock]

theorem modeConj_pow (d : S → ℝ) (c : ℂ) (k : ℕ) (x : N.modeSpace q μ) :
    modeConj N q μ (((N.modeEnd q d μ - c • 1)^k) x) =
      ((N.modeEnd q d μ - conj c • 1)^k) (modeConj N q μ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_sub,modeConj_end,modeConj_smul,ih]

theorem modeConj_maxGen {c : ℂ} {x : N.modeSpace q μ}
    (hx : x ∈ (N.modeEnd q d μ).maxGenEigenspace c) :
    modeConj N q μ x ∈ (N.modeEnd q d μ).maxGenEigenspace (conj c) := by
  obtain ⟨k,h⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k,?_⟩
  rw [← modeConj_pow,h,map_zero]

theorem jordanSpectrum_conj {c : ℂ} (hc : c ∈ jordanSpectrum (N.modeEnd q d μ)) :
    conj c ∈ jordanSpectrum (N.modeEnd q d μ) := by
  obtain ⟨x,hx⟩ := ((jordan_mem _).mp hc).exists_hasEigenvector
  have h : modeConj N q μ x ∈ (N.modeEnd q d μ).eigenspace (conj c) := by
    rw [Module.End.mem_eigenspace_iff,← modeConj_end,
      Module.End.mem_eigenspace_iff.mp hx.1,modeConj_smul]
  rw [jordan_mem,Module.End.hasEigenvalue_iff]
  intro eq
  rw [eq,Submodule.mem_bot] at h
  apply hx.2
  rw [← modeConj_involutive x,h,map_zero]

theorem primary_conj (d : S → ℝ) (c : ℂ) (x : N.modeSpace q μ) :
    modeConj N q μ (primary (N.modeEnd q d μ) c x) =
      primary (N.modeEnd q d μ) (conj c) (modeConj N q μ x) := by
  let A := N.modeEnd q d μ
  change modeConj N q μ (jordanProj A c x) = jordanProj A (conj c) (modeConj N q μ x)
  rw [← jordan_sum A x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hx := jordanProj_mem A z x
  have hy := modeConj_maxGen hx
  by_cases h : z = c
  · subst z
    rw [jordanProj_same A hx,jordanProj_same A hy]
  have hz : conj z ≠ conj c := by
    intro e
    exact h (by simpa using congrArg (conj : ℂ →+* ℂ) e)
  rw [jordanProj_other A h hx,map_zero,jordanProj_other A hz hy]

end SpatialRDAttractor.Entry

