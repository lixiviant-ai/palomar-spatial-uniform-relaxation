module

public import SpatialRelaxation.SpectralMinimum
public import Mathlib.LinearAlgebra.Projection

@[expose] public section
namespace SpatialRDAttractor.Entry
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V)

def jordanSpectrum : Finset ℂ := A.finite_hasEigenvalue.toFinset

@[simp] theorem jordan_mem {c : ℂ} : c ∈ jordanSpectrum A ↔ A.HasEigenvalue c :=
  Set.Finite.mem_toFinset _

theorem jordan_compl (c : ℂ) :
    IsCompl (A.maxGenEigenspace c) (⨆ z, ⨆ _ : z ≠ c, A.maxGenEigenspace z) := by
  refine ⟨A.independent_maxGenEigenspace c, codisjoint_iff.mpr ?_⟩
  apply top_unique
  rw [← A.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun z => ?_
  by_cases h : z = c
  · subst z; exact le_sup_left
  exact le_sup_of_le_right (le_iSup₂_of_le z h le_rfl)

def jordanProj (c : ℂ) : Module.End ℂ V :=
  (A.maxGenEigenspace c).projection _ (jordan_compl A c)

theorem jordanProj_mem (c : ℂ) (x : V) : jordanProj A c x ∈ A.maxGenEigenspace c :=
  Submodule.projection_apply_mem (jordan_compl A c) x

theorem jordanProj_same {c : ℂ} {x : V} (hx : x ∈ A.maxGenEigenspace c) :
    jordanProj A c x = x :=
  Submodule.projection_apply_of_mem_left (jordan_compl A c) hx

theorem jordanProj_other {c z : ℂ} {x : V} (h : z ≠ c) (hx : x ∈ A.maxGenEigenspace z) :
    jordanProj A c x = 0 :=
  Submodule.projection_apply_of_mem_right (jordan_compl A c)
    ((le_iSup₂_of_le z h le_rfl : A.maxGenEigenspace z ≤
      ⨆ y, ⨆ _ : y ≠ c, A.maxGenEigenspace y) hx)

theorem jordan_ext (F G : Module.End ℂ V)
    (h : ∀ c ∈ jordanSpectrum A, ∀ x ∈ A.maxGenEigenspace c, F x = G x) : F = G := by
  have u : ⊤ ≤ LinearMap.ker (F-G) := by
    rw [← A.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun c x hx => ?_
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    by_cases he : A.HasEigenvalue c
    · exact h c ((jordan_mem A).mpr he) x hx
    have bot : A.maxGenEigenspace c = ⊥ := by
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
      exact not_ne_iff.mp fun hn => he (Module.End.hasEigenvalue_of_hasGenEigenvalue hn)
    rw [bot,Submodule.mem_bot] at hx
    simp [hx]
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique u))

theorem jordan_sum (x : V) : ∑ c ∈ jordanSpectrum A, jordanProj A c x = x := by
  have e : (∑ c ∈ jordanSpectrum A, jordanProj A c) = LinearMap.id := by
    apply jordan_ext A
    intro c hc v hv
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem c hc,jordanProj_same A hv]
    · rfl
    exact fun z _ hz => jordanProj_other A (Ne.symm hz) hv
  rw [← LinearMap.sum_apply,e]
  rfl

theorem jordan_commute (c : ℂ) : Commute (jordanProj A c) A := by
  unfold Commute SemiconjBy
  apply jordan_ext A
  intro z _ x hx
  have ha := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) z hx
  rw [Module.End.mul_apply,Module.End.mul_apply]
  by_cases h : z = c
  · subst z; rw [jordanProj_same A ha,jordanProj_same A hx]
  rw [jordanProj_other A h ha,jordanProj_other A h hx,map_zero]

end
end SpatialRDAttractor.Entry

