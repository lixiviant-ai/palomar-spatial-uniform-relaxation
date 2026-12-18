module

public import SpatialRelaxation.JordanSum
public import SpatialRelaxation.JordanCoefficient
public import SpatialRelaxation.JordanShift
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V)

def jordanPart (c : ℂ) (t : ℝ) (x : V) :=
  ∑ m ∈ Finset.range (jordanSize A c), jordanCoeff c m t •
    (((A - c • 1)^m) (jordanProj A c x))

def jordanFlow (t : ℝ) (x : V) :=
  ∑ c ∈ jordanSpectrum A, jordanPart A c t x

theorem jordanPart_initial {c : ℂ} (hc : c ∈ jordanSpectrum A) (x : V) :
    jordanPart A c 0 x = jordanProj A c x := by
  have p := jordanSize_pos ((jordan_mem A).mp hc)
  unfold jordanPart
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr p)]
  · simp [jordanCoeff_zero]
  intro m _ hm
  simp [jordanCoeff_zero,hm]

theorem jordanFlow_initial (x : V) : jordanFlow A 0 x = x :=
  (Finset.sum_congr rfl fun _ h => jordanPart_initial A h x).trans (jordan_sum A x)

theorem jordanPart_deriv {c : ℂ} (hc : c ∈ jordanSpectrum A) (x : V) (t : ℝ) :
    HasDerivAt (fun s => jordanPart A c s x) (jordanPart A c t (A x)) t := by
  have e : jordanProj A c (A x) = A (jordanProj A c x) :=
    DFunLike.congr_fun (jordan_commute A c).eq x
  unfold jordanPart
  rw [e,← jordan_shift A c (jordanProj A c x) (jordanSize A c)
    (jordanSize_pos ((jordan_mem A).mp hc)) (jordanSize_kill (jordanProj_mem A c x))
    (fun m => jordanCoeff c m t)]
  exact HasDerivAt.fun_sum fun m _ => (jordanCoeff_deriv c m t).smul_const _

theorem jordanFlow_deriv (x : V) (t : ℝ) :
    HasDerivAt (fun s => jordanFlow A s x) (jordanFlow A t (A x)) t :=
  HasDerivAt.fun_sum fun _ hc => jordanPart_deriv A hc x t

end
end SpatialRDAttractor.Entry

