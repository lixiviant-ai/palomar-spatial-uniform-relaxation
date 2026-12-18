module

public import SpatialRelaxation.JordanVariation
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V)

theorem jordanOperator_zero (x : V) : jordanOperator A 0 x = x := by
  rw [jordanOperator_apply,jordanFlow_initial]

theorem jordanPart_mem (c : ℂ) (t : ℝ) (x : V) :
    jordanPart A c t x ∈ A.maxGenEigenspace c := by
  apply Submodule.sum_mem
  intro m _
  apply Submodule.smul_mem
  have cm : Commute A (A-c • 1) := by
    unfold Commute SemiconjBy
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  exact Module.End.mapsTo_maxGenEigenspace_of_comm (cm.pow_right m) c (jordanProj_mem A c x)

theorem jordanOperator_comm (t : ℝ) (x : V) :
    jordanOperator A t (A x) = A (jordanOperator A t x) := by
  simp only [jordanOperator_apply,jordanFlow,jordanPart,map_sum,map_smul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
  have cm : Commute A (A-c • 1) := by
    unfold Commute SemiconjBy
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  have proj : jordanProj A c (A x) = A (jordanProj A c x) :=
    DFunLike.congr_fun (jordan_commute A c).eq x
  rw [proj]
  exact congrArg (fun v : V => jordanCoeff c m t • v)
    (DFunLike.congr_fun (cm.pow_right m).symm.eq (jordanProj A c x))

theorem jordanOperator_add (s t : ℝ) (x : V) :
    jordanOperator A s (jordanOperator A t x) = jordanOperator A (s+t) x := by
  let y := fun u => jordanOperator A u x
  let f := fun u => jordanOperator A (s+t-u) (y u)
  have df (u : ℝ) : HasDerivAt f 0 u := by
    have hy : HasDerivAt y (A (y u) + 0) u := by
      rw [add_zero,show A (y u) = jordanOperator A u (A x) from (jordanOperator_comm A u x).symm]
      simpa only [y,jordanOperator_apply] using jordanFlow_deriv A x u
    simpa only [map_zero,f] using jordan_backward A (s+t) hy
  have e := is_const_of_deriv_eq_zero (fun u => (df u).differentiableAt)
    (fun u => (df u).deriv) t 0
  simpa only [f,y,add_sub_cancel_right,sub_zero,jordanOperator_zero] using e

noncomputable def primary (c : ℂ) : V →L[ℝ] V :=
  (LinearMap.toContinuousLinearMap (jordanProj A c)).restrictScalars ℝ

theorem primary_left {c : ℂ} (hc : c ∈ jordanSpectrum A) (t : ℝ) (x : V) :
    primary A c (jordanOperator A t x) = jordanPart A c t x := by
  change jordanProj A c _ = _
  rw [jordanOperator_apply,jordanFlow,map_sum,Finset.sum_eq_single_of_mem c hc]
  · exact jordanProj_same A (jordanPart_mem A c t x)
  exact fun z _ hz => jordanProj_other A hz (jordanPart_mem A z t x)

theorem primary_right {c : ℂ} (hc : c ∈ jordanSpectrum A) (t : ℝ) (x : V) :
    jordanOperator A t (primary A c x) = jordanPart A c t x := by
  change jordanOperator A t (jordanProj A c x) = _
  rw [jordanOperator_apply,jordanFlow,Finset.sum_eq_single_of_mem c hc]
  · unfold jordanPart
    rw [jordanProj_same A (jordanProj_mem A c x)]
  intro z _ hz
  simp [jordanPart,jordanProj_other A (Ne.symm hz) (jordanProj_mem A c x)]

end SpatialRDAttractor.Entry

