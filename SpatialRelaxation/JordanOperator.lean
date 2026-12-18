module

public import SpatialRelaxation.JordanFlow

@[expose] public section
namespace SpatialRDAttractor.Entry
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V)

def jordanOperator (t : ℝ) : V →L[ℝ] V :=
  ∑ c ∈ jordanSpectrum A, ∑ m ∈ Finset.range (jordanSize A c),
    jordanCoeff c m t • (LinearMap.toContinuousLinearMap
      (((A - c • 1)^m) * jordanProj A c)).restrictScalars ℝ

theorem jordanOperator_apply (t : ℝ) (x : V) :
    jordanOperator A t x = jordanFlow A t x := by
  simp [jordanOperator,jordanFlow,jordanPart,Module.End.mul_apply]

theorem jordanOperator_diff (t : ℝ) : DifferentiableAt ℝ (jordanOperator A) t := by
  unfold jordanOperator
  exact DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun m _ =>
    (jordanCoeff_deriv c m t).differentiableAt.smul (differentiableAt_const _)

theorem jordanOperator_deriv (t : ℝ) (x : V) :
    deriv (jordanOperator A) t x = jordanOperator A t (A x) := by
  have e := (jordanOperator_diff A t).hasDerivAt.clm_apply (hasDerivAt_const t x)
  simp only [map_zero,add_zero,jordanOperator_apply] at e
  rw [jordanOperator_apply]
  exact e.unique (jordanFlow_deriv A x t)

/-- Variation of constants before integration, with a fixed terminal time T. -/
theorem jordan_backward {y : ℝ → V} {v : V} {t : ℝ} (T : ℝ)
    (hy : HasDerivAt y (A (y t) + v) t) :
    HasDerivAt (fun s => jordanOperator A (T-s) (y s)) (jordanOperator A (T-t) v) t := by
  have d := (jordanOperator_diff A (T-t)).hasDerivAt.scomp t ((hasDerivAt_id' t).const_sub T)
  have e := d.clm_apply hy
  simpa [jordanOperator_deriv,map_add] using e

end
end SpatialRDAttractor.Entry

