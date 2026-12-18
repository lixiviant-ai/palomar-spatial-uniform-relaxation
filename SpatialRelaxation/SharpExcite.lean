module

public import SpatialRelaxation.SlowExpansion

@[expose] public section
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} {ρ L K : ℝ} {c : ℂ} {k : ℕ} {x : V}

theorem jordanProj_slowProject (hc : c ∈ jordanSpectrum A) (hr : c.re = -ρ) (y : V) :
    jordanProj A c (slowProject A ρ y) = jordanProj A c y := by
  unfold slowProject
  rw [map_sum,Finset.sum_eq_single_of_mem c hc,ite_eq_left hr]
  · exact jordanProj_same A (jordanProj_mem A c y)
  intro z _ hz
  split
  · exact jordanProj_other A hz (jordanProj_mem A z y)
  exact map_zero _

/-- The highest chain component persists through both quadratic errors,
even when other spectral components are present in the initial vector. -/
theorem sharp_excite (hc : c ∈ jordanSpectrum A) (hr : c.re = -ρ)
    (hx : ((A-c • 1)^k) (jordanProj A c x) ≠ 0) (lp : 0 < L) (kp : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ) (y w : V), 0 < ε → ε ≤ δ →
      ‖y - ε • x‖ ≤ K*ε^2 → ‖w - slowProject A ρ y‖ ≤ L*ε^2 →
      ((A-c • 1)^k) (jordanProj A c w) ≠ 0 := by
  let F : V →L[ℝ] V :=
    (LinearMap.toContinuousLinearMap (((A-c • 1)^k).comp (jordanProj A c))).restrictScalars ℝ
  have fx : 0 < ‖F x‖ := norm_pos_iff.mpr hx
  let D := ‖F‖*(L+K)+1
  have dp : 0 < D := by unfold D; positivity
  refine ⟨‖F x‖/(2*D),by positivity,?_⟩
  intro ε y w ep small hy hw bad
  have fw : F w = 0 := bad
  have fy : F (slowProject A ρ y) = F y :=
    congrArg (fun u : V => ((A-c • 1)^k) u) (jordanProj_slowProject hc hr y)
  have a := (F.le_opNorm (w - slowProject A ρ y)).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have b := (F.le_opNorm (y - ε • x)).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  rw [map_sub,fw,fy] at a
  rw [map_sub,map_smul] at b
  have bound := (norm_add_le (0-F y) (F y - ε • F x)).trans (add_le_add a b)
  rw [sub_add_sub_cancel,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ep] at bound
  have lt : ‖F‖*(L+K)*ε < ‖F x‖ := by
    have le := (le_div_iff₀ (by positivity : 0 < 2*D)).mp small
    unfold D at le
    linarith only [le,ep,fx]
  linarith only [bound,mul_lt_mul_of_pos_left lt ep]

end SpatialRDAttractor.Entry

