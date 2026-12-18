module

public import SpatialRelaxation.NeumannForm
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- Restrict an ambient space-time test to spatial slices. At the terminal
time the entire spatial slice vanishes, hence so does its gradient. -/
theorem euler_ambient_test {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {η : ℝ × (Fin n → ℝ) → ℝ} {T : ℝ}
    (sm : ContDiff ℝ ∞ η) (kg : HasCompactSupport η)
    (off : ∀ t ≥ T, ∀ x, η (t,x) = 0) :
    let a := fun t x (k : Fin n) => fderiv ℝ η (t,x) (0,Pi.single k 1)
    ∃ M L : ℝ, 0 ≤ M ∧ (∀ x, ContDiff ℝ 1 (fun t => η (t,x))) ∧
      (∀ t ≥ (0:ℝ), ∀ x, |η (t,x)| ≤ M) ∧
      (∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η (r,x)) t| ≤ L) ∧
      Continuous (Function.uncurry a) ∧
      (∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L) ∧
      (∀ t ≥ (0:ℝ), SobolevGradient (domainMeasure U) (fun x => η (t,x)) (a t)) ∧
      (∀ t ≥ T, (fun x => η (t,x)) = 0 ∧ a t = 0) ∧
      ∀ t x, deriv (fun r => η (r,x)) t = fderiv ℝ η (t,x) (1,0) := by
  intro a
  have s : ContDiff ℝ 1 η := sm.of_le (by simp)
  have cd := s.continuous_fderiv one_ne_zero
  obtain ⟨M,bm⟩ := kg.exists_bound_of_continuous s.continuous
  obtain ⟨L,bl⟩ := (kg.fderiv ℝ).exists_bound_of_continuous cd
  have norm (z v : ℝ × (Fin n → ℝ)) (ev : ‖v‖ = 1) :
      |fderiv ℝ η z v| ≤ L := by
    refine ((fderiv ℝ η z).le_opNorm v).trans ?_
    rw [ev,mul_one]
    exact bl z
  have dt (t x) : deriv (fun r => η (r,x)) t = fderiv ℝ η (t,x) (1,0) := by
    have h := (s.differentiable one_ne_zero (t,x)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
    exact h.hasDerivAt.deriv
  have dx (t x k) : coordGradient (fun y => η (t,y)) x k = a t x k := by
    have h := (s.differentiable one_ne_zero (t,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    exact DFunLike.congr_fun h.fderiv (Pi.single k 1)
  have ca : Continuous (Function.uncurry a) :=
    continuous_pi fun k => cd.clm_apply (continuous_const (y := (0,Pi.single k 1)))
  have ba (t x k) : |a t x k| ≤ L :=
    norm (t,x) (0,Pi.single k 1) (by simp [Prod.norm_def,Pi.norm_single])
  have b (t x) : |η (t,x)| ≤ |M| := (bm (t,x)).trans (le_abs_self _)
  refine ⟨|M|,L,abs_nonneg _,fun x => s.comp (contDiff_id.prodMk contDiff_const),
    fun t _ => b t,?_,ca,fun t _ => ba t,?_,?_,dt⟩
  · intro t _ x
    rw [dt]
    exact norm _ _ (by simp [Prod.norm_def])
  · intro t _
    have st : ContDiff ℝ 1 (fun x => η (t,x)) := s.comp (contDiff_const.prodMk contDiff_id)
    have mt : MemLp (fun x => η (t,x)) 2 (domainMeasure U) :=
      MemLp.of_bound st.continuous.aestronglyMeasurable |M| (ae_of_all _ (b t))
    have g (k) : MemLp (fun x => a t x k) 2 (domainMeasure U) := by
      have ck : Continuous (fun x => a t x k) :=
        (continuous_apply k).comp (ca.comp (continuous_const.prodMk continuous_id'))
      exact MemLp.of_bound ck.aestronglyMeasurable L (ae_of_all _ fun x => ba t x k)
    refine ⟨mt,g,fun _ x => η (t,x),fun _ => st,fun _ => mt,?_,?_,?_⟩
    · intro j k
      simp_rw [dx]
      exact g k
    · simp
    · simp [dx]
  intro t ht
  have e : (fun x => η (t,x)) = 0 := funext (off t ht)
  refine ⟨e,?_⟩
  funext x k
  rw [← dx,e]
  simp [coordGradient]

end SpatialRDAttractor.Entry
