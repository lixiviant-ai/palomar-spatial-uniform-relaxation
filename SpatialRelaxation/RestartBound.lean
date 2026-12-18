module

public import SpatialRelaxation.StrongPair
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Weak tests need only have compactly supported concentration derivative.
They are bounded because their radial restrictions are eventually constant. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {η : ℝ × (Fin n → ℝ) → ℝ} {lo hi : ℝ}

theorem bound_compact_derivative (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport (fderiv ℝ φ)) : ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C := by
  obtain ⟨R,hR⟩ := kg.isBounded.exists_norm_le
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : S → ℝ) (|R|+1)).exists_bound_of_continuousOn
    sm.continuous.continuousOn
  refine ⟨C,fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ |R|+1
  · exact hC z (by simpa [Metric.mem_closedBall] using hz)
  have hp : 0 < ‖z‖ := lt_trans (by positivity) (lt_of_not_ge hz)
  let a := (|R|+1)/‖z‖
  have ap : 0 < a := by unfold a; positivity
  have al : a < 1 := (div_lt_one hp).mpr (lt_of_not_ge hz)
  have e : a * ‖z‖ = |R|+1 := div_mul_cancel₀ _ hp.ne'
  let g := fun t : ℝ => t • z
  have dg : Differentiable ℝ g := by unfold g; fun_prop
  have d := (sm.differentiable (by simp)).comp dg
  obtain ⟨t,ht,s⟩ := exists_deriv_eq_slope (φ ∘ g) al d.continuous.continuousOn d.differentiableOn
  have nz : g t ∉ tsupport (fderiv ℝ φ) := by
    intro h
    have h' := hR (g t) h
    rw [show g t = t • z from rfl,norm_smul,Real.norm_of_nonneg (ap.trans ht.1).le] at h'
    linarith [mul_lt_mul_of_pos_right ht.1 hp,le_abs_self R]
  have zero : deriv (φ ∘ g) t = 0 := by
    rw [deriv, fderiv_comp _ (sm.differentiable (by simp) _) (dg _),
      image_eq_zero_of_notMem_tsupport nz]
    simp
  rw [zero,eq_comm,div_eq_zero_iff] at s
  have eq := sub_eq_zero.mp (s.resolve_right (sub_ne_zero.mpr al.ne'))
  simp only [Function.comp_apply,g,one_smul] at eq
  rw [eq]
  apply hC
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ap.le,e]

private theorem restart_grad_bound (x : S → ℝ) (v : Fin n → S → ℝ) :
    ‖gradient x v‖ ≤ 2 * √‖x‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have e := (le_abs_self (x i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
  rw [gradient,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*√(x i))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (by norm_num))
    ((norm_le_pi_norm (v k) i).trans (norm_le_pi_norm v k)) (norm_nonneg _) (by positivity)

theorem AverageData.integrable_diffusion (h : AverageData μ N A b u₀ u p lo hi)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (T : ℝ) (tp : 0 < T) (k : Fin n) :
    Integrable (fun z => fderiv ℝ φ (u z.1 z.2)
      (diffusion (A z.1 z.2) (gradient (u z.1 z.2) (p z.1 z.2)) k))
      ((volume.restrict (Ioc 0 T)).prod μ) := by
  have cf := sm.continuous_fderiv (by simp)
  have c : Continuous (fun z : (S → ℝ) × (Fin n → S → ℝ) × (S → Fin n → Fin n → ℝ) =>
      fderiv ℝ φ z.1 (diffusion z.2.2 (gradient z.1 z.2.1) k)) := by
    unfold diffusion gradient
    fun_prop
  let F := fun z => ‖fderiv ℝ φ z‖ * (n * hi * (2 * √‖z‖))
  have cont : Continuous F := by unfold F; fun_prop
  obtain ⟨M,hM⟩ := IsCompact.exists_bound_of_continuousOn kg cont.continuousOn
  refine (((integrable_const (1:ℝ)).add (h.energy T tp)).const_mul |M|).mono'
    (c.measurable.comp (h.mu.prodMk (h.mp.prodMk h.ma))).aestronglyMeasurable ?_
  filter_upwards [h.ell T tp] with x hx
  let z := u x.1 x.2
  let v := p x.1 x.2
  change ‖fderiv ℝ φ z (diffusion _ (gradient z v) k)‖ ≤ |M| * (1+‖v‖^2)
  by_cases hz : z ∈ tsupport (fderiv ℝ φ)
  · have hh := hx.positive.le.trans hx.ordered
    refine ((fderiv ℝ φ z).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hx.norm_diffusion _ k).trans
      (mul_le_mul_of_nonneg_left (restart_grad_bound z v) (by positivity))) (norm_nonneg _)).trans ?_
    rw [← mul_assoc ((n:ℝ)*hi),← mul_assoc]
    exact mul_le_mul ((le_abs_self (F z)).trans ((hM z hz).trans (le_abs_self M)))
      (by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _) (abs_nonneg M)
  rw [image_eq_zero_of_notMem_tsupport hz,zero_apply,norm_zero]
  positivity

end SpatialRDAttractor.Entry

