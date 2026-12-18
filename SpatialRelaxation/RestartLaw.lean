module

public import SpatialRelaxation.RestartTerms

/-! Multiplication by a free temporal test gives the scalar distributional
law for a moving test, including its time derivative in the transport term. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

namespace MovingTest

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {η : ℝ × (Fin n → ℝ) → ℝ} {lo hi : ℝ}


omit [IsFiniteMeasure μ] in
private theorem time_mul {T : ℝ} {r : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ → ℝ}
    (ir : Integrable r ((volume.restrict (Ioc 0 T)).prod μ)) (ca : Continuous a) :
    Integrable (fun z => a z.1 * r z) ((volume.restrict (Ioc 0 T)).prod μ) := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) ca.continuousOn
  refine ir.bdd_mul (c := L) (ca.comp continuous_fst).aestronglyMeasurable ?_
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
    fun z hz => hL _ (Ioc_subset_Icc_self hz)


theorem law (h : AverageData μ N A b u₀ u p lo hi)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (s : ContDiff ℝ ∞ η) (k : HasCompactSupport η) :
    TimeLaw (avg μ (value φ η u))
      (fun t => avg μ (source N φ η u p A) t + avg μ (transport φ η u b) t)
      (∫ x, η (0,x) * φ (u₀ x) ∂μ) := by
  intro T tp a sa _ off
  let ξ := fun z : ℝ × (Fin n → ℝ) => a z.1 * η z
  have se : ContDiff ℝ ∞ ξ := (sa.comp contDiff_fst).mul s
  have ke : HasCompactSupport ξ := k.mul_left
  have w := h.weak φ sm kg T tp ξ se ke (fun t ht x => by simp [ξ,off _ ht])
  have de (t : ℝ) (x : Fin n → ℝ) :
      fderiv ℝ ξ (t,x) (1,0) = a t * fderiv ℝ η (t,x) (1,0) + deriv a t * η (t,x) ∧
      ∀ v, fderiv ℝ ξ (t,x) (0,v) = a t * fderiv ℝ η (t,x) (0,v) := by
    have da := sa.differentiable (by simp)
    have ta : DifferentiableAt ℝ (a ∘ Prod.fst) (t,x) := (da t).comp _ differentiableAt_fst
    have tx := s.differentiable (by simp) (t,x)
    have e : ξ = fun y => (a ∘ Prod.fst) y * η y := rfl
    rw [e,fderiv_fun_mul ta tx,fderiv_comp _ (da _) differentiableAt_fst,fderiv_fst]
    simp [mul_comm]
  obtain ⟨fi,ri,bi⟩ := integrable h mb bb sm kg s k T tp
  have af := time_mul fi (sa.continuous_deriv (by simp))
  have ar := time_mul ri sa.continuous
  have ab := time_mul bi sa.continuous
  let F := fun z : ℝ × (Fin n → ℝ) => deriv a z.1 * value φ η u z
  let R := fun z : ℝ × (Fin n → ℝ) => a z.1 * source N φ η u p A z
  let H := fun z : ℝ × (Fin n → ℝ) => a z.1 * transport φ η u b z
  have left (t : ℝ) (x : Fin n → ℝ) :
      ξ (t,x) * rate N φ (u t x) (p t x) (A t x) -
      ∑ j, fderiv ℝ ξ (t,x) (0,Pi.single j 1) *
        fderiv ℝ φ (u t x) (diffusion (A t x) (gradient (u t x) (p t x)) j) =
      R (t,x) := by
    simp only [(de t x).2,R,source,ξ,mul_sub,Finset.mul_sum,mul_assoc]
  have right (t : ℝ) (x : Fin n → ℝ) :
      (fderiv ℝ ξ (t,x) (1,0) + fderiv ℝ ξ (t,x) (0,b t x)) * φ (u t x) =
        F (t,x) + H (t,x) := by
    simp only [(de t x).1,(de t x).2,F,H,transport,value]
    ring
  simp_rw [left,right,intervalIntegral.integral_of_le tp.le] at w
  rw [← integral_prod R ar,← integral_prod (fun z => F z + H z) (af.add ab),
    integral_add af ab] at w
  have init : (∫ x, ξ (0,x) * φ (u₀ x) ∂μ) = a 0 * ∫ x, η (0,x) * φ (u₀ x) ∂μ := by
    simp only [ξ,mul_assoc,integral_const_mul]
  rw [init] at w
  rw [intervalIntegral.integral_of_le tp.le,intervalIntegral.integral_of_le tp.le,neg_mul]
  simp only [avg,mul_add,← integral_const_mul]
  rw [integral_add ar.integral_prod_left ab.integral_prod_left,
    ← integral_prod R ar,← integral_prod H ab,← integral_prod F af]
  rw [integral_const_mul]
  unfold R at w
  unfold R H F
  linarith only [w]

end MovingTest
end SpatialRDAttractor.Entry

