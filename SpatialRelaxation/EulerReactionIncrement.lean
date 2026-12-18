module

public import SpatialRelaxation.EulerVariation
public import SpatialRelaxation.EulerReactionTaylor

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The reaction remainder is uniform over all the mesh points and
paths. The spatial multiplier need only be measurable and bounded. -/
theorem euler_reaction_increment {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {S E : Type*} [Fintype S] [Fintype E]
    (N : Network S E) {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q d : S → ℝ} {τ H : ℝ} (p : EulerPath U N q d τ H) (j : ℕ)
      (η : (Fin n → ℝ) → ℝ) {M : ℝ}, Measurable η → 0 ≤ M →
      (∀ᵐ x ∂domainMeasure U, |η x| ≤ M) →
      |(∫ x, η x * φ (p.Φ ((p.w j).val x) τ) ∂domainMeasure U) - eulerProbe φ η (p.w j) -
        τ*(∫ x, η x * fderiv ℝ φ ((p.w j).val x) (N.field ((p.w j).val x)) ∂domainMeasure U)| ≤
          M*C*τ^2 := by
  obtain ⟨C,cp,rem⟩ := euler_reaction_taylor N sm kg
  refine ⟨C,cp,?_⟩
  intro q d τ H p j η M mη mp bη
  let u := (p.w j).val
  obtain ⟨K,hK⟩ := (p.w j).box
  have wt (F : (S → ℝ) → ℝ) (ct : Continuous F) :
      Integrable (fun x => η x * F (u x)) (domainMeasure U) := by
    have b : ∀ᵐ x ∂domainMeasure U, ‖η x‖ ≤ M := by simpa only [Real.norm_eq_abs] using bη
    apply Integrable.bdd_mul _ mη.aestronglyMeasurable b
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => K)).exists_bound_of_continuousOn
      ct.continuousOn
    refine (integrable_const B).mono' (ct.measurable.comp (p.w j).meas).aestronglyMeasurable ?_
    filter_upwards [hK] with x hx
    exact hB (u x) ⟨fun i => (hx i).1,fun i => (hx i).2⟩
  have field : Continuous N.field := by
    apply continuous_pi
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  let F := fun z => fderiv ℝ φ z (N.field z)
  have ia := wt (fun z => φ (p.Φ z τ)) (sm.continuous.comp (p.ct τ p.tp.le))
  have ib := wt φ sm.continuous
  have ic := wt F ((sm.continuous_fderiv (by simp)).clm_apply field)
  have iab : Integrable (fun x => η x * φ (p.Φ (u x) τ) - η x * φ (u x)) (domainMeasure U) := ia.sub ib
  unfold eulerProbe
  rw [← integral_sub ia ib,← integral_const_mul,← integral_sub iab (ic.const_mul τ),
      ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M*C*τ^2) ?_).trans (by simp)
  filter_upwards [hK,bη] with x hx bx
  have law := p.flow (u x) (fun i => (hx i).1)
  have r := rem _ law.2.2.2.1 τ p.tp.le
  rw [law.1] at r
  rw [Real.norm_eq_abs,mul_left_comm τ,← mul_sub,← mul_sub,abs_mul,mul_assoc M]
  exact mul_le_mul bx r (abs_nonneg _) mp

end SpatialRDAttractor.Entry
