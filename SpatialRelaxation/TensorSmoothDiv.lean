module

public import SpatialRelaxation.NeumannForm

@[expose] public section
open MeasureTheory Set
open scoped InnerProductSpace
namespace SpatialRDAttractor.Entry

/-- The divergence pairing is continuous in the jet norm, hence vanishes
on the entire Neumann form domain if it vanishes on ambient smooth jets. -/
theorem tensor_smooth_div {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {Z : ℝ} {b : (Fin n → ℝ) → Fin n → ℝ}
    (mb : Measurable b) (hb : ∀ᵐ x ∂domainMeasure U, ∀ k, |b x k| ≤ Z)
    (div : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∑ k, ∫ x, b x k * coordGradient f x k ∂domainMeasure U) = 0)
    (v : neumannForm U) :
    (∑ k, ∫ x, b x k * v.val.snd k x ∂domainMeasure U) = 0 := by
  have bm (k : Fin n) : MemLp (fun x => b x k) 2 (domainMeasure U) :=
    MemLp.of_bound ((measurable_pi_apply k).comp mb).aestronglyMeasurable Z
      (hb.mono fun _ hx => hx k)
  let F := fun w : JetL2 U => ∑ k, ∫ x, b x k * w.snd k x ∂domainMeasure U
  have cf : Continuous F := by
    apply continuous_finsetSum
    intro k _
    let P : JetL2 U →L[ℝ] DomainL2 U :=
      (PiLp.proj 2 (fun _ : Fin n => DomainL2 U) k).comp (WithLp.sndL 2 ℝ _ _)
    have e : (fun w : JetL2 U => ∫ x, b x k * w.snd k x ∂domainMeasure U) =
        (fun w => ⟪P w,(bm k).toLp⟫_ℝ) := by
      funext w
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(bm k).coeFn_toLp] with x hx
      rw [Real.inner_apply,hx]
      exact mul_comm _ _
    rw [e]
    exact P.continuous.inner continuous_const
  have sub : (smoothJets U : Set (JetL2 U)) ⊆ {w | F w = 0} := by
    rintro w ⟨f,sm,_,grad⟩
    change F w = 0
    rw [← div f sm]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [grad k] with x hx
    rw [hx]
  exact closure_minimal sub (isClosed_eq cf continuous_const)
    (show v.val ∈ closure (smoothJets U : Set (JetL2 U)) from v.property)

end SpatialRDAttractor.Entry
