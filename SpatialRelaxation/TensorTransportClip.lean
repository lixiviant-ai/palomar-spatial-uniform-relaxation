module

public import SpatialRelaxation.EulerOrder
public import SpatialRelaxation.TensorSolve

@[expose] public section
open MeasureTheory
namespace SpatialRDAttractor.Entry

theorem tensor_transport_clip {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)]
    {u : neumannForm U} {P : (Fin n → ℝ) → Prop} [DecidablePred P]
    {c M : ℝ} {z : (Fin n → ℝ) → ℝ} {b : (Fin n → ℝ) → Fin n → ℝ}
    (hg : SobolevGradient (domainMeasure U) z (fun x k => if P x then u.val.snd k x else 0))
    (hz : ∀ x, P x → formInclusion U u x = z x + c)
    (mb : Measurable b) (hb : ∀ᵐ x ∂domainMeasure U, ∀ k, |b x k| ≤ M)
    (cancel : ∀ v : neumannForm U,
      (∑ k, ∫ x, b x k * formInclusion U v x * v.val.snd k x ∂domainMeasure U) = 0)
    (div : ∀ v : neumannForm U,
      (∑ k, ∫ x, b x k * v.val.snd k x ∂domainMeasure U) = 0) :
    (∑ k, ∫ x, b x k * formInclusion U u x * (if P x then u.val.snd k x else 0)
      ∂domainMeasure U) = 0 := by
  obtain ⟨v,hv,gv⟩ := hg.exists_form
  have eq (k) :
      (∫ x, b x k * formInclusion U u x * (if P x then u.val.snd k x else 0) ∂domainMeasure U) =
        (∫ x, b x k * formInclusion U v x * v.val.snd k x ∂domainMeasure U) +
        c * ∫ x, b x k * v.val.snd k x ∂domainMeasure U := by
    have m := ((measurable_pi_apply k).comp mb).aestronglyMeasurable (μ := domainMeasure U)
    have bound : ∀ᵐ x ∂domainMeasure U, ‖b x k‖ ≤ M := hb.mono fun _ hx => hx k
    have i : Integrable (fun x => b x k * formInclusion U v x * v.val.snd k x) (domainMeasure U) := by
      simp_rw [mul_assoc]
      exact ((Lp.memLp (formInclusion U v)).integrable_mul (Lp.memLp (v.val.snd k))).bdd_mul m bound
    have j : Integrable (fun x => b x k * v.val.snd k x) (domainMeasure U) :=
      ((Lp.memLp (v.val.snd k)).integrable (by norm_num)).bdd_mul m bound
    rw [← integral_const_mul,← integral_add i (j.const_mul c)]
    apply integral_congr_ae
    filter_upwards [hv,gv k] with x hx dx
    rw [hx,dx]
    by_cases h : P x
    · rw [ite_eq_left h,hz x h]
      ring
    simp [h]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,cancel,div,mul_zero,add_zero]

end SpatialRDAttractor.Entry
