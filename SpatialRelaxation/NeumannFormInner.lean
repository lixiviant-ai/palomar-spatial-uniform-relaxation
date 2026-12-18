module

public import SpatialRelaxation.NeumannFormEnergy

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem domainL2_inner (v w : DomainL2 U) :
    inner ℝ v w = ∫ x, v x * w x ∂domainMeasure U := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]

/-- Polarization of the mass plus gradient norm. -/
theorem form_inner (w v : neumannForm U) :
    inner ℝ w v = inner ℝ (formInclusion U w) (formInclusion U v) +
      ∫ x, ∑ k, w.val.snd k x * v.val.snd k x ∂domainMeasure U := by
  change inner ℝ (formInclusion U w) (formInclusion U v) + inner ℝ w.val.snd v.val.snd = _
  have i (k) : Integrable (fun x => w.val.snd k x * v.val.snd k x) (domainMeasure U) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [PiLp.inner_apply,integral_finsetSum _ (fun k _ => i k)]
  simp only [domainL2_inner]

/-- Subtract the mass term from the resolvent identity and allow arbitrary
Sobolev representatives as tests. No boundary smoothness of modes is assumed. -/
theorem form_eigen_weak {w : neumannForm U} {e : DomainL2 U} {μ : ℝ}
    (jw : formInclusion U w = e)
    (weak : ∀ v, inner ℝ w v = (1+μ)*inner ℝ e (formInclusion U v))
    {f : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) f a) :
    (∫ x, ∑ k, w.val.snd k x * a x k ∂domainMeasure U) =
      μ * (∫ x, e x * f x ∂domainMeasure U) := by
  obtain ⟨v,hf,ha⟩ := h.exists_form
  have g : (∫ x, ∑ k, w.val.snd k x * v.val.snd k x ∂domainMeasure U) =
      ∫ x, ∑ k, w.val.snd k x * a x k ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr ha] with x hx
    simp only [hx]
  have m : inner ℝ e (formInclusion U v) = ∫ x, e x * f x ∂domainMeasure U := by
    rw [domainL2_inner]
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
  have eq := weak v
  rw [form_inner,jw,g,m,add_mul,one_mul] at eq
  exact add_left_cancel eq

end SpatialRDAttractor.Entry
