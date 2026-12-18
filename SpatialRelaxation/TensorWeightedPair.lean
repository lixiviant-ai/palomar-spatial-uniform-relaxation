module

public import SpatialRelaxation.NeumannFormInner
public import SpatialRelaxation.NeumannProductLimit

@[expose] public section
open MeasureTheory
namespace SpatialRDAttractor.Entry

/-- An essentially bounded measurable coefficient acts on the first
factor by a bounded multiplication operator on the real spatial L² space. -/
theorem tensor_weighted_pair {n : ℕ} {U : Set (Fin n → ℝ)} {w : (Fin n → ℝ) → ℝ} {C : ℝ}
    (mw : Measurable w) (bw : ∀ᵐ x ∂domainMeasure U, |w x| ≤ C) :
    ∃ A : DomainL2 U →L[ℝ] DomainL2 U →L[ℝ] ℝ,
      ∀ u v, A u v = ∫ x, w x * u x * v x ∂domainMeasure U := by
  let P := fun u : DomainL2 U => (bounded_mul_L2 mw.aestronglyMeasurable bw (Lp.memLp u)).toLp
  have ae (u : DomainL2 U) : ⇑(P u) =ᵐ[domainMeasure U] fun x => w x * u x :=
    (bounded_mul_L2 mw.aestronglyMeasurable bw (Lp.memLp u)).coeFn_toLp
  let L : DomainL2 U →ₗ[ℝ] DomainL2 U :=
    { toFun := P
      map_add' := by
        intro u v
        apply Lp.ext
        refine (ae _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [Lp.coeFn_add u v,ae u,ae v] with x e a b
        simp only [e,Pi.add_apply,a,b,mul_add]
      map_smul' := by
        intro r u
        change P (r • u) = r • P u
        apply Lp.ext
        refine (ae _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [Lp.coeFn_smul r u,ae u] with x e a
        simp only [e,Pi.smul_apply,a,smul_eq_mul,mul_left_comm] }
  have bound (u : DomainL2 U) : ‖L u‖ ≤ C * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae u,bw] with x e h
    change ‖P u x‖ ≤ C * ‖u x‖
    rw [e,norm_mul,Real.norm_eq_abs (w x)]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨(innerSL ℝ (E := DomainL2 U)).comp (L.mkContinuous C bound),?_⟩
  intro u v
  change inner ℝ (P u) v = _
  rw [domainL2_inner]
  apply integral_congr_ae
  filter_upwards [ae u] with x hx
  rw [hx]

end SpatialRDAttractor.Entry
