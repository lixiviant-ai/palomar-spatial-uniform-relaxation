module

public import SpatialRelaxation.TensorSlab
public import SpatialRelaxation.EulerShifted

@[expose] public section
open MeasureTheory
namespace SpatialRDAttractor.Entry

theorem TensorSlab.log_transport {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {lo hi M : ℝ}
    (C : TensorSlab U S lo hi M) [IsFiniteMeasure (domainMeasure U)]
    {u : neumannForm U} {δ q : ℝ} (dp : 0 < δ)
    (nn : ∀ᵐ x ∂domainMeasure U, 0 ≤ formInclusion U u x)
    (test : SobolevGradient (domainMeasure U)
      (fun x => Real.log ((formInclusion U u x+δ)/q))
      (fun x k => u.val.snd k x / (formInclusion U u x+δ))) :
    (∑ k, ∫ x, C.b x k * formInclusion U u x * (u.val.snd k x / (formInclusion U u x+δ))
      ∂domainMeasure U) = 0 := by
  obtain ⟨v,_,gv⟩ := test.exists_form
  have int (w : neumannForm U) (k : Fin n) :
      Integrable (fun x => C.b x k * w.val.snd k x) (domainMeasure U) :=
    ((Lp.memLp (w.val.snd k)).integrable (by norm_num)).bdd_mul (c := M)
      ((measurable_pi_apply k).comp C.mb).aestronglyMeasurable
      (C.hb.mono fun _ hx => hx k)
  have eq (k) :
      (∫ x, C.b x k * formInclusion U u x * (u.val.snd k x / (formInclusion U u x+δ))
        ∂domainMeasure U) =
      (∫ x, C.b x k * u.val.snd k x ∂domainMeasure U) -
        δ * ∫ x, C.b x k * v.val.snd k x ∂domainMeasure U := by
    rw [← integral_const_mul,← integral_sub (int u k) ((int v k).const_mul δ)]
    apply integral_congr_ae
    filter_upwards [nn,gv k] with x hx dx
    rw [dx]
    have pos := add_pos_of_nonneg_of_pos hx dp
    field_simp
    ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,C.div,C.div,mul_zero,sub_zero]

end SpatialRDAttractor.Entry
