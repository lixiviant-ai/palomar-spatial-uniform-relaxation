module

public import SpatialRelaxation.TensorSlab
public import SpatialRelaxation.EulerShifted

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- The logarithmic slope supplies a common positive denominator for
the full diffusion quadratic form. Ellipticity precedes the comparison
of regularization parameters, so no sign is required on individual entries. -/
theorem TensorSlab.log_diffusion {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*}
    {lo hi M : ℝ} (C : TensorSlab U S lo hi M) (i : S)
    {u : neumannForm U} {δ r q : ℝ} (lp : 0 < lo) (dp : 0 < δ) (dr : δ ≤ r)
    (nn : ∀ᵐ x ∂domainMeasure U, 0 ≤ formInclusion U u x)
    (test : SobolevGradient (domainMeasure U) (fun x => Real.log ((formInclusion U u x+δ)/q))
      (fun x k => u.val.snd k x / (formInclusion U u x+δ))) :
    lo * eulerCost u r ≤ ∑ k, ∑ l, ∫ x, C.A x i k l * u.val.snd l x *
      (u.val.snd k x / (formInclusion U u x+δ)) ∂domainMeasure U := by
  let y := formInclusion U u
  let G := fun k l x => C.A x i k l * u.val.snd l x * (u.val.snd k x / (y x+δ))
  have ig (k l) : Integrable (G k l) (domainMeasure U) := by
    have c : Measurable (fun x => C.A x i k l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp C.ma))
    have b : ∀ᵐ x ∂domainMeasure U, ‖C.A x i k l‖ ≤ hi :=
      C.ha.mono fun _ h => h.coeff_le i k l
    unfold G
    simp_rw [mul_assoc]
    exact ((Lp.memLp (u.val.snd l)).integrable_mul (test.2.1 k)).bdd_mul
      c.aestronglyMeasurable b
  have ir (k) (_ : k ∈ Finset.univ) : Integrable (fun x => ∑ l, G k l x) (domainMeasure U) :=
    integrable_finsetSum _ fun l _ => ig k l
  rw [eulerCost,← integral_const_mul]
  refine le_trans (integral_mono_of_nonneg ?_ (integrable_finsetSum _ ir) ?_) ?_
  · filter_upwards [nn] with x hx
    exact mul_nonneg lp.le (Finset.sum_nonneg fun _ _ =>
      div_nonneg (sq_nonneg _) (add_nonneg hx (dp.le.trans dr)))
  · filter_upwards [nn,C.ha] with x hx ha
    have pos : 0 < y x + δ := add_pos_of_nonneg_of_pos hx dp
    rw [← Finset.sum_div,← mul_div_assoc]
    refine (div_le_div_of_nonneg_left (mul_nonneg lp.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      pos (add_le_add_right dr (y x))).trans ?_
    refine (div_le_div_of_nonneg_right (ha.lower i (fun k => u.val.snd k x)) pos.le).trans_eq ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm,Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact mul_div_assoc _ _ _
  rw [integral_finsetSum _ ir]
  exact le_of_eq (Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => ig k l)

end SpatialRDAttractor.Entry
