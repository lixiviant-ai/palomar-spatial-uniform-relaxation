module

public import SpatialRelaxation.EulerGap

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {a δ r q K : ℝ}
    {f : DomainL2 U} {u : neumannForm U}

noncomputable def eulerCost (u : neumannForm U) (r : ℝ) :=
  ∫ x, ∑ k, (u.val.snd k x)^2 / (formInclusion U u x+r) ∂domainMeasure U

theorem eulerCost_nonneg (u : neumannForm U) (rp : 0 < r)
    (nn : ∀ᵐ x ∂domainMeasure U, 0 ≤ formInclusion U u x) : 0 ≤ eulerCost u r := by
  apply integral_nonneg_of_ae
  filter_upwards [nn] with x hx
  exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (add_nonneg hx rp.le)

theorem EulerStep.shifted [IsFiniteMeasure (domainMeasure U)] (e : EulerStep a f u)
    (ap : 0 ≤ a) (dp : 0 < δ) (dr : δ ≤ r) (qp : 0 < q)
    (bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K)
    (bu : ∀ᵐ x ∂domainMeasure U, formInclusion U u x ∈ Icc (0:ℝ) K)
    (test : SobolevGradient (domainMeasure U)
      (fun x => log ((formInclusion U u x+δ)/q))
      (fun x k => u.val.snd k x / (formInclusion U u x+δ))) :
    (∫ x, rel q (formInclusion U u x+δ) + (√(f x+δ)-√(formInclusion U u x+δ))^2
      ∂domainMeasure U) + a*eulerCost u r ≤ ∫ x, rel q (f x+δ) ∂domainMeasure U := by
  let y := formInclusion U u
  let L := fun x => log ((y x+δ)/q)
  have mf := (Lp.stronglyMeasurable f).measurable
  have my := (Lp.stronglyMeasurable y).measurable
  have fi := euler_rel_int mf bf qp δ
  have yi := (euler_rel_int my bu qp δ).add (euler_jump_int mf my bf bu δ)
  have fl : Integrable (fun x => f x*L x) (domainMeasure U) :=
    (Lp.memLp f).integrable_mul test.1
  have yl : Integrable (fun x => y x*L x) (domainMeasure U) :=
    (Lp.memLp y).integrable_mul test.1
  have gap := integral_mono_ae (yi.add fl) (fi.add yl) (by
    filter_upwards [bf,bu] with x hx hy
    exact euler_gap hx.1 hy.1 dp qp)
  rw [integral_add' yi fl,integral_add' fi yl] at gap
  have grad : eulerCost u r ≤
      ∫ x, ∑ k, u.val.snd k x * (u.val.snd k x / (y x+δ)) ∂domainMeasure U := by
    refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ fun k _ =>
      (Lp.memLp (u.val.snd k)).integrable_mul (test.2.1 k)) ?_
    · filter_upwards [bu] with x hx
      exact Finset.sum_nonneg fun _ _ =>
        div_nonneg (sq_nonneg _) (add_nonneg hx.1 (dp.le.trans dr))
    filter_upwards [bu] with x hx
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_div_assoc,← sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (add_pos_of_nonneg_of_pos hx.1 dp)
      (add_le_add_right dr _)
  have eq := e.test test
  change (∫ x, y x*L x ∂domainMeasure U) + _ = ∫ x, f x*L x ∂domainMeasure U at eq
  simp only [Pi.add_apply] at gap
  rw [← eq] at gap
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left grad ap))
  unfold y at *
  linarith

end SpatialRDAttractor.Entry
