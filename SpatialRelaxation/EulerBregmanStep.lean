module

public import SpatialRelaxation.EulerBregman
public import SpatialRelaxation.EulerDissipation

@[expose] public section
open MeasureTheory Set Real Topology Filter
namespace SpatialRDAttractor.Entry

theorem euler_rel_int_pair {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f u : X → ℝ} {K : ℝ} (mf : Measurable f) (mu : Measurable u)
    (bf : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) K) (bu : ∀ᵐ x ∂μ, u x ∈ Icc (0:ℝ) K) :
    Integrable (fun x => rel (u x+1) (f x+1)) μ := by
  let g := fun p : ℝ × ℝ => rel (max (0:ℝ) p.2+1) (max (0:ℝ) p.1+1)
  have cg : Continuous g := by
    unfold g rel
    fun_prop (disch := intros; positivity)
  refine (euler_box_integrable mf mu bf bu cg).congr ?_
  filter_upwards [bf,bu] with x hx hy
  simp only [g,max_eq_right hx.1,max_eq_right hy.1]

variable {n : ℕ} {U : Set (Fin n → ℝ)} {a q K : ℝ}
    {f : DomainL2 U} {u : neumannForm U}

theorem EulerStep.bregman [IsFiniteMeasure (domainMeasure U)] (e : EulerStep a f u)
    (ap : 0 ≤ a) (qp : 0 < q)
    (bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K)
    (bu : ∀ᵐ x ∂domainMeasure U, formInclusion U u x ∈ Icc (0:ℝ) K) :
    (∫ x, rel q (formInclusion U u x) ∂domainMeasure U) +
    (∫ x, rel (formInclusion U u x+1) (f x+1) ∂domainMeasure U) ≤
    ∫ x, rel q (f x) ∂domainMeasure U := by
  let y := formInclusion U u
  have mf := (Lp.stronglyMeasurable f).measurable
  have my := (Lp.stronglyMeasurable y).measurable
  have ij := euler_rel_int_pair mf my bf bu
  refine le_of_tendsto_of_tendsto
    ((euler_rel_limit my bu qp).add (tendsto_const_nhds
      (x := ∫ x, rel (y x+1) (f x+1) ∂domainMeasure U)))
    (euler_rel_limit mf bf qp) ?_
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [small,pos] with δ hδ dp
  have test := euler_log (form_gradient u) bu dp qp
  let L := fun x => log ((y x+δ)/q)
  have fi := euler_rel_int mf bf qp δ
  have yi := euler_rel_int my bu qp δ
  have fl : Integrable (fun x => f x*L x) (domainMeasure U) :=
    (Lp.memLp f).integrable_mul test.1
  have yl : Integrable (fun x => y x*L x) (domainMeasure U) :=
    (Lp.memLp y).integrable_mul test.1
  have gap := integral_mono_ae ((yi.add ij).add fl) (fi.add yl) (by
    filter_upwards [bf,bu] with x hx hy
    exact euler_bregman hx.1 hy.1 dp hδ qp)
  rw [integral_add' (yi.add ij) fl,integral_add' fi yl,integral_add' yi ij] at gap
  have grad : 0 ≤ ∫ x, ∑ k, u.val.snd k x * (u.val.snd k x / (y x+δ)) ∂domainMeasure U := by
    apply integral_nonneg_of_ae
    filter_upwards [bu] with x hx
    refine Finset.sum_nonneg fun k _ => ?_
    rw [← mul_div_assoc,← sq]
    exact div_nonneg (sq_nonneg _) (add_nonneg hx.1 dp.le)
  have eq := e.test test
  change (∫ x, y x*L x ∂domainMeasure U) + _ = ∫ x, f x*L x ∂domainMeasure U at eq
  have yl_le := (le_add_of_nonneg_right (a := ∫ x, y x*L x ∂domainMeasure U)
    (mul_nonneg ap grad)).trans eq.le
  exact le_of_add_le_add_right (gap.trans (add_le_add le_rfl yl_le))

end SpatialRDAttractor.Entry
