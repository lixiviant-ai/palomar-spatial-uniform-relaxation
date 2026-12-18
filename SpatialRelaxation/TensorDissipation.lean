module

public import SpatialRelaxation.TensorLogDiffusion
public import SpatialRelaxation.TensorLogTransport
public import SpatialRelaxation.TensorTest
public import SpatialRelaxation.EulerBregmanStep

@[expose] public section
open MeasureTheory Set Real Topology Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {i : S}
    {lo hi M τ δ r q K : ℝ} {f : DomainL2 U} {u : neumannForm U}

theorem TensorSlab.shifted [IsFiniteMeasure (domainMeasure U)] (C : TensorSlab U S lo hi M) (e : TensorStep τ C.A C.b i f u)
    (ap : 0 ≤ τ) (lp : 0 < lo) (dp : 0 < δ) (dr : δ ≤ r) (qp : 0 < q)
    (bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K)
    (bu : ∀ᵐ x ∂domainMeasure U, formInclusion U u x ∈ Icc (0:ℝ) K)
    (test : SobolevGradient (domainMeasure U)
      (fun x => log ((formInclusion U u x+δ)/q))
      (fun x k => u.val.snd k x / (formInclusion U u x+δ))) :
    (∫ x, rel q (formInclusion U u x+δ) + (√(f x+δ)-√(formInclusion U u x+δ))^2
      ∂domainMeasure U) + τ*lo*eulerCost u r ≤ ∫ x, rel q (f x+δ) ∂domainMeasure U := by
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
  have nn := bu.mono fun _ hx => hx.1
  have grad := C.log_diffusion i lp dp dr nn test
  have eq := e.test test
  rw [C.log_transport dp nn test,sub_zero] at eq
  change (∫ x, y x*L x ∂domainMeasure U) + _ = ∫ x, f x*L x ∂domainMeasure U at eq
  simp only [Pi.add_apply] at gap
  rw [← eq] at gap
  rw [mul_assoc τ lo]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left grad ap))
  unfold y at *
  linarith

theorem TensorSlab.dissipation [IsFiniteMeasure (domainMeasure U)] (C : TensorSlab U S lo hi M) (e : TensorStep τ C.A C.b i f u)
    (ap : 0 ≤ τ) (lp : 0 < lo) (rp : 0 < r) (qp : 0 < q)
    (bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K)
    (bu : ∀ᵐ x ∂domainMeasure U, formInclusion U u x ∈ Icc (0:ℝ) K) :
    (∫ x, rel q (formInclusion U u x) ∂domainMeasure U) +
    (∫ x, (√(f x)-√(formInclusion U u x))^2 ∂domainMeasure U) +
    τ*lo*eulerCost u r ≤ ∫ x, rel q (f x) ∂domainMeasure U := by
  have mf := (Lp.stronglyMeasurable f).measurable
  have mu := (Lp.stronglyMeasurable (formInclusion U u)).measurable
  have ir := euler_rel_int mu bu qp 0
  have ij := euler_jump_int mf mu bf bu 0
  simp only [add_zero] at ir ij
  rw [← integral_add ir ij]
  refine le_of_tendsto_of_tendsto
    ((euler_limit mf mu bf bu qp).add (tendsto_const_nhds (x := τ*lo*eulerCost u r)))
    (euler_rel_limit mf bf qp) ?_
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ r :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds rp)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [small,pos] with δ hδ dp
  exact C.shifted e ap lp dp hδ qp bf bu (euler_log (form_gradient u) bu dp qp)

theorem TensorSlab.bregman [IsFiniteMeasure (domainMeasure U)] (C : TensorSlab U S lo hi M) (e : TensorStep τ C.A C.b i f u)
    (ap : 0 ≤ τ) (lp : 0 < lo) (qp : 0 < q)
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
  have nn := bu.mono fun _ hx => hx.1
  have grad := (mul_nonneg lp.le (eulerCost_nonneg u dp nn)).trans
    (C.log_diffusion i lp dp le_rfl nn test)
  have eq := e.test test
  rw [C.log_transport dp nn test,sub_zero] at eq
  change (∫ x, y x*L x ∂domainMeasure U) + _ = ∫ x, f x*L x ∂domainMeasure U at eq
  have yl_le := (le_add_of_nonneg_right (a := ∫ x, y x*L x ∂domainMeasure U)
    (mul_nonneg ap grad)).trans eq.le
  exact le_of_add_le_add_right (gap.trans (add_le_add le_rfl yl_le))

end SpatialRDAttractor.Entry
