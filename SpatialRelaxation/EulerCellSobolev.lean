module

public import SpatialRelaxation.EulerCellAverage
public import SpatialRelaxation.NeumannFormInner
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section
open MeasureTheory Set
open scoped InnerProductSpace
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {s : Set ℝ}

private theorem cell_inner {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → Fin n → ℝ}
    {v : JetL2 U} (w : JetL2 U) (hu : v.fst =ᵐ[domainMeasure U] u)
    (hg : ∀ k, v.snd k =ᵐ[domainMeasure U] (fun x => g x k)) :
    inner ℝ v w = (∫ x, u x*w.fst x ∂domainMeasure U) +
      ∑ k, ∫ x, g x k*w.snd k x ∂domainMeasure U := by
  change inner ℝ v.fst w.fst + inner ℝ v.snd w.snd = _
  rw [PiLp.inner_apply,domainL2_inner]
  refine congrArg₂ (· + ·) (integral_congr_ae (hu.mul (ae_eq_refl _))) ?_
  apply Finset.sum_congr rfl
  intro k _
  rw [domainL2_inner]
  exact integral_congr_ae ((hg k).mul (ae_eq_refl _))

private theorem cell_pairing [IsFiniteMeasure (domainMeasure U)] [IsFiniteMeasure (volume.restrict s)]
    {f : ℝ × (Fin n → ℝ) → ℝ} (w : DomainL2 U)
    (hf : MemLp f 2 ((volume.restrict s).prod (domainMeasure U))) :
    Integrable (fun t => ∫ x, f (t,x)*w x ∂domainMeasure U) (volume.restrict s) ∧
    (∫ x, eulerCell s f x*w x ∂domainMeasure U) =
      (volume.real s)⁻¹ * ∫ t in s, ∫ x, f (t,x)*w x ∂domainMeasure U := by
  have hw : MemLp (fun z : ℝ × (Fin n → ℝ) => w z.2) 2
      ((volume.restrict s).prod (domainMeasure U)) := by
    apply (memLp_two_iff_integrable_sq
      (((Lp.stronglyMeasurable w).measurable.comp measurable_snd).aestronglyMeasurable)).mpr
    exact (Lp.memLp w).integrable_sq.comp_snd _
  have hi : Integrable (fun z => f z*w z.2) ((volume.restrict s).prod (domainMeasure U)) :=
    hf.integrable_mul hw
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [eulerCell,integral_mul_const,mul_assoc]

/-- Test the averaged jet against the orthogonal complement of the
closed Neumann graph. Every component pairing passes through the time
average by Fubini, so almost-everywhere slice membership suffices. -/
theorem euler_cell_sobolev [IsFiniteMeasure (domainMeasure U)]
    {u : ℝ × (Fin n → ℝ) → ℝ} {g : ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (ms : MeasurableSet s) (sp : 0 < volume.real s)
    (hu : MemLp u 2 ((volume.restrict s).prod (domainMeasure U)))
    (hg : ∀ k, MemLp (fun z => g z k) 2 ((volume.restrict s).prod (domainMeasure U)))
    (grad : ∀ᵐ t ∂volume.restrict s, SobolevGradient (domainMeasure U)
      (fun x => u (t,x)) (fun x k => g (t,x) k)) :
    SobolevGradient (domainMeasure U) (eulerCell s u)
      (fun x k => eulerCell s (fun z => g z k) x) := by
  have sf : volume s ≠ ⊤ := by
    intro e
    simp [measureReal_def,e] at sp
  let _ : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply' ms,univ_inter]; exact lt_top_iff_ne_top.mpr sf⟩
  have mu := (euler_cell_average ms sp hu).1
  have mg (k) := (euler_cell_average ms sp (hg k)).1
  let v : JetL2 U := WithLp.toLp 2 (mu.toLp,WithLp.toLp 2 fun k => (mg k).toLp)
  apply (mem_neumannForm_iff (v := v) mu.coeFn_toLp (fun k => (mg k).coeFn_toLp)).mp
  rw [← Submodule.orthogonal_orthogonal (neumannForm U)]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro w hw
  have e := cell_pairing w.fst hu
  have d (k) := cell_pairing (w.snd k) (hg k)
  have z : ∀ᵐ t ∂volume.restrict s, (∫ x, u (t,x)*w.fst x ∂domainMeasure U) +
      (∑ k, ∫ x, g (t,x) k*w.snd k x ∂domainMeasure U) = 0 := by
    filter_upwards [grad] with t ht
    obtain ⟨a,ha,da⟩ := ht.exists_form
    rw [← cell_inner (v := a.val) (g := fun x k => g (t,x) k) w ha da]
    exact hw a.val a.property
  have eq := integral_congr_ae z
  rw [integral_zero,integral_add e.1 (integrable_finsetSum _ (fun k _ => (d k).1)),
    integral_finsetSum _ (fun k _ => (d k).1)] at eq
  rw [cell_inner (v := v) (g := fun x k => eulerCell s (fun z => g z k) x)
    w mu.coeFn_toLp (fun k => (mg k).coeFn_toLp), e.2]
  simp_rw [fun k => (d k).2]
  rw [← Finset.mul_sum,← mul_add,eq,mul_zero]

end SpatialRDAttractor.Entry
