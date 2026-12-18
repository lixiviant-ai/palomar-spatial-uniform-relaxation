module

public import SpatialRelaxation.NeumannProjection
public import SpatialRelaxation.EulerVariation

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ} {a c : (Fin n → ℝ) → Fin n → ℝ}

theorem SobolevGradient.difference (hf : SobolevGradient (domainMeasure U) f a)
    (hg : SobolevGradient (domainMeasure U) g c) :
    SobolevGradient (domainMeasure U) (fun x => f x-g x) (fun x k => a x k-c x k) := by
  obtain ⟨v,hv,ha⟩ := hf.exists_form
  obtain ⟨w,hw,hc⟩ := hg.exists_form
  refine (mem_neumannForm_iff (v := (v-w).val) ?_ ?_).mp (v-w).property
  · exact (Lp.coeFn_sub (formInclusion U v) (formInclusion U w)).trans (hv.sub hw)
  · intro i
    exact (Lp.coeFn_sub (v.val.snd i) (w.val.snd i)).trans ((ha i).sub (hc i))

theorem NeumannBasis.euler_tail (b : NeumannBasis U) (M : ℝ)
    (s : Finset b.ι) (high : ∀ i ∉ s, M ≤ b.μ i)
    (hf : SobolevGradient (domainMeasure U) f a)
    (hg : SobolevGradient (domainMeasure U) g c) :
    M * (∫ x, (f x-g x)^2 ∂domainMeasure U) ≤
      M * (∑ i ∈ s, ((∫ x, b.e i x * f x ∂domainMeasure U) -
        (∫ x, b.e i x * g x ∂domainMeasure U))^2) +
      2*(probeCost U a + probeCost U c) := by
  have eq (i : b.ι) : (∫ x, b.e i x * (f x-g x) ∂domainMeasure U) =
      (∫ x, b.e i x * f x ∂domainMeasure U) - (∫ x, b.e i x * g x ∂domainMeasure U) := by
    simp_rw [mul_sub]
    exact integral_sub ((Lp.memLp _).integrable_mul hf.1) ((Lp.memLp _).integrable_mul hg.1)
  have h := b.projection M s high (hf.difference hg)
  have low := (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
    mul_nonneg (b.nonneg i) (sq_nonneg _))).trans h
  simp_rw [eq] at low
  have ia := integrable_finsetSum Finset.univ fun k _ => (hf.2.1 k).integrable_sq
  have ic := integrable_finsetSum Finset.univ fun k _ => (hg.2.1 k).integrable_sq
  have grad : (∫ x, ∑ k, (a x k-c x k)^2 ∂domainMeasure U) ≤
      2*(probeCost U a + probeCost U c) := by
    unfold probeCost
    rw [← integral_add ia ic,← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((ia.add ic).const_mul 2)
    filter_upwards with x
    simp only [Pi.add_apply,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (a x k+c x k)]
  rw [mul_sub] at low
  exact sub_le_iff_le_add'.mp (low.trans grad)

end SpatialRDAttractor.Entry
