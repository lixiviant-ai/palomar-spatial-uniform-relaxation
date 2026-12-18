module

public import SpatialRelaxation.NeumannBasis
public import SpatialRelaxation.NeumannNashForm
public import SpatialRelaxation.NeumannIteration
public import SpatialRelaxation.NeumannTail
public import SpatialRelaxation.NeumannTrunc

@[expose] public section
open MeasureTheory Set Filter
open scoped InnerProduct
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem eigen_upper (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U)
    {w : neumannForm U} {e : DomainL2 U} {μ : ℝ} (hm : 0 ≤ μ) (he : ‖e‖ = 1)
    (jw : formInclusion U w = e)
    (weak : ∀ v, inner ℝ w v = (1+μ)*inner ℝ e (formInclusion U v)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂domainMeasure U, e x ≤ K := by
  let _ := domainProbability op bd ne
  have h := form_gradient w
  rw [jw] at h
  obtain ⟨C,hc,nash⟩ := form_nash op bd ne lip
  have m := Lp.memLp e
  have ub (k : ℝ) (hk : 0 ≤ k) : excessSq (domainMeasure U) e k ≤ 1 := by
    apply (excess_le m k hk).trans
    rw [← domainL2_norm_sq,he,one_pow]
  suffices z : ∃ K : ℝ, 0 ≤ K ∧ excessSq (domainMeasure U) e K = 0 by
    obtain ⟨K,hK,q⟩ := z
    exact ⟨K,hK,excess_zero m q⟩
  refine neumann_iteration n hc hm _ (fun _ => integral_nonneg fun _ => sq_nonneg _)
    ub (excess_anti m) ?_
  intro j k hj jk t ht tu
  have p := nash t ht tu _ _ (SobolevGradient.trunc h k)
  rw [form_trunc_energy jw weak k] at p
  obtain ⟨a,b⟩ := excess_step m hj jk
  exact p.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b hm) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) a 2) (sq_nonneg _))) hc.le)

theorem NeumannBasis.bounded (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U) (b : NeumannBasis U) (i : b.ι) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ x ∂domainMeasure U, |b.e i x| ≤ K := by
  have he := b.e.orthonormal.norm_eq_one i
  obtain ⟨K,hK,up⟩ := eigen_upper op bd ne lip (b.nonneg i) he (b.value i) (b.weak i)
  have jw : formInclusion U (-b.w i) = -b.e i := by rw [map_neg,b.value]
  have weak (v) : inner ℝ (-b.w i) v = (1+b.μ i)*inner ℝ (-b.e i) (formInclusion U v) := by
    rw [inner_neg_left,inner_neg_left,b.weak,mul_neg]
  obtain ⟨L,hL,lo⟩ := eigen_upper op bd ne lip (b.nonneg i) (by rw [norm_neg,he]) jw weak
  refine ⟨K+L+1,by positivity,?_⟩
  filter_upwards [up,lo,Lp.coeFn_neg (b.e i)] with x a c d
  rw [d,Pi.neg_apply] at c
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SpatialRDAttractor.Entry

