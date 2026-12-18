module

public import SpatialRelaxation.QuotientGradient
public import SpatialRelaxation.EntropyEndpoint

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} (b : NeumannBasis U)

theorem NeumannBasis.quotient_gradient (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (j : b.ι) (c t : ℝ)
    (pos : ∀ᵐ z ∂domainMeasure U, 0 < c+t*b.e j z) :
    SobolevGradient (domainMeasure U) (fun z => √((c+t*b.e j z)^2))
      (fun z k => t*(b.w j).val.snd k z) := by
  obtain ⟨m,g,f,sm,fm,gm,cv,cg⟩ := b.affine_gradient op bd ne j c t
  have eq : (fun z => c+t*b.e j z) =ᵐ[domainMeasure U] fun z => √((c+t*b.e j z)^2) :=
    pos.mono fun _ h => (sqrt_sq h.le).symm
  refine ⟨m.ae_eq eq,g,f,sm,fm,gm,cv.congr ?_,cg⟩
  intro l
  apply integral_congr_ae
  filter_upwards [pos] with z hz
  rw [sqrt_sq hz.le]

variable [IsProbabilityMeasure (domainMeasure U)]

theorem NeumannBasis.quotient_integral (j : b.ι) (a c d : ℝ) :
    Integrable (fun z => c*(a*b.e j z)^2+d) (domainMeasure U) ∧
    (∫ z, c*(a*b.e j z)^2+d ∂domainMeasure U) = c*a^2+d := by
  have h : Integrable (fun z => c*(a*b.e j z)^2) (domainMeasure U) :=
    ((Lp.memLp (b.e j)).const_mul a).integrable_sq.const_mul c
  refine ⟨h.add (integrable_const _),?_⟩
  rw [integral_add h (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  simp only [mul_pow,integral_const_mul,← domainL2_norm_sq,b.e.orthonormal.norm_eq_one,
    one_pow,mul_one]

theorem NeumannBasis.quotient_bounds (j : b.ι) (a d : ℝ) (hq : ∀ i, 0 < q i)
    (u : (Fin n → ℝ) → S → ℝ) (mu : Measurable u)
    (nn : ∀ᵐ z ∂domainMeasure U, ∀ i, 0 ≤ u z i)
    (bound : ∀ᵐ z ∂domainMeasure U,
      2*(a*b.e j z)^2-d ≤ entropy q (u z) ∧ entropy q (u z) ≤ 9*(a*b.e j z)^2+d) :
    Integrable (fun z => entropy q (u z)) (domainMeasure U) ∧
    2*a^2-d ≤ (∫ z, entropy q (u z) ∂domainMeasure U) ∧
    (∫ z, entropy q (u z) ∂domainMeasure U) ≤ 9*a^2+d := by
  obtain ⟨il,lo⟩ := b.quotient_integral j a 2 (-d)
  obtain ⟨ih,hi⟩ := b.quotient_integral j a 9 d
  have ie : Integrable (fun z => entropy q (u z)) (domainMeasure U) := by
    refine ih.mono' ((continuous_entropy hq).measurable.comp mu).aestronglyMeasurable ?_
    filter_upwards [nn,bound] with z nz hz
    have hn : 0 ≤ entropy q (u z) := Finset.sum_nonneg fun i _ => rel_nonneg (nz i) (hq i)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hz.2
  refine ⟨ie,?_,(integral_mono_ae ie ih (bound.mono fun _ h => h.2)).trans_eq hi⟩
  rw [sub_eq_add_neg,← lo]
  exact integral_mono_ae il ie (bound.mono fun _ h => by simpa only [sub_eq_add_neg] using h.1)

end SpatialRDAttractor.Entry

