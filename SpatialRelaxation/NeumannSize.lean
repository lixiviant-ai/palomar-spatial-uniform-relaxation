module

public import SpatialRelaxation.NeumannLinear

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} {χ : (S → ℝ) → ℝ}

private theorem cut_square_cost (hq : ∀ i, 0 < q i) (sc : ContDiff ℝ ∞ χ)
    (kc : HasCompactSupport χ) (i : S) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, (∀ k, 0 ≤ z k) → (cutCoordinate q χ i z)^2 ≤ C * entropy q z := by
  obtain ⟨sm,kg⟩ := smooth_coordinate q sc kc i
  let f := cutCoordinate q χ i
  have z : f q = 0 := by simp [f,cutCoordinate]
  have d : DifferentiableAt ℝ f q := sm.differentiable (by simp) q
  have flat : fderiv ℝ (f*f) q = 0 := by
    rw [fderiv_mul d d]
    simp only [z,zero_smul,add_zero]
  obtain ⟨C,cp,h⟩ := entropy_taylor hq (sm.mul sm |>.of_le (by simp))
    kg.mul_right (by simp [cutCoordinate]) flat
  exact ⟨C,cp,fun x hx => by rw [sq]; exact (le_abs_self _).trans (h x hx)⟩

private theorem projection_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v w e H : X → ℝ} {C L : ℝ}
    (iv : Integrable (fun x => e x * v x) μ) (mv : AEStronglyMeasurable v μ)
    (mw : AEStronglyMeasurable w μ) (me : AEStronglyMeasurable e μ)
    (ih : Integrable H μ) (lp : 0 < L) (be : ∀ᵐ x ∂μ, |e x| ≤ L)
    (err : ∀ᵐ x ∂μ, |v x-w x| ≤ C*H x) :
    |(∫ x, e x * v x ∂μ) - ∫ x, e x * w x ∂μ| ≤ L*C*(∫ x, H x ∂μ) := by
  have b : ∀ᵐ x ∂μ, ‖e x * v x - e x * w x‖ ≤ L*C*H x := by
    filter_upwards [be,err] with x hx he
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left he lp.le)
  have id : Integrable (fun x => e x * v x - e x * w x) μ :=
    (ih.const_mul (L*C)).mono' ((me.mul mv).sub (me.mul mw)) b
  have iw : Integrable (fun x => e x * w x) μ := by
    refine (iv.sub id).congr ?_
    filter_upwards with x
    exact sub_sub_cancel _ _
  rw [← integral_sub iv iw,← integral_const_mul,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae id.norm (ih.const_mul _) b)

/-- One constant works for every profile and every species in the mode.
The leading bound uses the L² normalization of the eigenfunction, and only
the two projection errors require its essential supremum. -/
theorem mode_size (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i) (sc : ContDiff ℝ ∞ χ)
    (kc : HasCompactSupport χ) (hc : χ =ᶠ[𝓝 q] 1) (bounds : ∀ z, χ z ∈ Icc (0:ℝ) 1)
    (b : NeumannBasis U) (j : b.ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : (Fin n → ℝ) → S → ℝ, AEMeasurable u (domainMeasure U) →
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) → ∀ i,
        let E := ∫ x, entropy q (u x) ∂domainMeasure U
        let y := modeVector b j q χ u i
        |y| ≤ C*√E ∧
        |y - 2*(∫ x, b.e j x * (√(u x i)-√(q i)) ∂domainMeasure U)| ≤ C*E ∧
        |y - ∫ x, b.e j x * ((u x i-q i)/√(q i)) ∂domainMeasure U| ≤ C*E := by
  let _ := domainProbability op bd ne
  obtain ⟨L,lp,be⟩ := b.bounded op bd ne lip j
  obtain ⟨D,dp,err⟩ := neumann_cut_cost hq hc (ζ := 0) EventuallyEq.rfl
    (fun z => ⟨bounds z,by simp⟩)
  choose A ap cost using cut_square_cost hq sc kc
  let M := ∑ i, √(A i)
  have mp : 0 ≤ M := Finset.sum_nonneg fun _ _ => sqrt_nonneg _
  refine ⟨M+L*D,by positivity,?_⟩
  intro u mu nn ih i E y
  have ep : 0 ≤ E := integral_nonneg_of_ae (nn.mono fun x hx =>
    Finset.sum_nonneg fun k _ => rel_nonneg (hx k) (hq k))
  let v := fun x => cutCoordinate q χ i (u x)
  have mv : AEStronglyMeasurable v (domainMeasure U) :=
    ((smooth_coordinate q sc kc i).1.continuous.measurable.comp_aemeasurable mu).aestronglyMeasurable
  have pv : MemLp v 2 (domainMeasure U) := by
    apply (memLp_two_iff_integrable_sq_norm mv).mpr
    refine (ih.const_mul (A i)).mono' (mv.norm.pow 2) ?_
    filter_upwards [nn] with x hx
    simp only [Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (v x))]
    exact cost i _ hx
  have iv := (Lp.memLp (b.e j)).integrable_mul pv
  have me := (Lp.memLp (b.e j)).aestronglyMeasurable
  constructor
  · have sqv : ‖pv.toLp‖^2 ≤ A i * E := by
      unfold E
      rw [domainL2_norm_sq,← integral_const_mul]
      refine integral_mono_ae (Lp.memLp pv.toLp).integrable_sq (ih.const_mul _) ?_
      filter_upwards [nn,pv.coeFn_toLp] with x hx ex
      rw [ex]
      exact cost i _ hx
    have eq : y = inner ℝ (b.e j) pv.toLp := by
      rw [domainL2_inner]
      refine integral_congr_ae ?_
      filter_upwards [pv.coeFn_toLp] with x hx
      exact congrArg (fun r => b.e j x * r) hx.symm
    have s := le_sqrt_of_sq_le sqv
    rw [sqrt_mul (ap i).le] at s
    have a : √(A i) ≤ M := Finset.single_le_sum (f := fun l => √(A l))
      (fun _ _ => sqrt_nonneg _) (Finset.mem_univ i)
    rw [eq]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.e.orthonormal.norm_eq_one,one_mul]
    exact s.trans (mul_le_mul_of_nonneg_right (a.trans (le_add_of_nonneg_right (by positivity)))
      (sqrt_nonneg _))
  have major : L*D*E ≤ (M+L*D)*E := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left mp) ep
  have mc : AEMeasurable (fun x => u x i) (domainMeasure U) :=
    (measurable_pi_apply i).comp_aemeasurable mu
  constructor
  · have m : AEStronglyMeasurable (fun x => 2*(√(u x i)-√(q i))) (domainMeasure U) :=
      (aemeasurable_const.mul (mc.sqrt.sub aemeasurable_const)).aestronglyMeasurable
    have e := projection_error iv mv m me ih lp be (nn.mono fun x hx => ((err _ hx).2 i).2)
    rw [← integral_const_mul]
    simp_rw [mul_left_comm 2 (b.e j _)]
    exact e.trans major
  · have m : AEStronglyMeasurable (fun x => (u x i-q i)/√(q i)) (domainMeasure U) :=
      ((mc.sub aemeasurable_const).div aemeasurable_const).aestronglyMeasurable
    exact (projection_error iv mv m me ih lp be (nn.mono fun x hx => ((err _ hx).2 i).1)).trans major

end SpatialRDAttractor.Entry
