module

public import SpatialRelaxation.ProfileIntegral
public import SpatialRelaxation.EntropyEndpoint

@[expose] public section
open MeasureTheory Real
namespace SpatialRDAttractor.Entry

private theorem sharp_rel {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    rel q x ≤ (x-q)^2/q := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hq)) hx.le
  unfold rel
  refine le_trans (b := x*(x/q-1)-x+q) (by linarith only [h]) ?_
  apply le_of_eq
  field_simp
  ring

/-- Every bounded measurable direction admits a positive perturbation
interval with an entropy bound quadratic in the amplitude. -/
theorem sharp_entropy {X S : Type*} [MeasurableSpace X] [Fintype S]
    {ν : Measure X} [IsProbabilityMeasure ν] {q : S → ℝ} (hq : ∀ i, 0 < q i)
    (v : X → S → ℝ) (mv : Measurable v) {K : ℝ} (kp : 0 < K)
    (bound : ∀ᵐ z ∂ν, ∀ i, |v z i| ≤ K) :
    ∃ W δ : ℝ, 0 < W ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ δ →
      let u := fun z i => q i + a*v z i
      (∀ᵐ z ∂ν, ∀ i, 0 < u z i) ∧ Integrable (fun z => entropy q (u z)) ν ∧
      (∫ z, entropy q (u z) ∂ν) ≤ (W*a)^2 := by
  let D := ∑ i, K / q i
  let C := ∑ i, K^2 / q i
  have dn (i) : 0 ≤ K / q i := div_nonneg kp.le (hq i).le
  have dp : 0 ≤ D := Finset.sum_nonneg fun i _ => dn i
  have cp : 0 ≤ C := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg K) (hq i).le
  refine ⟨√(C+1),1/(D+1),by positivity,by positivity,?_⟩
  intro a ap small u
  have pos : ∀ᵐ z ∂ν, ∀ i, 0 < u z i := by
    filter_upwards [bound] with z hz i
    have d : K / q i ≤ D := Finset.single_le_sum (f := fun k => K / q k)
      (fun k _ => dn k) (Finset.mem_univ i)
    have lt : a*K < q i := by
      have e : a*(K/q i) < 1 := lt_of_lt_of_le
        (mul_lt_mul_of_pos_left (d.trans_lt (lt_add_one D)) ap)
        ((le_div_iff₀ (by positivity)).mp small)
      rw [← mul_div_assoc,div_lt_one (hq i)] at e
      exact e
    unfold u
    linarith only [lt,mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).1 ap.le]
  have lim : ∀ᵐ z ∂ν, entropy q (u z) ≤ (√(C+1)*a)^2 := by
    filter_upwards [bound,pos] with z hz pz
    rw [mul_pow,sq_sqrt (by positivity : 0 ≤ C+1)]
    refine le_trans (b := C*a^2) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg a))
    unfold C entropy
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (sharp_rel (hq i) (pz i)).trans ?_
    unfold u
    rw [add_sub_cancel_left,mul_pow,mul_comm (a^2),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr ((hz i).trans (le_abs_self K))) (sq_nonneg a)) (hq i).le
  have mu : Measurable u := Measurable.of_eval fun i =>
    measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp mv))
  have fin : Integrable (fun z => entropy q (u z)) ν := by
    refine (integrable_const ((√(C+1)*a)^2)).mono'
      ((continuous_entropy hq).measurable.comp mu).aestronglyMeasurable ?_
    filter_upwards [lim,pos] with z hz pz
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ entropy q (u z) from
      Finset.sum_nonneg fun i _ => rel_nonneg (pz i).le (hq i))]
  refine ⟨pos,fin,?_⟩
  simpa using integral_mono_ae fin (integrable_const _) lim

end SpatialRDAttractor.Entry

