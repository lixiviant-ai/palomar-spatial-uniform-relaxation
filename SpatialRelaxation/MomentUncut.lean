module

public import SpatialRelaxation.Entropy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Recovering untruncated mass and L¹ convergence from moments of a cutoff. -/

@[expose] public section

open Real Set MeasureTheory Filter Topology

namespace SpatialRDAttractor.Entry

/-- The entropy dual inequality controls the removed mass with weight 1-c.
The remaining error is controlled by the variance of the retained part. -/
private theorem uncut_point {q z v c a : ℝ} (hq : 0 < q) (hv : 0 ≤ v)
    (hc : c ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    a * |v-z| ≤ rel q v + q * (exp a - 1) * (1-c) + 1 +
      a^2 * ((c*v)^2 - 2*z*(c*v) + z^2) := by
  have part : a * (v-c*v) ≤ rel q v + q * (exp a - 1) * (1-c) := by
    have hd := mul_le_mul_of_nonneg_right (rel_dual hv hq a) (sub_nonneg.mpr hc.2)
    linarith only [hd,mul_nonneg hc.1 (rel_nonneg hv hq)]
  have err : a * |c*v-z| ≤ 1 + a^2 * ((c*v)^2 - 2*z*(c*v) + z^2) := by
    have h := sq_nonneg (a * |c*v-z| - 1)
    rw [sub_sq, mul_pow, sq_abs] at h
    linarith only [h,mul_nonneg ha.le (abs_nonneg (c*v-z))]
  have tri := abs_sub_le v (c*v) z
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hv hc.2))] at tri
  linarith only [part,err,mul_le_mul_of_nonneg_left tri ha.le]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {q z B : ℝ} {v c : ℕ → X → ℝ}

/-- Convergence of the cutoff to one in mean and of its first two weighted
moments to those of a constant implies L¹ convergence of the original
concentrations under a common entropy bound. -/
theorem uncut_limit (hq : 0 < q) (_hz : 0 ≤ z) (_mv : ∀ j, Measurable (v j))
    (nn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ v j x) (iv : ∀ j, Integrable (v j) μ)
    (ie : ∀ j, Integrable (fun x => rel q (v j x)) μ)
    (bd : ∀ j, (∫ x, rel q (v j x) ∂μ) ≤ B)
    (mc : ∀ j, Measurable (c j)) (rc : ∀ j, ∀ᵐ x ∂μ, c j x ∈ Icc (0:ℝ) 1)
    (hc : Tendsto (fun j => ∫ x, c j x ∂μ) atTop (𝓝 1))
    (hm : Tendsto (fun j => ∫ x, c j x * v j x ∂μ) atTop (𝓝 z))
    (hs : Tendsto (fun j => ∫ x, (c j x * v j x)^2 ∂μ) atTop (𝓝 (z^2)))
    (isq : ∀ j, Integrable (fun x => (c j x * v j x)^2) μ) :
    Tendsto (fun j => ∫ x, |v j x-z| ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun j => hb.trans_le (integral_nonneg fun _ => abs_nonneg _)
  intro ε he
  let a := (|B| + 2) / ε
  have ha : 0 < a := by unfold a; positivity
  have hε : B + 1 < a * ε := by
    unfold a
    rw [div_mul_cancel₀ _ he.ne']
    linarith [le_abs_self B]
  let D := q * (exp a - 1)
  have limit : Tendsto (fun j =>
      B + D * (1 - ∫ x, c j x ∂μ) + 1 +
      a^2 * ((∫ x, (c j x * v j x)^2 ∂μ) -
        2*z*(∫ x, c j x * v j x ∂μ) + z^2)) atTop (𝓝 (B + 1)) := by
    have h := ((((hc.const_sub 1).const_mul D).const_add B).add_const 1).add
      (((hs.sub (hm.const_mul (2*z))).add_const (z^2)).const_mul (a^2))
    rw [show B + D * (1 - 1) + 1 + a^2 * (z^2 - 2*z*z + z^2) = B + 1 by ring] at h
    exact h
  filter_upwards [limit.eventually (gt_mem_nhds hε)] with j hj
  apply lt_of_mul_lt_mul_left _ ha.le
  refine lt_of_le_of_lt ?_ hj
  have bounded : ∀ᵐ x ∂μ, ‖c j x‖ ≤ 1 :=
    (rc j).mono fun _ h => (Real.norm_of_nonneg h.1).le.trans h.2
  have ic : Integrable (c j) μ :=
    (integrable_const (1:ℝ)).mono' (mc j).aestronglyMeasurable bounded
  have iw : Integrable (fun x => c j x * v j x) μ :=
    (iv j).bdd_mul (mc j).aestronglyMeasurable bounded
  have i1 : Integrable (fun x => 1 - c j x) μ := (integrable_const _).sub ic
  have i2 : Integrable (fun x => (c j x * v j x)^2 - 2*z*(c j x * v j x)) μ :=
    (isq j).sub (iw.const_mul _)
  have i3 : Integrable (fun x => (c j x * v j x)^2 - 2*z*(c j x * v j x) + z^2) μ :=
    i2.add (integrable_const _)
  have i4 : Integrable (fun x => rel q (v j x) + D * (1 - c j x)) μ :=
    (ie j).add (i1.const_mul D)
  have i5 : Integrable (fun x => rel q (v j x) + D * (1 - c j x) + 1) μ :=
    i4.add (integrable_const _)
  have il : Integrable (fun x => |v j x-z|) μ := ((iv j).sub (integrable_const z)).abs
  have bound := integral_mono_ae (il.const_mul a) (i5.add (i3.const_mul (a^2))) (by
    filter_upwards [nn j,rc j] with x hx hx'
    exact uncut_point hq hx hx' ha)
  simp only [Pi.add_apply] at bound
  rw [integral_const_mul,integral_add i5 (i3.const_mul _),integral_add i4 (integrable_const _),
    integral_add (ie j) (i1.const_mul _), integral_const_mul, integral_sub (integrable_const _) ic,
    integral_const_mul,integral_add i2 (integrable_const _),
    integral_sub (isq j) (iw.const_mul _),integral_const_mul] at bound
  simp only [integral_const, probReal_univ, one_smul] at bound
  exact bound.trans (add_le_add_left (add_le_add_left (add_le_add_left (bd j) _) _) _)

end SpatialRDAttractor.Entry

