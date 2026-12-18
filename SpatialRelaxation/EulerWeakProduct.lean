module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open MeasureTheory Real Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem prod_bound {f g : X → ℝ} (mf : MemLp f 2 μ) (mg : MemLp g 2 μ) :
    |∫ z, f z * g z ∂μ| ≤ √(∫ z, (f z)^2 ∂μ) * √(∫ z, (g z)^2 ∂μ) := by
  have af : MemLp (fun z => |f z|) (ENNReal.ofReal 2) μ := by
    simpa [Real.norm_eq_abs] using mf.norm
  have ag : MemLp (fun z => |g z|) (ENNReal.ofReal 2) μ := by
    simpa [Real.norm_eq_abs] using mg.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => abs_nonneg (f x)) (Eventually.of_forall fun x => abs_nonneg (g x))
    af ag
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs,abs_mul]
  simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using h

/-- A bounded test varying almost everywhere can be paired with a weakly
converging field. Its difference from the limiting test tends to zero in L². -/
theorem euler_weak_product {u : ℕ → X → ℝ} {v : X → ℝ} {B H : ℝ}
    {b : ℕ → X → ℝ} {c : X → ℝ}
    (mu : ∀ j, MemLp (u j) 2 μ) (_mv : MemLp v 2 μ) (hu : ∀ j, (∫ z, (u j z)^2 ∂μ) ≤ H)
    (weak : ∀ x : Lp ℝ 2 μ, Tendsto (fun j => ∫ z, u j z*x z ∂μ) atTop (𝓝 (∫ z, v z*x z ∂μ)))
    (mb : ∀ j, Measurable (b j)) (mc : Measurable c)
    (bb : ∀ j, ∀ᵐ z ∂μ, |b j z| ≤ B) (bc : ∀ᵐ z ∂μ, |c z| ≤ B)
    (cv : ∀ᵐ z ∂μ, Tendsto (fun j => b j z) atTop (𝓝 (c z))) :
    Tendsto (fun j => ∫ z, u j z*b j z ∂μ) atTop (𝓝 (∫ z, v z*c z ∂μ)) := by
  have im : MemLp c 2 μ := MemLp.of_bound mc.aestronglyMeasurable B bc
  have ib (j) : MemLp (b j) 2 μ := MemLp.of_bound (mb j).aestronglyMeasurable B (bb j)
  have fixed : Tendsto (fun j => ∫ z, u j z*c z ∂μ) atTop (𝓝 (∫ z, v z*c z ∂μ)) := by
    have eq (f : X → ℝ) : (∫ z, f z * im.toLp c z ∂μ) = ∫ z, f z*c z ∂μ :=
      integral_congr_ae ((ae_eq_refl f).mul im.coeFn_toLp)
    simp_rw [← eq]
    exact weak (im.toLp c)
  have sq : Tendsto (fun j => ∫ z, (b j z - c z)^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => (B+B)^2)
      (Eventually.of_forall fun j => (((mb j).sub mc).pow_const (2:ℕ)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun j => ?_
      filter_upwards [bb j,bc] with z hj hz
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hj hz)) 2
    filter_upwards [cv] with z hz
    simpa using (hz.sub_const (c z)).pow 2
  have up := sq.sqrt.const_mul (√H)
  rw [Real.sqrt_zero,mul_zero] at up
  have err : Tendsto (fun j => ∫ z, u j z*(b j z-c z) ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) up
    rw [Real.norm_eq_abs]
    exact (prod_bound (mu j) ((ib j).sub im)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hu j)) (Real.sqrt_nonneg _))
  have h := err.add fixed
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  have i1 : Integrable (fun z => u j z*b j z) μ := (mu j).integrable_mul (ib j)
  have i2 : Integrable (fun z => u j z*c z) μ := (mu j).integrable_mul im
  simp only [mul_sub,integral_sub i1 i2,sub_add_cancel]

end SpatialRDAttractor.Entry
