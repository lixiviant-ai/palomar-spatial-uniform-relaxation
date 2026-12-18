module

public import SpatialRelaxation.TiltIntegral
public import SpatialRelaxation.EntropyEndpoint

@[expose] public section
open MeasureTheory Filter Topology Real
namespace SpatialRDAttractor.Entry
variable {S X : Type*} [Fintype S] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {q : S → ℝ} {B : ℝ}

private theorem dual_clip {u v : S → ℝ} {a : ℝ} (ap : 0 < a) (hq : ∀ i, 0 < q i)
    (nu : ∀ i, 0 ≤ u i) (nv : ∀ i, 0 ≤ v i) (i : S) :
    a*|u i-v i| ≤ min (a*|u i-v i|) (q i*(exp a-1)) + (entropy q u + entropy q v) := by
  have hu : rel (q i) (u i) ≤ entropy q u :=
    Finset.single_le_sum (f := fun j => rel (q j) (u j))
      (fun j _ => rel_nonneg (nu j) (hq j)) (Finset.mem_univ i)
  have hv : rel (q i) (v i) ≤ entropy q v :=
    Finset.single_le_sum (f := fun j => rel (q j) (v j))
      (fun j _ => rel_nonneg (nv j) (hq j)) (Finset.mem_univ i)
  have eu := (rel_nonneg (nu i) (hq i)).trans hu
  have ev := (rel_nonneg (nv i) (hq i)).trans hv
  rw [← min_add_add_right]
  refine le_min (le_add_of_nonneg_right (add_nonneg eu ev)) ?_
  rcases le_total (v i) (u i) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [rel_dual (nu i) (hq i) a,mul_nonneg ap.le (nv i)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [rel_dual (nv i) (hq i) a,mul_nonneg ap.le (nu i)]

theorem euler_l1 {u : ℕ → X → S → ℝ} {v : X → S → ℝ} (hq : ∀ i, 0 < q i)
    (mu : ∀ j, Measurable (u j)) (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (fin : ∀ j, Integrable (fun x => entropy q (u j x)) μ)
    (bd : ∀ j, (∫ x, entropy q (u j x) ∂μ) ≤ B)
    (mv : Measurable v) (nv : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i)
    (iv : Integrable (fun x => entropy q (v x)) μ)
    (bv : (∫ x, entropy q (v x) ∂μ) ≤ B)
    (cv : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x))) (i : S) :
    Tendsto (fun j => ∫ x, |u j x i - v x i| ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε ep
  let a := (2*|B|+2)/ε
  have ap : 0 < a := by unfold a; positivity
  let C := q i*(exp a-1)
  have cp : 0 ≤ C := mul_nonneg (hq i).le (sub_nonneg.mpr (one_le_exp_iff.mpr ap.le))
  let F := fun j x => min (a*|u j x i-v x i|) C
  have iu (j) := entropy_integrable_coord hq (mu j).aemeasurable (nn j) (fin j) i
  have iw := entropy_integrable_coord hq mv.aemeasurable nv iv i
  have im (j) : Integrable (F j) μ := by
    have m : Measurable (fun x => a*|u j x i-v x i|) :=
      (continuous_abs.measurable.comp (((measurable_pi_apply i).comp (mu j)).sub
        ((measurable_pi_apply i).comp mv))).const_mul a
    refine (integrable_const C).mono' (m.min measurable_const).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ F j x from le_min
      (mul_nonneg ap.le (abs_nonneg _)) cp)]
    exact min_le_right _ _
  have lim : Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun j => (im j).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards with j
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ F j x from le_min
        (mul_nonneg ap.le (abs_nonneg _)) cp)]
      exact min_le_right _ _
    filter_upwards [cv] with x hx
    have h := (((tendsto_pi_nhds.mp hx i).sub_const (v x i)).abs.const_mul a).min
      (tendsto_const_nhds (x := C))
    simpa only [sub_self,abs_zero,mul_zero,min_eq_left cp] using h
  rw [integral_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have g : Integrable (fun x => |u j x i-v x i|) μ := ((iu j).sub iw).abs
  have est := integral_mono_ae (g.const_mul a) ((im j).add ((fin j).add iv)) (by
    filter_upwards [nn j,nv] with x hx hy
    exact dual_clip ap hq hx hy i)
  rw [integral_const_mul,integral_add' (im j) ((fin j).add iv),integral_add' (fin j) iv] at est
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  apply lt_of_mul_lt_mul_left _ ap.le
  rw [show a*ε = 2*|B|+2 by unfold a; field_simp]
  linarith only [est,hj,bd j,bv,le_abs_self B]

end SpatialRDAttractor.Entry
