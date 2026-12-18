module

public import SpatialRelaxation.TimeLaw
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open MeasureTheory Filter Set Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MetricSpace X] {D : Set ℝ} {P H : ℝ → ℝ}

/-- Choose an interior regular slice with controlled energy multiplied by
the interval length. The extra unit in the integrand gives strict slack. -/
theorem regular_anchor (full : ∀ᵐ s : ℝ, 0 < s → s ∈ D)
    {a b : ℝ} (pa : 0 ≤ a) (ab : a < b) (int : IntegrableOn P (Ioc a b)) :
    ∃ s ∈ Ioc a b, s ∈ D ∧ (b-a)*P s ≤ (∫ t in Ioc a b, P t) + (b-a) := by
  let c := ((∫ t in Ioc a b, P t) + (b-a))/(b-a)
  by_contra! bad
  have cmp : ∀ᵐ t ∂volume.restrict (Ioc a b), c ≤ P t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae full] with t ht reg
    exact ((div_lt_iff₀ (sub_pos.mpr ab)).mpr
      (by rw [mul_comm]; exact bad t ht (reg (pa.trans_lt ht.1)))).le
  have v := integral_mono_ae (integrable_const c) int cmp
  rw [setIntegral_const,Real.volume_real_Ioc_of_le ab.le,smul_eq_mul,
    show (b-a)*c = _ from mul_div_cancel₀ _ (sub_pos.mpr ab).ne'] at v
  linarith

/-- Test against the value on one inexpensive intermediate slice. Even
when P is large there, its coefficient is at most the interval length. -/
theorem anchor_modulus (full : ∀ᵐ s : ℝ, 0 < s → s ∈ D)
    (int : ∀ a b, 0 ≤ a → a < b → IntegrableOn P (Ioc a b))
    (mono : MonotoneOn H (Ici 0))
    (dom : ∀ a b, 0 ≤ a → a < b → (∫ t in Ioc a b, P t) + (b-a) ≤ H b-H a)
    (v : ℝ → X)
    (pair : ∀ s ∈ D, 0 < s → ∀ t ∈ D, 0 ≤ t →
      dist (v t) (v s) ^ 2 ≤ |H t-H s| + |t-s| *P s)
    {a b : ℝ} (da : a ∈ D) (db : b ∈ D) (pa : 0 ≤ a) (ab : a ≤ b) :
    dist (v a) (v b) ^ 2 ≤ 8*(H b-H a) := by
  rcases ab.eq_or_lt with rfl | lt
  · simp
  obtain ⟨s,hs,ds,w⟩ := regular_anchor full pa lt (int a b pa lt)
  have ps := pa.trans_lt hs.1
  have pb := pa.trans ab
  have x := pair s ds ps a da pa
  have y := pair s ds ps b db pb
  have left := mono (show a ∈ Ici 0 from pa) ps.le hs.1.le
  have right := mono (show s ∈ Ici 0 from ps.le) pb hs.2
  rw [abs_of_nonpos (sub_nonpos.mpr left),abs_of_nonpos (sub_nonpos.mpr hs.1.le)] at x
  rw [abs_of_nonneg (sub_nonneg.mpr right),abs_of_nonneg (sub_nonneg.mpr hs.2)] at y
  have tr := pow_le_pow_left₀ dist_nonneg (dist_triangle_right (v a) (v b) (v s)) 2
  linarith only [tr,x,y,sq_nonneg (dist (v a) (v s)-dist (v b) (v s)),
    w.trans (dom a b pa lt),left,right]

/-- Extend a path from the regular slices, including its prescribed trace. -/
theorem extend_modulus [CompleteSpace X] (full : ∀ᵐ t : ℝ, 0 < t → t ∈ D)
    (zero : 0 ∈ D) (cont : ContinuousOn H (Ici 0)) (v : ℝ → X)
    (bound : ∀ a ∈ D, ∀ b ∈ D, 0 ≤ a → a ≤ b →
        dist (v a) (v b)^2 ≤ 8*(H b-H a)) :
    ∃ w : ℝ → X, Continuous w ∧ w 0 = v 0 ∧ ∀ᵐ t : ℝ, 0 < t → w t = v t := by
  let d := fun t : ℝ => max t 0
  let A := {t | d t ∈ D}
  have dense : Dense A := by
    apply Measure.dense_of_ae (μ := volume)
    filter_upwards [full] with t ht
    change max t 0 ∈ D
    rcases le_or_gt t 0 with h | h
    · simpa [max_eq_right h] using zero
    simpa [max_eq_left h.le] using ht h
  let f := fun t : A => v (d t)
  have cd : Continuous (H ∘ d) :=
    cont.comp_continuous (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  have cmp (x y : A) : dist (f x) (f y)^2 ≤ 8*dist ((H ∘ d) x) ((H ∘ d) y) := by
    simp only [Real.dist_eq,Function.comp_apply]
    rcases le_total (d x) (d y) with p | p
    · rw [abs_sub_comm]
      exact (bound _ x.property _ y.property (le_max_right _ _) p).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    rw [dist_comm]
    exact (bound _ y.property _ x.property (le_max_right _ _) p).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have cauchy (t : ℝ) : Cauchy (map f (comap ((↑) : A → ℝ) (𝓝 t))) := by
    have := dense.comap_val_nhds_neBot t
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε ep => ?_⟩
    let V := {x : A | dist ((H ∘ d) x) ((H ∘ d) t) < ε^2/16}
    have hv : V ∈ comap ((↑) : A → ℝ) (𝓝 t) :=
      by
        have h : (H ∘ d) ⁻¹' Metric.ball ((H ∘ d) t) (ε^2/16) ∈ 𝓝 t :=
          cd.continuousAt (Metric.ball_mem_nhds _ (by positivity))
        exact preimage_mem_comap h
    refine ⟨f '' V,image_mem_map hv,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have u := dist_triangle_right ((H ∘ d) x) ((H ∘ d) y) ((H ∘ d) t)
    unfold V at hx hy
    simp only [mem_ofPred_eq] at hx hy
    nlinarith only [u,hx,hy,cmp x y,ep,dist_nonneg (x := f x) (y := f y)]
  let di := dense.isDenseInducing_val
  have ext (s : A) : di.extend f s = f s :=
    di.extend_eq' (fun t => CompleteSpace.complete (cauchy t)) s
  refine ⟨_,di.continuous_extend_of_cauchy cauchy,?_,?_⟩
  · simpa [f,d] using ext ⟨0,show max (0:ℝ) 0 ∈ D by simpa using zero⟩
  filter_upwards [full] with t ht pt
  simpa [f,d,max_eq_left pt.le] using ext ⟨t,show max t 0 ∈ D by
    simpa [max_eq_left pt.le] using ht pt⟩

end SpatialRDAttractor.Entry
