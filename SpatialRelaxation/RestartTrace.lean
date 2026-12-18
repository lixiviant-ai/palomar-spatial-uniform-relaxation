module

public import SpatialRelaxation.RestartLaw
public import SpatialRelaxation.EdgeLimit

/-! Recovery of the moving-test value at an arbitrary positive time from
continuous L¹ species representatives. The approach sequence may depend on the test. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

namespace MovingTest

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {η : ℝ × (Fin n → ℝ) → ℝ} {lo hi : ℝ}

private theorem approach {P : ℝ → Prop} (full : ∀ᵐ t : ℝ, P t) (t : ℝ) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 t) ∧ ∀ j, t < s j ∧ P (s j) := by
  have ex (j : ℕ) : ∃ r ∈ Ioo t (t + 1/((j:ℝ)+1)), P r :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_of_pos_right _ (by positivity))).ne'
      (ae_restrict_of_ae full)
  choose s mem good using ex
  refine ⟨s,?_,fun j => ⟨(mem j).1,good j⟩⟩
  have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  rw [add_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun j => (mem j).1.le) (fun j => (mem j).2.le)

theorem endpoint (h : AverageData μ N A b u₀ u p lo hi)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (s : ContDiff ℝ ∞ η) (k : HasCompactSupport η)
    {v : S → ℝ → Lp ℝ 1 μ} (c : ∀ i, Continuous (v i))
    (rep : ∀ i, ∀ᵐ t : ℝ, 0 < t → ⇑(v i t) =ᵐ[μ] fun x => u t x i)
    (a : ℝ) (pa : 0 < a) :
    (∫ x, η (a,x) * φ (fun i => v i a x) ∂μ) =
      primitive (∫ x, η (0,x) * φ (u₀ x) ∂μ)
        (fun t => avg μ (source N φ η u p A) t + avg μ (transport φ η u b) t) a := by
  let V := fun t => avg μ (source N φ η u p A) t + avg μ (transport φ η u b) t
  let r := ∫ x, η (0,x) * φ (u₀ x) ∂μ
  have it := integrable h mb bb sm kg s k
  have iv (T : ℝ) (tp : 0 < T) : IntervalIntegrable V volume 0 T := by
    rw [intervalIntegrable_iff,uIoc_of_le tp.le]
    exact (it T tp).2.1.integral_prod_left.add (it T tp).2.2.integral_prod_left
  have e := (law h mb bb sm kg s k).endpoint (fun T tp => by
    rw [intervalIntegrable_iff,uIoc_of_le tp.le]
    exact (it T tp).1.integral_prod_left) iv
  obtain ⟨t,lim,reg⟩ := approach (e.and (ae_all_iff.mpr rep)) a
  let z (t : ℝ) (x : Fin n → ℝ) (i : S) := v i t x
  let w (j : ℕ) (x : Fin n → ℝ) := z (t j) x - z a x
  have d (i) : Tendsto (fun j => ∫ x, |w j x i - (0 : S → ℝ) i| ∂μ) atTop (𝓝 0) := by
    have l := tendsto_iff_dist_tendsto_zero.mp (((c i).tendsto a).comp lim)
    refine l.congr fun j => ?_
    change dist (v i (t j)) (v i a) = _
    simp only [L1.dist_eq_integral_dist,w,z,Pi.zero_apply,Pi.sub_apply,sub_zero,Real.dist_eq]
  obtain ⟨σ,mono,cv⟩ := slice_constant_subseq (μ := μ) (u := w) (z := 0)
    (fun j i => (L1.integrable_coeFn (v i (t j))).sub (L1.integrable_coeFn (v i a))) d
  have l := lim.comp mono.tendsto_atTop
  have pc : ContinuousAt (primitive r V) a := by
    have cc := (primitiveAC r (iv (a+1) (by positivity))).continuousOn
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ a+1)] at cc
    exact cc.continuousAt (Icc_mem_nhds pa (lt_add_one _))
  let F (j : ℕ) (x : Fin n → ℝ) := η (t (σ j),x) * φ (z (t (σ j)) x)
  have pe (j : ℕ) : (∫ x, F j x ∂μ) = primitive r V (t (σ j)) := by
    have p' := pa.trans (reg (σ j)).1
    refine Eq.trans ?_ ((reg (σ j)).2.1 p'.le)
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr fun i => (reg (σ j)).2.2 i p'] with x hx
    exact congrArg (fun y => η (t (σ j),x) * φ y) (funext hx)
  refine tendsto_nhds_unique (f := fun j => ∫ x, F j x ∂μ) ?_
    ((pc.tendsto.comp l).congr fun j => (pe j).symm)
  obtain ⟨C,hC⟩ := bound_compact_derivative sm kg
  obtain ⟨D,hD⟩ := k.exists_bound_of_continuous s.continuous
  refine tendsto_integral_of_dominated_convergence (fun _ => |D| * |C|) ?_ (integrable_const _) ?_ ?_
  · intro j
    have m : Measurable (z (t (σ j))) :=
      Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable
    exact ((s.continuous.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (sm.continuous.measurable.comp m)).aestronglyMeasurable
  · intro j
    refine Eventually.of_forall fun x => ?_
    unfold F
    rw [norm_mul]
    exact mul_le_mul ((hD _).trans (le_abs_self _)) ((hC _).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  filter_upwards [cv] with x hx
  have hz : Tendsto (fun j => z (t (σ j)) x) atTop (𝓝 (z a x)) := by
    simpa only [w,zero_add,sub_add_cancel] using hx.add_const (z a x)
  exact ((s.continuous.tendsto (a,x)).comp (l.prodMk_nhds tendsto_const_nhds)).mul
    ((sm.continuous.tendsto _).comp hz)

end MovingTest
end SpatialRDAttractor.Entry

