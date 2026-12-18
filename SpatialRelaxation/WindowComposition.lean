module

public import SpatialRelaxation.PresenceParts
public import SpatialRelaxation.ShellCutCore
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Real Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

private theorem window_l1_of_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {d : ℕ → X → ℝ}
    (mem : ∀ j, MemLp (d j) 2 μ)
    (lim : Tendsto (fun j => ∫ x, (d j x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |d j x| ∂μ) atTop (𝓝 0) := by
  have up := lim.sqrt.mul_const (√(∫ _ : X, (1 : ℝ) ∂μ))
  rw [sqrt_zero, zero_mul] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
    (fun j => integral_nonneg fun _ => abs_nonneg _) ?_
  intro j
  have hd : MemLp (fun x => |d j x|) (ENNReal.ofReal 2) μ := by
    simpa [Real.norm_eq_abs] using (mem j).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => abs_nonneg (d j x)) (Eventually.of_forall fun _ => zero_le_one)
    hd (memLp_const (1 : ℝ))
  simpa only [mul_one, Real.rpow_two, one_pow, sq_abs, ← Real.sqrt_eq_rpow] using h

/-- Extract one family of ambient approximations with almost everywhere
convergence of the values and L² convergence of the full gradient. -/
private theorem window_approx {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {v : (Fin n → ℝ) → ℝ} {w : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient μ v w) :
    ∃ f : ℕ → (Fin n → ℝ) → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (v x))) ∧
      Tendsto (fun j => ∫ x, ∑ k, (coordGradient (f j) x k - w x k)^2 ∂μ) atTop (𝓝 0) ∧
      (∀ j k, MemLp (fun x => coordGradient (f j) x k) 2 μ) := by
  obtain ⟨hv, hw, f, sm, fv, fw, val, grad⟩ := h
  have diff (j : ℕ) := (fv j).sub hv
  have v1 := window_l1_of_square (d := fun j => f j - v) diff (by
    apply val.congr'
    filter_upwards with j
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.sub_apply, ← neg_sub (v x), neg_sq])
  have vnorm : Tendsto (fun j => eLpNorm (f j - v) 1 μ) atTop (𝓝 0) := by
    have lim := ENNReal.tendsto_ofReal v1
    rw [ENNReal.ofReal_zero] at lim
    apply lim.congr'
    filter_upwards with j
    have integ := (diff j).integrable (by norm_num)
    rw [eLpNorm_one_eq_lintegral_enorm integ.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm integ]
    simp only [Real.norm_eq_abs]
  obtain ⟨σ, mono, ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero vnorm).exists_seq_tendsto_ae
  exact ⟨f ∘ σ, fun j => sm _, ae, grad.comp mono.tendsto_atTop, fun j k => fw _ k⟩

variable {S : Type*} [Fintype S] {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {v : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    {f : (S → ℝ) → ℝ} {C : ℝ}

private theorem window_square_compact (kf : HasCompactSupport f) :
    HasCompactSupport (fun z : S → ℝ => f (fun i => z i ^ 2)) := by
  obtain ⟨R, hR⟩ := kf.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (√R))
  intro z hz
  have hh : ‖(fun i => z i ^ 2)‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hR (subset_tsupport f hz))
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  apply le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm (fun i => z i ^ 2) i).trans hh))

private theorem window_square_chain (hf : ContDiff ℝ 1 f) (x a : S → ℝ) :
    fderiv ℝ (fun z : S → ℝ => f (fun i => z i ^ 2)) x a =
      fderiv ℝ f (fun i => x i ^ 2) (fun i => 2*x i*a i) := by
  let F := fun z : S → ℝ => fun i => z i ^ 2
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2
  have hline : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
  have hs : HasDerivAt (fun t : ℝ => F (x + t • a)) (fun i => 2*x i*a i) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [F] using ((hasDerivAt_pi.mp hline i).fun_pow 2)
  have he := ((hf.comp hF).differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)
  exact he.unique ((hf.differentiable one_ne_zero (F x)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hs (by simp))


private theorem window_op {L : (S → ℝ) →L[ℝ] ℝ} {B : ℝ} (hb : ‖L‖ ≤ B)
    (a : S → ℝ) : (L a)^2 ≤ B^2 * ∑ i, a i ^ 2 := by
  have hs : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hu : ‖a‖ ≤ √(∑ i, a i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => a j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hu' := (L.le_opNorm a).trans (mul_le_mul hb hu (norm_nonneg _) ((norm_nonneg _).trans hb))
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt hs] using
    pow_le_pow_left₀ (norm_nonneg _) hu' 2

private theorem window_young {η : ℝ} (hη : 0 < η) (u v : ℝ) :
    u^2 ≤ (1+η)*v^2 + (1+η⁻¹)*(u-v)^2 := by
  field_simp
  linarith only [sq_nonneg (η*v - (u-v))]

private theorem variance_limit [IsProbabilityMeasure μ] {g : ℕ → (Fin n → ℝ) → ℝ}
    {u : (Fin n → ℝ) → ℝ} (mg : ∀ j, Measurable (g j)) (mu : Measurable u)
    {D : ℝ} (hb : ∀ j x, ‖g j x‖ ≤ D) (hu : ∀ x, ‖u x‖ ≤ D)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => g j x) atTop (𝓝 (u x))) :
    Integrable u μ ∧ Integrable (fun x => (u x - ∫ y, u y ∂μ)^2) μ ∧
    Tendsto (fun j => ∫ x, (g j x - ∫ y, g j y ∂μ)^2 ∂μ) atTop
      (𝓝 (∫ x, (u x - ∫ y, u y ∂μ)^2 ∂μ)) := by
  have hi := tendsto_integral_of_dominated_convergence (fun _ => D)
    (fun j => (mg j).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall (hb j)) ht
  have bound {w : (Fin n → ℝ) → ℝ} (hw : ∀ x, ‖w x‖ ≤ D) (x) :
      ‖(w x - ∫ y, w y ∂μ)^2‖ ≤ (D+D)^2 := by
    have h1 : ‖∫ y, w y ∂μ‖ ≤ D := by
      simpa using (norm_integral_le_of_norm_le_const (μ := μ)
        (Eventually.of_forall hw))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hw x) h1)) _
  refine ⟨(integrable_const D).mono' mu.aestronglyMeasurable (Eventually.of_forall hu),
    (integrable_const ((D+D)^2)).mono' ((mu.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (bound hu)), ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ => (D+D)^2)
    (fun j => (((mg j).sub measurable_const).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall (bound (hb j)))
    (ht.mono fun _ hx => (hx.sub hi).pow 2)


set_option maxHeartbeats 375000 in
private theorem window_vector [IsProbabilityMeasure μ] (hc : 0 ≤ C)
    (hp : ∀ F : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 F →
      (∫ x, (F x - ∫ y, F y ∂μ)^2 ∂μ) ≤ C * ∫ x, ∑ k, coordGradient F x k ^ 2 ∂μ)
    (mv : Measurable v) (mp : Measurable p)
    (h : ∀ i, SobolevGradient μ (fun x => v x i) (fun x k => p x k i))
    (hf : ContDiff ℝ 1 f) (kf : HasCompactSupport f) :
    Integrable (fun x => f (v x)) μ ∧
    Integrable (fun x => (f (v x) - ∫ y, f (v y) ∂μ)^2) μ ∧
    Integrable (fun x => shellFirst f (v x) (p x)) μ ∧
    (∫ x, (f (v x) - ∫ y, f (v y) ∂μ)^2 ∂μ) ≤ C * ∫ x, shellFirst f (v x) (p x) ∂μ := by
  choose u sm pt dv iv using fun i => window_approx (h i)
  let F := fun j x i => u i j x
  let P := fun j x k i => coordGradient (u i j) x k
  have sF (j) : ContDiff ℝ 1 (F j) := contDiff_pi.mpr fun i => sm i j
  have tv : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (v x)) := by
    filter_upwards [ae_all_iff.mpr pt] with x hx
    exact tendsto_pi_nhds.mpr hx
  obtain ⟨D,hD⟩ := kf.exists_bound_of_continuous hf.continuous
  obtain ⟨h₁,h₂,hvar⟩ := variance_limit (g := fun j x => f (F j x)) (u := fun x => f (v x))
    (fun j => (hf.continuous.comp (sF j).continuous).measurable)
    (hf.continuous.measurable.comp mv) (fun _ _ => hD _) (fun _ => hD _)
    (tv.mono fun _ hx => hf.continuous.continuousAt.tendsto.comp hx)
  obtain ⟨B,hB⟩ := (kf.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  let R := fun x => B^2 * ∑ k, ∑ i, (p x k i)^2
  have ir : Integrable R μ :=
    (integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun i _ => ((h i).2.1 k).integrable_sq).const_mul _
  have cs : Continuous (fun a : (S → ℝ) × (Fin n → S → ℝ) => shellFirst f a.1 a.2) := by
    unfold shellFirst
    exact continuous_finsetSum _ fun k _ =>
      (((hf.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
        ((continuous_apply k).comp continuous_snd)).pow 2
  have bnd (z : S → ℝ) (x) : ‖shellFirst f z (p x)‖ ≤ R x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ shellFirst f z (p x) from
      Finset.sum_nonneg fun k _ => sq_nonneg _)]
    unfold R
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => window_op (hB z) _
  have ib {g : (Fin n → ℝ) → S → ℝ} (mg : Measurable g) :
      Integrable (fun x => shellFirst f (g x) (p x)) μ :=
    ir.mono' (cs.measurable.comp (mg.prodMk mp)).aestronglyMeasurable
      (Eventually.of_forall fun x => bnd _ x)
  have lim : Tendsto (fun j => ∫ x, shellFirst f (F j x) (p x) ∂μ) atTop
      (𝓝 (∫ x, shellFirst f (v x) (p x) ∂μ)) := by
    have hconv : ∀ᵐ x ∂μ, Tendsto (fun j => shellFirst f (F j x) (p x)) atTop
        (𝓝 (shellFirst f (v x) (p x))) := by
      filter_upwards [tv] with x hx
      have hu : Continuous (fun z => shellFirst f z (p x)) := by
        unfold shellFirst
        exact continuous_finsetSum _ fun k _ =>
          ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
      exact (hu.tendsto _).comp hx
    exact tendsto_integral_of_dominated_convergence
      (F := fun j x => shellFirst f (F j x) (p x)) (f := fun x => shellFirst f (v x) (p x))
      R (fun j => (ib (sF j).continuous.measurable).aestronglyMeasurable) ir
      (fun j => Eventually.of_forall fun x => bnd (F j x) x) hconv
  let err := fun j x => ∑ i, ∑ k, (P j x k i - p x k i)^2
  have idiff (j i) : Integrable (fun x => ∑ k, (P j x k i - p x k i)^2) μ :=
    integrable_finsetSum _ fun k _ => ((iv i j k).sub ((h i).2.1 k)).integrable_sq
  have ie (j) : Integrable (err j) μ := integrable_finsetSum _ fun i _ => idiff j i
  have he : Tendsto (fun j => ∫ x, err j x ∂μ) atTop (𝓝 0) := by
    have he' := tendsto_finsetSum Finset.univ fun i _ => dv i
    rw [Finset.sum_const_zero] at he'
    apply he'.congr'
    filter_upwards with j
    exact (integral_finsetSum Finset.univ (fun i _ => idiff j i)).symm
  have chain (j x k) : coordGradient (f ∘ F j) x k =
      fderiv ℝ f (F j x) (P j x k) := by
    unfold coordGradient
    rw [fderiv_comp x (hf.differentiable one_ne_zero _) ((sF j).differentiable one_ne_zero _)]
    have hw : fderiv ℝ (F j) x (Pi.single k 1) = P j x k := by
      unfold F
      rw [fderiv_pi (fun i => (sm i j).differentiable one_ne_zero x)]
      rfl
    rw [ContinuousLinearMap.comp_apply, hw]
  have upper {η : ℝ} (hη : 0 < η) (j x) :
      ∑ k, coordGradient (f ∘ F j) x k ^ 2 ≤
        (1+η)*shellFirst f (F j x) (p x) + ((1+η⁻¹)*B^2)*err j x := by
    unfold shellFirst err
    rw [Finset.sum_comm (f := fun i k => (P j x k i - p x k i)^2), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [chain, mul_assoc (1+η⁻¹)]
    refine (window_young hη _ _).trans (add_le_add le_rfl ?_)
    rw [← map_sub]
    exact mul_le_mul_of_nonneg_left (window_op (hB _) _) (by positivity)
  refine ⟨h₁, h₂, ib mv, ?_⟩
  have step (η : ℝ) (hη : 0 < η) :
      (∫ x, (f (v x) - ∫ y, f (v y) ∂μ)^2 ∂μ) ≤
        C * ((1+η) * ∫ x, shellFirst f (v x) (p x) ∂μ) := by
    have hi := ((lim.const_mul (1+η)).add (he.const_mul ((1+η⁻¹)*B^2))).const_mul C
    rw [mul_zero, add_zero] at hi
    refine le_of_tendsto_of_tendsto' hvar hi (fun j => ?_)
    refine (hp (f ∘ F j) (hf.comp (sF j))).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have ia := (ib (sF j).continuous.measurable).const_mul (1+η)
    have id := (ie j).const_mul ((1+η⁻¹)*B^2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ia id]
    exact integral_mono_of_nonneg (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (ia.add id) (Eventually.of_forall (upper hη j))
  have hu : Tendsto (fun η : ℝ => C * ((1+η) * ∫ x, shellFirst f (v x) (p x) ∂μ))
      (𝓝[>] 0) (𝓝 (C * ∫ x, shellFirst f (v x) (p x) ∂μ)) := by
    have ht : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((ht.const_add 1).mul_const (∫ x, shellFirst f (v x) (p x) ∂μ)).const_mul C
  exact ge_of_tendsto hu (eventually_mem_nhdsWithin.mono fun η hη => step η hη)


/-- Extend the ambient C¹ Poincaré inequality to compact smooth concentration
tests. The exact constant is retained by letting the quadratic comparison
parameter tend to zero after the Sobolev approximation. -/
theorem window_composition [IsProbabilityMeasure μ] (hc : 0 ≤ C)
    (hp : ∀ F : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 F →
      (∫ x, (F x - ∫ y, F y ∂μ)^2 ∂μ) ≤ C * ∫ x, ∑ k, coordGradient F x k ^ 2 ∂μ)
    (mv : Measurable v) (mp : Measurable p) (hv : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i)
    (h : ∀ i, SobolevGradient μ (fun x => √(v x i)) (fun x k => p x k i))
    (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) :
    Integrable (fun x => f (v x)) μ ∧
    Integrable (fun x => (f (v x) - ∫ y, f (v y) ∂μ)^2) μ ∧
    Integrable (fun x => shellFirst f (v x) (gradient (v x) (p x))) μ ∧
    (∫ x, (f (v x) - ∫ y, f (v y) ∂μ)^2 ∂μ) ≤
      C * ∫ x, shellFirst f (v x) (gradient (v x) (p x)) ∂μ := by
  let F := fun z : S → ℝ => f (fun i => z i ^ 2)
  let u := fun x i => √(v x i)
  have mr : Measurable u :=
    Measurable.of_eval fun i => continuous_sqrt.measurable.comp ((measurable_pi_apply i).comp mv)
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hF : ContDiff ℝ 1 F :=
    hf'.comp (contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2)
  obtain ⟨ia,ib,ic,bd⟩ := window_vector hc hp mr mp h hF (window_square_compact kf)
  have e₁ : (fun x => F (u x)) =ᵐ[μ] fun x => f (v x) := by
    filter_upwards [hv] with x hx
    exact congrArg f (funext fun i => sq_sqrt (hx i))
  have e₂ : (fun x => (F (u x) - ∫ y, F (u y) ∂μ)^2) =ᵐ[μ]
      fun x => (f (v x) - ∫ y, f (v y) ∂μ)^2 := by
    filter_upwards [e₁] with x hx
    rw [hx, integral_congr_ae e₁]
  have e₃ : (fun x => shellFirst F (u x) (p x)) =ᵐ[μ]
      fun x => shellFirst f (v x) (gradient (v x) (p x)) := by
    filter_upwards [hv] with x hx
    apply Finset.sum_congr rfl
    intro k _
    unfold F u
    rw [window_square_chain hf', show (fun i => √(v x i) ^ 2) = v x from
      funext fun i => sq_sqrt (hx i)]
    rfl
  rw [integral_congr_ae e₂, integral_congr_ae e₃] at bd
  exact ⟨ia.congr e₁, ib.congr e₂, ic.congr e₃, bd⟩

end SpatialRDAttractor.Entry

