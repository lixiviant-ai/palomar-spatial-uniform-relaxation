module

public import SpatialRelaxation.SobolevDefs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Real Filter Topology

namespace SpatialRDAttractor.Entry

private theorem l1_of_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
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
convergence of the values and L¹ convergence of each partial derivative. -/
theorem SobolevGradient.approx {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {v : (Fin n → ℝ) → ℝ} {w : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient μ v w) :
    ∃ f : ℕ → (Fin n → ℝ) → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (v x))) ∧
      (∀ k, Tendsto (fun j => ∫ x, |coordGradient (f j) x k - w x k| ∂μ) atTop (𝓝 0)) ∧
      (∀ j k, Integrable (fun x => coordGradient (f j) x k) μ) := by
  obtain ⟨hv, hw, f, sm, fv, fw, val, grad⟩ := h
  have diff (j : ℕ) := (fv j).sub hv
  have v1 := l1_of_square (d := fun j => f j - v) diff (by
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
  refine ⟨f ∘ σ, fun j => sm _, ae, ?_, fun j k => (fw _ k).integrable (by norm_num)⟩
  intro k
  let d (j : ℕ) (i : Fin n) (x : Fin n → ℝ) := coordGradient (f j) x i - w x i
  have md (j : ℕ) (i : Fin n) : MemLp (d j i) 2 μ := (fw j i).sub (hw i)
  have gk : Tendsto (fun j => ∫ x, (d j k x)^2 ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds grad
      (fun j => integral_nonneg fun _ => sq_nonneg _) ?_
    intro j
    refine integral_mono (md j k).integrable_sq
      (integrable_finsetSum _ fun i _ => (md j i).integrable_sq) ?_
    exact fun x => Finset.single_le_sum (f := fun i => (d j i x)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  exact (l1_of_square (fun j => md j k) gk).comp mono.tendsto_atTop

end SpatialRDAttractor.Entry
