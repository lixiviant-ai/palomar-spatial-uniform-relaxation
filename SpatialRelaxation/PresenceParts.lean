module

public import SpatialRelaxation.SobolevTest
public import SpatialRelaxation.SobolevApprox
public import SpatialRelaxation.Weak
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Interior integration by parts for a smooth concentration test evaluated
on a spatial slice whose square roots have Sobolev gradients. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    {ψ : (Fin n → ℝ) → ℝ} {f : (S → ℝ) → ℝ}

private theorem split_apply [DecidableEq S] (L : (S → ℝ) →L[ℝ] ℝ) (a : ℝ) (v : S → ℝ) :
    a * L v = ∑ i, a * L (Pi.single i 1) * v i := by
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = a * L (∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ)) := by rw [← hv]
    _ = _ := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]
      ring

private theorem vector_parts [IsFiniteMeasure (domainMeasure U)]
    (op : IsOpen U) (bd : Bornology.IsBounded U)
    (mv : Measurable v)
    (h : ∀ i, SobolevGradient (domainMeasure U) (fun x => v x i) (fun x k => p x k i))
    (hf : ContDiff ℝ 1 f) (kf : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U)
    (k : Fin n) :
    (∫ x, ψ x * fderiv ℝ f (v x) (p x k) ∂domainMeasure U) =
      -(∫ x, coordGradient ψ x k * f (v x) ∂domainMeasure U) := by
  classical
  let μ := domainMeasure U
  choose u sm pt dv iv using fun i => (h i).approx
  let F := fun j x i => u i j x
  let P := fun j x i => coordGradient (u i j) x k
  have sF (j) : ContDiff ℝ 1 (F j) := contDiff_pi.mpr fun i => sm i j
  have tv : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (v x)) := by
    filter_upwards [ae_all_iff.mpr pt] with x hx
    exact tendsto_pi_nhds.mpr hx
  have ip (i) : Integrable (fun x => p x k i) μ := ((h i).2.1 k).integrable (by norm_num)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hs.continuous
  obtain ⟨C,hC⟩ := (kf.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  let b := fun (i : S) (x : Fin n → ℝ) (z : S → ℝ) =>
    ψ x * fderiv ℝ f z (Pi.single i 1)
  have bh (i x z) : ‖b i x z‖ ≤ B * C := by
    unfold b
    rw [norm_mul]
    have hv : ‖(Pi.single i (1:ℝ) : S → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases he : j = i <;> simp [he]
    have h₁ := (fderiv ℝ f z).le_opNorm (Pi.single i 1)
    exact mul_le_mul (hB x)
      (h₁.trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hC z)))
      (norm_nonneg _) ((norm_nonneg _).trans (hB x))
  have bc (i : S) : Continuous (fun z => fderiv ℝ f z (Pi.single i 1)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have bm (i : S) {g : (Fin n → ℝ) → S → ℝ} (hg : Measurable g) :
      AEStronglyMeasurable (fun x => b i x (g x)) μ :=
    (hs.continuous.measurable.mul ((bc i).measurable.comp hg)).aestronglyMeasurable
  have lhs (i : S) : Tendsto (fun j => ∫ x, b i x (F j x) * P j x i ∂μ) atTop
      (𝓝 (∫ x, b i x (v x) * p x k i ∂μ)) := by
    exact varyingFactor (C := B*C) (ip i) (fun j => iv i j k) (dv i k)
      (fun j => bm i (sF j).continuous.measurable)
      (fun j x => by rw [← Real.norm_eq_abs]; exact bh i x _)
      (tv.mono fun x hx => ((bc i).continuousAt.tendsto.comp hx).const_mul (ψ x))
  have left : Tendsto (fun j => ∫ x, ψ x * fderiv ℝ f (F j x) (P j x) ∂μ) atTop
      (𝓝 (∫ x, ψ x * fderiv ℝ f (v x) (p x k) ∂μ)) := by
    have hi (j i) : Integrable (fun x => b i x (F j x) * P j x i) μ :=
      (iv i j k).bdd_mul (bm i (sF j).continuous.measurable) (Eventually.of_forall fun x => bh i x _)
    have hh (i) : Integrable (fun x => b i x (v x) * p x k i) μ :=
      (ip i).bdd_mul (bm i mv) (Eventually.of_forall fun x => bh i x _)
    have split (x y w) : ψ x * fderiv ℝ f y w = ∑ i, b i x y * w i :=
      split_apply (fderiv ℝ f y) (ψ x) w
    simp_rw [split]
    rw [integral_finsetSum _ (fun i _ => hh i)]
    refine (tendsto_finsetSum Finset.univ fun i _ => lhs i).congr' ?_
    filter_upwards with j
    exact (integral_finsetSum Finset.univ (fun i _ => hi j i)).symm
  obtain ⟨D,hD⟩ := kf.exists_bound_of_continuous hf.continuous
  have rhs := boundedFactor (b := fun j x => f (F j x)) (c := fun x => f (v x))
    (C := D) (coordInt (U := U) hs hk k)
    (fun j => (hf.continuous.comp (sF j).continuous).aestronglyMeasurable)
    (fun j x => (Real.norm_eq_abs _).symm.le.trans (hD _))
    (tv.mono fun _ hx => hf.continuous.continuousAt.tendsto.comp hx)
  simp_rw [mul_comm (coordGradient ψ _ k)]
  apply tendsto_nhds_unique left
  refine rhs.neg.congr' (Eventually.of_forall fun j => ?_)
  have eq := smoothParts op bd (hf.comp (sF j)) hs hk sub k
  have chain (x) : coordGradient (f ∘ F j) x k = fderiv ℝ f (F j x) (P j x) := by
    unfold coordGradient
    rw [fderiv_comp x (hf.differentiable one_ne_zero _) ((sF j).differentiable one_ne_zero _)]
    have hw : fderiv ℝ (F j) x (Pi.single k 1) = P j x := by
      unfold F
      rw [fderiv_pi (fun i => (sm i j).differentiable one_ne_zero x)]
      rfl
    rw [ContinuousLinearMap.comp_apply, hw]
  simpa only [chain, Function.comp_apply, mul_comm (coordGradient ψ _ k)] using eq.symm


private theorem square_compact (kf : HasCompactSupport f) :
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

private theorem square_chain (hf : ContDiff ℝ 1 f) (x a : S → ℝ) :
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

/-- Integration by parts in the interior for a smooth compact concentration
test. Spatial derivatives are recovered from the square-root Sobolev law,
including at points where some concentrations vanish. -/
theorem presence_parts (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (mv : Measurable v) (hv : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ v x i)
    (h : ∀ i, SobolevGradient (domainMeasure U) (fun x => √(v x i)) (fun x k => p x k i))
    (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U)
    (k : Fin n) :
    (∫ x, ψ x * fderiv ℝ f (v x) (gradient (v x) (p x) k) ∂domainMeasure U) =
      -(∫ x, coordGradient ψ x k * f (v x) ∂domainMeasure U) := by
  let _ := domainProbability op bd ne
  have mr : Measurable (fun x i => √(v x i)) :=
    Measurable.of_eval fun i => continuous_sqrt.measurable.comp ((measurable_pi_apply i).comp mv)
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hF : ContDiff ℝ 1 (fun z : S → ℝ => f (fun i => z i ^ 2)) :=
    hf'.comp (contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2)
  have eq := vector_parts op bd mr h hF (square_compact kf) hs hk sub k
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [square_chain hf', show (fun i => √(v x i) ^ 2) = v x from funext fun i => sq_sqrt (hx i)]
    rfl
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [show (fun i => √(v x i) ^ 2) = v x from funext fun i => sq_sqrt (hx i)]

end SpatialRDAttractor.Entry

