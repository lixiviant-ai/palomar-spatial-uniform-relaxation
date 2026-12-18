module

public import SpatialRelaxation.NeumannProductLimit
public import SpatialRelaxation.Weak
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {n : ℕ} {U : Set (Fin n → ℝ)}

private theorem approx_chain {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) v a) :
    ∃ f : ℕ → (Fin n → ℝ) → ℝ, (∀ j, ContDiff ℝ 1 (f j)) ∧
      (∀ᵐ x ∂domainMeasure U, Tendsto (fun j => f j x) atTop (𝓝 (v x))) ∧
      (∀ j i, MemLp (fun x => coordGradient (f j) x i) 2 (domainMeasure U)) ∧
      (∀ i, Tendsto (fun j => ∫ x, (coordGradient (f j) x i - a x i)^2 ∂domainMeasure U)
        atTop (𝓝 0)) := by
  obtain ⟨mv,ma,f,sm,mf,mg,lv,lg⟩ := h
  obtain ⟨σ,r,st,rp,rt,lim⟩ := Truncation.fast mf mv lv
  refine ⟨f ∘ σ,fun _ => sm _,?_,fun j => mg (σ j),fun i => ?_⟩
  · filter_upwards [lim] with x hx
    have t := (hx.mul rt.inv_tendsto_atTop).add_const (v x)
    rw [mul_zero,zero_add] at t
    refine t.congr' (Eventually.of_forall fun j => ?_)
    rw [Pi.inv_apply,mul_comm (r j),mul_assoc,mul_inv_cancel₀ (rp j).ne',mul_one,sub_add_cancel]
    rfl
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) (lg.comp st)
  have d (l) := ((mg (σ j) l).sub (ma l)).integrable_sq
  refine integral_mono (d i) (integrable_finsetSum _ fun l _ => d l) ?_
  intro x
  exact Finset.single_le_sum (f := fun l => (coordGradient (f (σ j)) x l - a x l)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

omit [Fintype S] in
private theorem chain_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → S → X → ℝ} {v : S → X → ℝ}
    (mf : ∀ j i, MemLp (f j i) 2 μ) (mv : ∀ i, MemLp (v i) 2 μ)
    (lim : ∀ i, Tendsto (fun j => ∫ x, (f j i x-v i x)^2 ∂μ) atTop (𝓝 0)) (s : Finset S) :
    Tendsto (fun j => ∫ x, ((∑ i ∈ s, f j i x) - ∑ i ∈ s, v i x)^2 ∂μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have m (j) : MemLp (fun x => ∑ l ∈ s, f j l x) 2 μ :=
      memLp_finsetSum _ (fun l _ => mf j l)
    have w : MemLp (fun x => ∑ l ∈ s, v l x) 2 μ := memLp_finsetSum _ (fun l _ => mv l)
    refine Truncation.sq_limit (a := fun j x => f j i x-v i x)
      (b := fun j x => (∑ l ∈ s, f j l x) - ∑ l ∈ s, v l x)
      (fun j => (mf j i).sub (mv i)) (fun j => (m j).sub w)
      (fun j => ((mf j i).add (m j)).sub ((mv i).add w)) (lim i) ih (fun j x => ?_)
    rw [add_sub_add_comm]
    exact abs_add_le _ _

private theorem chain_split [DecidableEq S] (L : (S → ℝ) →L[ℝ] ℝ) (v : S → ℝ) :
    L v = ∑ i, L (Pi.single i 1) * v i := by
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ)) := by rw [← hv]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul,mul_comm]

set_option maxHeartbeats 700000 in
/-- Simultaneous chain rule for a compactly supported C¹ test. -/
theorem form_vector_chain [IsFiniteMeasure (domainMeasure U)]
    {v : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ} {f : (S → ℝ) → ℝ}
    (h : ∀ i, SobolevGradient (domainMeasure U) (fun x => v x i) (fun x k => p x k i))
    (hf : ContDiff ℝ 1 f) (kf : HasCompactSupport f) :
    SobolevGradient (domainMeasure U) (fun x => f (v x))
      (fun x k => fderiv ℝ f (v x) (p x k)) := by
  classical
  let μ := domainMeasure U
  choose u sm pt mg lg using fun i => approx_chain (h i)
  let F := fun j x i => u i j x
  let P := fun j x k i => coordGradient (u i j) x k
  have sF (j) : ContDiff ℝ 1 (F j) := contDiff_pi.mpr fun i => sm i j
  have tv : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (v x)) := by
    filter_upwards [ae_all_iff.mpr pt] with x hx
    exact tendsto_pi_nhds.mpr hx
  have chain (j x k) : coordGradient (f ∘ F j) x k = fderiv ℝ f (F j x) (P j x k) := by
    unfold coordGradient
    rw [fderiv_comp x (hf.differentiable one_ne_zero _) ((sF j).differentiable one_ne_zero _)]
    have hw : fderiv ℝ (F j) x (Pi.single k 1) = P j x k := by
      unfold F
      rw [fderiv_pi (fun i => (sm i j).differentiable one_ne_zero x)]
      rfl
    rw [ContinuousLinearMap.comp_apply, hw]
  let b := fun (i : S) (z : S → ℝ) => fderiv ℝ f z (Pi.single i 1)
  have bc (i) : Continuous (b i) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have bt (i) : ∀ᵐ x ∂μ, Tendsto (fun j => b i (F j x)) atTop (𝓝 (b i (v x))) :=
    tv.mono fun _ hx => ((bc i).tendsto _).comp hx
  have bm (i j) : AEStronglyMeasurable (fun x => b i (F j x)) μ :=
    ((bc i).comp (sF j).continuous).aestronglyMeasurable
  have bmv (i) := aestronglyMeasurable_of_tendsto_ae atTop (bm i) (bt i)
  have bh (i) : ∃ K, ∀ z, |b i z| ≤ K := by
    obtain ⟨K,hK⟩ := ((kf.fderiv_apply ℝ (Pi.single i 1))).exists_bound_of_continuous (bc i)
    exact ⟨K,fun z => (Real.norm_eq_abs _).symm.le.trans (hK z)⟩
  choose K bk using bh
  let A := fun k j i x => b i (F j x) * P j x k i
  let B := fun k i x => b i (v x) * p x k i
  have mA (k j i) : MemLp (A k j i) 2 μ :=
    bounded_mul_L2 (bm i j) (Eventually.of_forall fun _ => bk i _) (mg i j k)
  have mB (k i) : MemLp (B k i) 2 μ :=
    bounded_mul_L2 (bmv i) (Eventually.of_forall fun _ => bk i _) ((h i).2.1 k)
  have ea (j x k) : coordGradient (f ∘ F j) x k = ∑ i, A k j i x :=
    (chain j x k).trans (chain_split _ _)
  have eb (x k) : fderiv ℝ f (v x) (p x k) = ∑ i, B k i x := chain_split _ _
  have ma (j k) : MemLp (fun x => coordGradient (f ∘ F j) x k) 2 μ := by
    simp_rw [ea]
    exact memLp_finsetSum _ (fun i _ => mA k j i)
  have mb (k) : MemLp (fun x => fderiv ℝ f (v x) (p x k)) 2 μ := by
    simp_rw [eb]
    exact memLp_finsetSum _ (fun i _ => mB k i)
  have step (k) : Tendsto (fun j => ∫ x, (coordGradient (f ∘ F j) x k -
      fderiv ℝ f (v x) (p x k))^2 ∂μ) atTop (𝓝 0) := by
    simp_rw [ea,eb]
    exact chain_sum (mA k) (mB k) (fun i =>
      bounded_multiplier_limit (fun j => mg i j k) ((h i).2.1 k) (bm i) (bmv i)
        (fun j x => bk i _) (lg i k) (bt i)) Finset.univ
  obtain ⟨D,hD⟩ := kf.exists_bound_of_continuous hf.continuous
  have mf (j) := (hf.continuous.comp (sF j).continuous).aestronglyMeasurable (μ := μ)
  have ft := tv.mono fun _ hx => (hf.continuous.tendsto _).comp hx
  have mv : AEStronglyMeasurable (fun x => f (v x)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop mf ft
  refine ⟨MemLp.of_bound mv D (Eventually.of_forall fun _ => hD _),mb,
    fun j => f ∘ F j,fun j => hf.comp (sF j),
    fun j => MemLp.of_bound (mf j) D (Eventually.of_forall fun _ => hD _),ma,?_,?_⟩
  · rw [← integral_zero (Fin n → ℝ) ℝ (μ := domainMeasure U)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (D+D)^2)
    · exact fun j => (mv.sub (mf j)).pow 2
    · exact integrable_const _
    · intro j
      filter_upwards with x
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hD _) (hD _))) _
    filter_upwards [ft] with x hx
    change Tendsto (fun j => f (F j x)) atTop (𝓝 (f (v x))) at hx
    simpa only [Function.comp_apply,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using ((hx.const_sub (f (v x))).pow 2)
  have l := tendsto_finsetSum Finset.univ fun k _ => step k
  rw [Finset.sum_const_zero] at l
  apply l.congr'
  filter_upwards with j
  exact (integral_finsetSum Finset.univ fun k _ => ((ma j k).sub (mb k)).integrable_sq).symm

end SpatialRDAttractor.Entry
