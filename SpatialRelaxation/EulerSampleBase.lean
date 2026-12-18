module

public import SpatialRelaxation.EulerGridNode
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T τ : ℝ} {u v : ℝ × (Fin n → ℝ) → ℝ}

noncomputable def cellSample (τ : ℝ) (m l : ℕ) (u : ℝ × (Fin n → ℝ) → ℝ)
    (z : ℝ × (Fin n → ℝ)) :=
  gridNode τ m 0 0 u (⌊z.1/τ⌋₊ + l) z.2

theorem cellSample_sub (tp : 0 < τ) (m : ℕ) (mt : (m:ℝ)*τ = T)
    (hu : MemLp u 2 (cylMeasure U T)) (hv : MemLp v 2 (cylMeasure U T)) (l : ℕ) :
    cellSample τ m l (u-v) =ᵐ[cylMeasure U T] cellSample τ m l u - cellSample τ m l v := by
  have iu := hu.integrable (by norm_num)
  have iv := hv.integrable (by norm_num)
  unfold cylMeasure at iu iv ⊢
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae iu.prod_left_ae,
    Measure.quasiMeasurePreserving_snd.ae iv.prod_left_ae] with z hz hw
  simp only [cellSample,Pi.sub_apply]
  cases ⌊z.1/τ⌋₊ + l with
  | zero => simp [gridNode]
  | succ j =>
    by_cases h : j < m
    · have sub : gridCell τ j ⊆ Ico 0 T := by
        refine Ico_subset_Ico (by positivity) ?_
        rw [← mt]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1 ≤ m from h)) tp.le
      have a := hz.mono_measure (Measure.restrict_mono sub le_rfl)
      have b := hw.mono_measure (Measure.restrict_mono sub le_rfl)
      simp only [gridNode,ite_eq_left h,zero_add,eulerCell,Pi.sub_apply]
      rw [integral_sub a b,mul_sub]
    · simp [gridNode,h]

theorem sample_dense {W : ℕ → (ℝ × (Fin n → ℝ) → ℝ) → ℝ × (Fin n → ℝ) → ℝ}
    (hu : MemLp u 2 (cylMeasure U T))
    (mem : ∀ j v, MemLp v 2 (cylMeasure U T) → MemLp (W j v) 2 (cylMeasure U T))
    (bound : ∀ j v, MemLp v 2 (cylMeasure U T) →
      (∫ z, (W j u z-W j v z)^2 ∂cylMeasure U T) ≤ ∫ z, (u z-v z)^2 ∂cylMeasure U T)
    (conv : ∀ v : ℝ × (Fin n → ℝ) → ℝ, Continuous v → ∀ K : ℝ, 0 ≤ K →
      (∀ z, |v z| ≤ K) → Tendsto (fun j => ∫ z, (W j v z-v z)^2 ∂cylMeasure U T)
        atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, (W j u z-u z)^2 ∂cylMeasure U T) atTop (𝓝 0) := by
  let μ := cylMeasure U T
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  have h : MemLp u (ENNReal.ofReal 2) μ := by simpa using hu
  obtain ⟨v,err,im⟩ := h.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num) (show 0 < ε/12 by positivity)
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at err
  have mv : MemLp v 2 μ := by simpa using im
  have cv := conv v v.continuous ‖v‖ (norm_nonneg _) fun z =>
    (Real.norm_eq_abs _).symm.le.trans (v.norm_coe_le_norm z)
  filter_upwards [cv.eventually (gt_mem_nhds (show 0 < ε/12 by positivity))] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have a : Integrable (fun z => (W j u z-W j v z)^2) μ :=
    ((mem j u hu).sub (mem j v mv)).integrable_sq
  have b : Integrable (fun z => (W j v z-v z)^2) μ :=
    ((mem j v mv).sub mv).integrable_sq
  have c : Integrable (fun z => (u z-v z)^2) μ := (hu.sub mv).integrable_sq
  have r := integral_mono_of_nonneg (ae_of_all μ fun z => sq_nonneg (W j u z-u z))
    (((a.add b).add c).const_mul 3) (ae_of_all μ fun z => by
      simp only [Pi.add_apply]
      generalize W j u z = x
      generalize W j v z = y
      generalize u z = s
      generalize v z = t
      nlinarith only [sq_nonneg ((x-y)-(y-t)),sq_nonneg ((x-y)-(t-s)),
        sq_nonneg ((y-t)-(t-s))])
  rw [integral_const_mul] at r
  have ab : Integrable (fun z => (W j u z-W j v z)^2 + (W j v z-v z)^2) μ := a.add b
  simp only [Pi.add_apply] at r
  rw [integral_add ab c,integral_add a b] at r
  unfold μ at r err
  exact r.trans_lt (by linarith only [bound j v mv,err,hj,ep])

end SpatialRDAttractor.Entry
