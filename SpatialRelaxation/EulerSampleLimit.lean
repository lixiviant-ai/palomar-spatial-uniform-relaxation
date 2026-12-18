module

public import SpatialRelaxation.EulerSampleBase
public import SpatialRelaxation.EulerSampleBudget
public import SpatialRelaxation.EulerSampleLift
public import SpatialRelaxation.EulerSampleContinuous

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T τ : ℝ} {u : ℝ × (Fin n → ℝ) → ℝ}

theorem cellSample_norm (tp : 0 < τ) (m : ℕ) (mt : (m:ℝ)*τ = T)
    (hu : MemLp u 2 (cylMeasure U T)) (l : ℕ) :
    MemLp (cellSample τ m l u) 2 (cylMeasure U T) ∧
    (∫ z, (cellSample τ m l u z)^2 ∂cylMeasure U T) ≤ ∫ z, (u z)^2 ∂cylMeasure U T := by
  obtain ⟨a,b⟩ := euler_sample_lift tp m mt (w := fun j => gridNode τ m 0 0 u (j+l))
    (fun j => euler_sample_mem tp m mt hu (j+l))
  exact ⟨a,b.le.trans (euler_sample_budget tp m mt hu l)⟩

omit [IsProbabilityMeasure (domainMeasure U)] in
theorem cyl_interior (U : Set (Fin n → ℝ)) (T : ℝ) :
    ∀ᵐ z ∂cylMeasure U T, z.1 ∈ Ioo (0:ℝ) T := by
  unfold cylMeasure
  apply Measure.quasiMeasurePreserving_fst.ae
  have a : ∀ᵐ t ∂volume, t ≠ (0:ℝ) := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ico,ae_restrict_of_ae a] with t ht hn
  exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hn),ht.2⟩

theorem cellSample_limit {h : ℕ → ℝ} {m : ℕ → ℕ}
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) (mt : ∀ j, (m j:ℝ)*h j=T)
    (hu : MemLp u 2 (cylMeasure U T)) (l : ℕ) :
    Tendsto (fun j => ∫ z, (cellSample (h j) (m j) l u z-u z)^2 ∂cylMeasure U T)
      atTop (𝓝 0) := by
  refine sample_dense (W := fun j => cellSample (h j) (m j) l) hu
    (fun j v hv => (cellSample_norm (hp j) _ (mt j) hv l).1) ?_ ?_
  · intro j v hv
    have eq := cellSample_sub (hp j) _ (mt j) hu hv l
    refine le_trans (le_of_eq ?_) (cellSample_norm (hp j) _ (mt j) (hu.sub hv) l).2
    exact integral_congr_ae (eq.symm.mono fun _ e => congrArg (fun a : ℝ => a^2) e)
  · intro v cv K kp bv
    have mv : MemLp v 2 (cylMeasure U T) :=
      MemLp.of_bound cv.aestronglyMeasurable K
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact bv z)
    rw [← integral_zero (ℝ × (Fin n → ℝ)) ℝ (μ := cylMeasure U T)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (K+K)^2)
      (fun j => (((cellSample_norm (hp j) _ (mt j) mv l).1.sub mv).aestronglyMeasurable).pow 2)
      (integrable_const _) ?_ ?_
    · intro j
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
        (euler_sample_bound (hp j) _ kp bv _ _) (bv z))) 2
    · filter_upwards [cyl_interior U T] with z hz
      have r := euler_sample_continuous hp ht mt l cv hz.1 hz.2 z.2
      simpa only [cellSample,Prod.mk.eta,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (r.sub_const (v z)).pow 2

end SpatialRDAttractor.Entry
