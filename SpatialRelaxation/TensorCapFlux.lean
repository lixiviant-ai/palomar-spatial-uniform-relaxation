module

public import SpatialRelaxation.TensorCoefficients
public import SpatialRelaxation.EulerFirstRoot

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {T lo hi Z : ℝ} {S : Type*}
    [Fintype S] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {v : ℝ × (Fin n → ℝ) → S → ℝ}
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}

/-- The cutoff flux pairs the tensor diffusion and transport with a
single spatial test gradient. -/
noncomputable def tensorCapFlux (D : TensorCoefficients U S lo hi Z) (φ : (S → ℝ) → ℝ)
    (v : ℝ × (Fin n → ℝ) → S → ℝ) (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (k : Fin n) (z : ℝ × (Fin n → ℝ)) :=
  (∑ i, ∑ l, g i z l * (D.A z i k l * 2 * √(v z i) * fderiv ℝ φ (v z) (Pi.single i 1))) -
    D.b z k * φ (v z)

variable [IsProbabilityMeasure (domainMeasure U)]

theorem tensorCapFlux_mem (D : TensorCoefficients U S lo hi Z)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mv : Measurable v) (mg : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    (k : Fin n) : MemLp (tensorCapFlux D φ v g k) 2 (cylMeasure U T) := by
  unfold tensorCapFlux
  refine MemLp.sub ?_ ?_
  · refine memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun l _ => ?_
    let F := fun z => D.A z i k l * 2 * √(v z i) * fderiv ℝ φ (v z) (Pi.single i 1)
    have m : Measurable F := by
      have ma := D.ma
      have cd : Continuous (fun y => fderiv ℝ φ y (Pi.single i 1)) :=
        (sm.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (((((measurable_pi_apply l).comp ((measurable_pi_apply k).comp
        ((measurable_pi_apply i).comp ma))).mul_const 2).mul
        (continuous_sqrt.measurable.comp ((measurable_pi_apply i).comp mv))).mul
        (cd.measurable.comp mv))
    obtain ⟨C,_,hc⟩ := euler_first_bound (fun _ => 1) sm kg i hi
    refine ((mg i l).norm.mul_const C).mono'
      ((mg i l).aestronglyMeasurable.mul m.aestronglyMeasurable) ?_
    filter_upwards [D.ell T] with z hz
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    have h := hc (v z) 0 (D.A z i k l) le_rfl zero_le_one (hz.coeff_le i k l)
    rw [add_zero,one_mul,mul_comm (2 * √(v z i)),← mul_assoc] at h
    exact h
  · obtain ⟨B,hB⟩ := kg.exists_bound_of_continuous sm.continuous
    refine MemLp.of_bound ((((measurable_pi_apply k).comp D.mb).mul
      (sm.continuous.measurable.comp mv)).aestronglyMeasurable) (Z*B) ?_
    filter_upwards [D.hb T] with z hz
    rw [norm_mul]
    have h : ‖D.b z k‖ ≤ Z := by rw [Real.norm_eq_abs]; exact hz k
    exact mul_le_mul h (hB _) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem tensorCapFlux_integral (D : TensorCoefficients U S lo hi Z)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (mv : Measurable v)
    (mg : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    {a : ℝ → (Fin n → ℝ) → Fin n → ℝ} {L : ℝ}
    (ca : Continuous (Function.uncurry a)) (ba : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L) :
    (∫ z, (∑ k, ∑ i, ∑ l, g i z l * (D.A z i k l * 2 * √(v z i) * a z.1 z.2 k *
      fderiv ℝ φ (v z) (Pi.single i 1))) - ∑ k, D.b z k * a z.1 z.2 k * φ (v z) ∂cylMeasure U T) =
      ∑ k, ∫ z, a z.1 z.2 k * tensorCapFlux D φ v g k z ∂cylMeasure U T := by
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 := by
    unfold cylMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ ht => ht.1)
  have int (k) (_ : k ∈ Finset.univ) :
      Integrable (fun z => a z.1 z.2 k * tensorCapFlux D φ v g k z) (cylMeasure U T) := by
    refine ((tensorCapFlux_mem D sm kg mv mg k).integrable (by norm_num)).bdd_mul (c := L)
      (((continuous_apply k).comp ca).aestronglyMeasurable) ?_
    filter_upwards [pos] with z hz
    rw [Real.norm_eq_abs]
    exact ba _ hz _ k
  rw [← integral_finsetSum _ int]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorCapFlux,mul_sub,Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_) (by ring)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end SpatialRDAttractor.Entry
