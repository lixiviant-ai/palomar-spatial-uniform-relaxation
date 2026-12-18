module

public import SpatialRelaxation.EulerFirstRoot

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {T : ℝ} {S : Type*} [Fintype S] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {v : ℝ × (Fin n → ℝ) → S → ℝ}
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}

noncomputable def capFlux (d : S → ℝ) (φ : (S → ℝ) → ℝ)
    (v : ℝ × (Fin n → ℝ) → S → ℝ) (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (k : Fin n) (z : ℝ × (Fin n → ℝ)) :=
  ∑ i, g i z k * (d i * 2 * √(v z i) * fderiv ℝ φ (v z) (Pi.single i 1))

theorem capFlux_mem (d : S → ℝ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mv : Measurable v) (mg : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    (k : Fin n) : MemLp (capFlux d φ v g k) 2 (cylMeasure U T) := by
  refine memLp_finsetSum Finset.univ fun i _ => ?_
  let F := fun y : S → ℝ => d i * 2 * √(y i) * fderiv ℝ φ y (Pi.single i 1)
  have c : Continuous F := by
    have cd := sm.continuous_fderiv (by simp)
    unfold F
    fun_prop
  obtain ⟨C,_,hc⟩ := euler_first_bound d sm kg i 1
  refine ((mg i k).norm.mul_const C).mono'
    ((mg i k).aestronglyMeasurable.mul (c.measurable.comp mv).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [F,Real.norm_eq_abs,add_zero,mul_one] using
    hc (v z) 0 1 le_rfl zero_le_one (by simp)

theorem capFlux_integral [IsProbabilityMeasure (domainMeasure U)] (d : S → ℝ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (mv : Measurable v)
    (mg : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    {a : ℝ → (Fin n → ℝ) → Fin n → ℝ} {L : ℝ}
    (ca : Continuous (Function.uncurry a)) (ba : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L) :
    (∫ z, ∑ k, ∑ i, g i z k * (d i * 2 * √(v z i) * a z.1 z.2 k *
      fderiv ℝ φ (v z) (Pi.single i 1)) ∂cylMeasure U T) =
      ∑ k, ∫ z, a z.1 z.2 k * capFlux d φ v g k z ∂cylMeasure U T := by
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 := by
    unfold cylMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ ht => ht.1)
  have hi (k) (_ : k ∈ Finset.univ) :
      Integrable (fun z => a z.1 z.2 k * capFlux d φ v g k z) (cylMeasure U T) := by
    refine ((capFlux_mem d sm kg mv mg k).integrable (by norm_num)).bdd_mul (c := L)
      (((continuous_apply k).comp ca).aestronglyMeasurable) ?_
    filter_upwards [pos] with z hz
    rw [Real.norm_eq_abs]
    exact ba _ hz _ k
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards with z
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [capFlux,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end SpatialRDAttractor.Entry
