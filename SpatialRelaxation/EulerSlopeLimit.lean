module

public import SpatialRelaxation.EulerGridSlope
public import SpatialRelaxation.EulerTestsAE
public import SpatialRelaxation.SobolevPass

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H T M : ℝ} {q d : S → ℝ}
    {φ : (S → ℝ) → ℝ} {η : ℝ → (Fin n → ℝ) → ℝ}

private theorem probe_time_int (op : IsOpen U) (bd : Bornology.IsBounded U)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (cη : Continuous (fun z : ℝ × (Fin n → ℝ) => η z.1 z.2))
    (t : ℝ) (w : EulerProfile U S) :
    Integrable (fun x => η t x * φ (w.val x)) (domainMeasure U) := by
  have c : Continuous (η t) := cη.comp (continuous_const.prodMk continuous_id')
  obtain ⟨B,hb⟩ := bd.isCompact_closure.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  refine (integrable_const (B*A)).mono'
    (c.measurable.mul (sm.continuous.measurable.comp w.meas)).aestronglyMeasurable ?_
  filter_upwards [domainSupport op] with x hx
  rw [norm_mul]
  exact mul_le_mul (hb x (subset_closure hx)) (ha _) (norm_nonneg _)
    ((norm_nonneg _).trans (hb x (subset_closure hx)))

set_option maxHeartbeats 500000 in
theorem euler_slope_limit (op : IsOpen U) (bd : Bornology.IsBounded U)
    (p : ∀ j, EulerPath U N q d (h j) H) (ht : Tendsto h atTop (𝓝 0))
    {v : ℝ × (Fin n → ℝ) → S → ℝ} (_mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (cη : Continuous (fun z : ℝ × (Fin n → ℝ) => η z.1 z.2))
    (sη : ∀ x, ContDiff ℝ 1 (fun t => η t x))
    (_cd : Continuous (fun z : ℝ × (Fin n → ℝ) => deriv (fun t => η t z.2) z.1))
    (b : ∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η r x) t| ≤ M) :
    Tendsto (fun j => ∫ t in Ico (0:ℝ) T,
      (eulerProbe φ (η (((⌊t/h j⌋₊:ℝ)+1)*h j)) ((p j).w (⌊t/h j⌋₊+1)) -
       eulerProbe φ (η ((⌊t/h j⌋₊:ℝ)*h j)) ((p j).w (⌊t/h j⌋₊+1))) / h j)
      atTop (𝓝 (∫ z, deriv (fun t => η t z.2) z.1 * φ (v z) ∂cylMeasure U T)) := by
  let L := fun j (t : ℝ) => (⌊t/h j⌋₊:ℝ)*h j
  let R := fun j (t : ℝ) => ((⌊t/h j⌋₊:ℝ)+1)*h j
  let F := fun j (z : ℝ × (Fin n → ℝ)) =>
    (η (R j z.1) z.2-η (L j z.1) z.2)/h j * φ ((p j).profile z)
  have mf (j) : Measurable (F j) := by
    have ma : Measurable (fun t : ℝ => (⌊t/h j⌋₊:ℝ)) :=
      (show Measurable (fun k : ℕ => (k : ℝ)) from measurable_of_countable _).comp
        (Nat.floor_mono.measurable.comp (measurable_id.div_const (h j)))
    have ml : Measurable (L j) := ma.mul_const _
    have mr : Measurable (R j) := (ma.add_const _).mul_const _
    exact (((cη.measurable.comp ((mr.comp measurable_fst).prodMk measurable_snd)).sub
      (cη.measurable.comp ((ml.comp measurable_fst).prodMk measurable_snd))).div_const _).mul
      (sm.continuous.measurable.comp (p j).slice_measurable)
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 := by
    unfold cylMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ ht => ht.1)
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  have bm (j) : ∀ᵐ z ∂cylMeasure U T, ‖F j z‖ ≤ M*A := by
    filter_upwards [pos] with z hz
    have e := euler_grid_slope_bound (p j).tp hz (sη z.2) (fun r hr => b r hr z.2)
    unfold F
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul e (ha _) (norm_nonneg _) ((abs_nonneg _).trans e)
  have lim : Tendsto (fun j => ∫ z, F j z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, deriv (fun t => η t z.2) z.1 * φ (v z) ∂cylMeasure U T)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M*A)
      (fun j => (mf j).aestronglyMeasurable) (integrable_const _) bm ?_
    filter_upwards [pos,cv] with z hz hcv
    exact (euler_grid_slope (fun j => (p j).tp) ht hz (sη z.2)).mul
      ((sm.continuous.tendsto _).comp hcv)
  refine lim.congr' (Eventually.of_forall fun j => ?_)
  have fi : Integrable (F j) (cylMeasure U T) :=
    (integrable_const _).mono' (mf j).aestronglyMeasurable (bm j)
  unfold cylMeasure at fi ⊢
  rw [integral_prod _ fi]
  apply integral_congr_ae
  filter_upwards with t
  let w := (p j).sliceAt t
  change (∫ x, (η (R j t) x-η (L j t) x)/h j * φ (w.val x) ∂domainMeasure U) =
    (eulerProbe φ (η (R j t)) w - eulerProbe φ (η (L j t)) w) / h j
  unfold eulerProbe
  rw [← integral_sub (probe_time_int op bd sm kg cη _ w) (probe_time_int op bd sm kg cη _ w),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  ring

end SpatialRDAttractor.Entry
