module

public import SpatialRelaxation.EulerSlopeLimit
public import SpatialRelaxation.EulerReactionLimit
public import SpatialRelaxation.EulerInitialLimit
public import SpatialRelaxation.TensorPathProfile

/-! The time slope, reaction integral and initial pairing for tensor paths. -/

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

section
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H T M : ℝ} {q : S → ℝ} {lo hi Z : ℝ}
    {φ : (S → ℝ) → ℝ} {η : ℝ → (Fin n → ℝ) → ℝ}

private theorem tensor_probe_time_int (op : IsOpen U) (bd : Bornology.IsBounded U)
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
theorem tensor_slope_limit (op : IsOpen U) (bd : Bornology.IsBounded U)
    (p : ∀ j, TensorPath U N q lo hi Z (h j) H) (ht : Tendsto h atTop (𝓝 0))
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
  rw [← integral_sub (tensor_probe_time_int op bd sm kg cη _ w) (tensor_probe_time_int op bd sm kg cη _ w),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  ring

end

section
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H T : ℝ} {q : S → ℝ} {lo hi Z : ℝ}

/-- The reaction term can be evaluated at right grid times.
Only the field on the support of the test derivative needs a bound. -/
theorem tensor_reaction_limit (p : ∀ j, TensorPath U N q lo hi Z (h j) H)
    (ht : Tendsto h atTop (𝓝 0)) {v : ℝ × (Fin n → ℝ) → S → ℝ} (_mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {η : ℝ → (Fin n → ℝ) → ℝ} {M : ℝ}
    (ce : Continuous (Function.uncurry η)) (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M) :
    Tendsto (fun j => ∫ t in Ico (0:ℝ) T, ∫ x,
      η (((⌊t/h j⌋₊:ℝ)+1)*h j) x * fderiv ℝ φ ((p j).profile (t,x))
        (N.field ((p j).profile (t,x))) ∂domainMeasure U) atTop
      (𝓝 (∫ z, η z.1 z.2 * fderiv ℝ φ (v z) (N.field (v z)) ∂cylMeasure U T)) := by
  have field : Continuous N.field := by
    apply continuous_pi
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  let F := fun z => fderiv ℝ φ z (N.field z)
  have cf : Continuous F := (sm.continuous_fderiv (by simp)).clm_apply field
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn (kg.fderiv ℝ) cf.continuousOn
  have bound (z) : ‖F z‖ ≤ |C| := by
    by_cases hz : z ∈ tsupport (fderiv ℝ φ)
    · exact (hC z hz).trans (le_abs_self _)
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    simp only [F,e,zero_apply,norm_zero]
    exact abs_nonneg _
  let G (j : ℕ) (z : ℝ × (Fin n → ℝ)) :=
    η (((⌊z.1/h j⌋₊:ℝ)+1)*h j) z.2 * F ((p j).profile z)
  have mg (j) : Measurable (G j) := by
    have m : Measurable (fun z : ℝ × (Fin n → ℝ) => ((⌊z.1/h j⌋₊:ℝ)+1)*h j) := by
      have a : Measurable (fun k : ℕ => ((k:ℝ)+1)*h j) := measurable_of_countable _
      exact a.comp (Nat.floor_mono.measurable.comp (measurable_fst.div_const (h j)))
    exact (ce.measurable.comp (m.prodMk measurable_snd)).mul
      (cf.measurable.comp (p j).slice_measurable)
  have bg (j z) : ‖G j z‖ ≤ M * |C| := by
    unfold G
    rw [norm_mul,Real.norm_eq_abs]
    have hp := (p j).tp
    exact mul_le_mul (be _ (by positivity) _) (bound _) (norm_nonneg _)
      ((abs_nonneg _).trans (be 0 le_rfl 0))
  have ig (j) : Integrable (G j) (cylMeasure U T) :=
    (integrable_const (M*|C|)).mono' (mg j).aestronglyMeasurable (ae_of_all _ (bg j))
  have az : ∀ᵐ z ∂cylMeasure U T, z.1 ∈ Ico (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  have lim : Tendsto (fun j => ∫ z, G j z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, η z.1 z.2 * F (v z) ∂cylMeasure U T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := cylMeasure U T)
      (fun _ => M*|C|) (Eventually.of_forall fun j => (mg j).aestronglyMeasurable)
      (Eventually.of_forall fun j => ae_of_all _ (bg j)) (integrable_const _) ?_
    filter_upwards [az,cv] with z hz hv
    have grid := euler_grid_right (fun j => (p j).tp) ht hz.1
    exact ((ce.tendsto z).comp (grid.prodMk_nhds tendsto_const_nhds)).mul
      ((cf.tendsto (v z)).comp hv)
  exact lim.congr' (Eventually.of_forall fun j => integral_prod (G j) (ig j))

end

section
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H M : ℝ} {q : S → ℝ} {lo hi Z : ℝ}

theorem tensor_initial_limit (p : ∀ j, TensorPath U N q lo hi Z (h j) H)
    (ht : Tendsto h atTop (𝓝 0)) {u : (Fin n → ℝ) → S → ℝ}
    (init : ∀ x, ∀ᶠ j in atTop, ((p j).w 0).val x = u x)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {η : (Fin n → ℝ) → ℝ} (me : Measurable η) (vb : ∀ x, |η x| ≤ M) :
    Tendsto (fun j => eulerProbe φ η ((p j).w 0) +
      h j * eulerInitial N φ η ((p j).w 0)) atTop
      (𝓝 (∫ x, η x * φ (u x) ∂domainMeasure U)) := by
  have aux (F : (S → ℝ) → ℝ) (cf : Continuous F) (kf : HasCompactSupport F) :
      Tendsto (fun j => eulerProbe F η ((p j).w 0)) atTop
        (𝓝 (∫ x, η x * F (u x) ∂domainMeasure U)) := by
    obtain ⟨B,b⟩ := kf.exists_bound_of_continuous cf
    unfold eulerProbe
    refine tendsto_integral_of_dominated_convergence (fun _ => M*B)
      (fun j => (me.mul (cf.measurable.comp ((p j).w 0).meas)).aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul,Real.norm_eq_abs (η x)]
      exact mul_le_mul (vb x) (b _) (norm_nonneg _) ((abs_nonneg _).trans (vb x))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [init x] with j hj
      rw [hj]
  let F := fun z => fderiv ℝ φ z (N.field z)
  have field : Continuous N.field := by
    apply continuous_pi
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  have cf : Continuous F := (sm.continuous_fderiv (by simp)).clm_apply field
  have kf : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (kg.fderiv ℝ)
    intro z hz
    by_contra a
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp a).self_of_nhds
    exact hz (by simp [F,e])
  have r := (aux φ sm.continuous kg).add (ht.mul (aux F cf kf))
  rw [zero_mul,add_zero] at r
  exact r

end

end SpatialRDAttractor.Entry
