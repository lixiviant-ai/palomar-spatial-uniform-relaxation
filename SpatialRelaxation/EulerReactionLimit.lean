module

public import SpatialRelaxation.EulerTestsAE
public import SpatialRelaxation.EulerGridSlope
public import SpatialRelaxation.EulerReactionTest

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H T : ℝ} {q d : S → ℝ}

/-- The reaction term can be evaluated at right grid times.
Only the field on the support of the test derivative needs a bound. -/
theorem euler_reaction_limit (p : ∀ j, EulerPath U N q d (h j) H)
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

end SpatialRDAttractor.Entry
