module

public import SpatialRelaxation.TensorPathProfile
public import SpatialRelaxation.EulerGridSlope

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The drift product has a common integrable bound from the slab,
spatial test and compact renormalization. Its limit inherits this bound. -/
theorem tensor_drift_product {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi Z : ℝ} {h : ℕ → ℝ} {T H : ℝ}
    (p : ∀ j, TensorPath U N q lo hi Z (h j) H) (ht : Tendsto h atTop (𝓝 0))
    {v : ℝ × (Fin n → ℝ) → S → ℝ} (mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    (b : ℝ × (Fin n → ℝ) → Fin n → ℝ) (mb : Measurable b)
    (cb : ∀ᵐ z ∂cylMeasure U T,
      Tendsto (fun j => ((p j).C ⌊z.1/h j⌋₊).b z.2) atTop (𝓝 (b z)))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (k : Fin n) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (ca : Continuous (Function.uncurry a)) {M : ℝ} (bound : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ M) :
    let F := fun j (z : ℝ × (Fin n → ℝ)) => ((p j).C ⌊z.1/h j⌋₊).b z.2 k *
      a ((⌊z.1/h j⌋₊:ℝ)*h j) z.2 k * φ ((p j).profile z)
    let G := fun z => b z k * a z.1 z.2 k * φ (v z)
    (∀ j, Integrable (F j) (cylMeasure U T)) ∧ Integrable G (cylMeasure U T) ∧
      Tendsto (fun j => ∫ z, F j z ∂cylMeasure U T) atTop (𝓝 (∫ z, G z ∂cylMeasure U T)) := by
  intro F G
  let a₀ := fun z : ℝ × (Fin n → ℝ) => a z.1 z.2 k
  have c₀ : Continuous a₀ := (continuous_apply k).comp ca
  have mg : Measurable G :=
    (((measurable_pi_apply k).comp mb).mul c₀.measurable).mul (sm.continuous.measurable.comp mv)
  have mf (j) : Measurable (F j) := by
    have m : Measurable (fun z : (Fin n → ℝ) × ℕ => ((p j).C z.2).b z.1) :=
      measurable_from_prod_countable_left fun r => ((p j).C r).mb
    have idx : Measurable (fun z : ℝ × (Fin n → ℝ) => ⌊z.1/h j⌋₊) :=
      Nat.floor_mono.measurable.comp (measurable_fst.div_const (h j))
    have mt := (show Measurable (fun r : ℕ => (r:ℝ)*h j) from measurable_of_countable _).comp idx
    exact (((measurable_pi_apply k).comp (m.comp (measurable_snd.prodMk idx))).mul
      (c₀.measurable.comp (mt.prodMk measurable_snd))).mul
      (sm.continuous.measurable.comp (p j).slice_measurable)
  obtain ⟨R,hR⟩ := kg.exists_bound_of_continuous sm.continuous
  have bf (j) : ∀ᵐ z ∂cylMeasure U T, ‖F j z‖ ≤ Z*M*R := by
    have all : ∀ᵐ z ∂cylMeasure U T, ∀ r, ∀ k, |((p j).C r).b z.2 k| ≤ Z :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun r => ((p j).C r).hb)
    filter_upwards [all] with z hz
    have a₁ := bound _ (mul_nonneg (Nat.cast_nonneg ⌊z.1/h j⌋₊) (p j).tp.le) z.2 k
    have b₁ := hz ⌊z.1/h j⌋₊ k
    have d := mul_le_mul b₁ a₁ (abs_nonneg _) ((abs_nonneg _).trans b₁)
    unfold F
    rw [norm_mul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul d (hR _) (norm_nonneg _) ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans d)
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ hz => hz.1)
  have lim : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => F j z) atTop (𝓝 (G z)) := by
    filter_upwards [pos,cv,cb] with z hz hv hb
    have t := euler_grid_left (fun j => (p j).tp) ht hz
    have l := (c₀.tendsto z).comp (t.prodMk_nhds tendsto_const_nhds)
    exact ((tendsto_pi_nhds.mp hb k).mul l).mul ((sm.continuous.tendsto _).comp hv)
  have ic : Integrable (fun _ => Z*M*R) (cylMeasure U T) := integrable_const _
  refine ⟨fun j => ic.mono' (mf j).aestronglyMeasurable (bf j),
    ic.mono' mg.aestronglyMeasurable ?_,
    tendsto_integral_of_dominated_convergence _ (fun j => (mf j).aestronglyMeasurable)
      ic bf lim⟩
  filter_upwards [lim,ae_all_iff.mpr bf] with z hz hd
  exact le_of_tendsto hz.norm (Eventually.of_forall hd)

end SpatialRDAttractor.Entry
