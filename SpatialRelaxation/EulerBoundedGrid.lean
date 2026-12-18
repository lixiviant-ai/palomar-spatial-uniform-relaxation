module

public import SpatialRelaxation.EulerStrongSq
public import SpatialRelaxation.EulerGridSlope

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {M K : ℝ}

theorem euler_bounded_grid (U : Set (Fin n → ℝ)) (T : ℝ)
    [IsProbabilityMeasure (domainMeasure U)] {h : ℕ → ℝ}
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    {η : ℝ → (Fin n → ℝ) → ℝ}
    (cη : Continuous (Function.uncurry η)) (bη : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (l : ℕ) :
    BoundedPointwise (cylMeasure U T)
      (fun j z => η (((⌊z.1/h j⌋₊+l:ℕ):ℝ)*h j) z.2) (fun z => η z.1 z.2) := by
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 := by
    unfold cylMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ hx => hx.1)
  refine ⟨?_,cη.aestronglyMeasurable,⟨M,?_,pos.mono fun _ hz => bη _ hz _⟩,?_⟩
  · intro j
    have mc : Measurable (fun k : ℕ => ((k+l:ℕ):ℝ)*h j) := measurable_of_countable _
    have mf : Measurable (fun z : ℝ × (Fin n → ℝ) => ⌊z.1/h j⌋₊) :=
      Nat.floor_mono.measurable.comp (measurable_fst.div_const (h j))
    exact (cη.measurable.comp ((mc.comp mf).prodMk measurable_snd)).aestronglyMeasurable
  · exact fun j => ae_of_all _ fun z => bη _ (mul_nonneg (Nat.cast_nonneg _) (hp j).le) _
  filter_upwards [pos] with z hz
  have time : Tendsto (fun j => ((⌊z.1/h j⌋₊+l:ℕ):ℝ)*h j) atTop (𝓝 z.1) := by
    simp only [Nat.cast_add,add_mul]
    simpa only [mul_zero,add_zero] using (euler_grid_left hp ht hz).add (ht.const_mul (l:ℝ))
  exact (cη.tendsto z).comp (time.prodMk_nhds (tendsto_const_nhds (x := z.2)))

theorem euler_grid_ae_bound {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    (h : ℕ → ℝ) (T : ℝ) {b : ℕ → ℕ → (Fin n → ℝ) → ℝ}
    (bb : ∀ j k, ∀ᵐ x ∂domainMeasure U, |b j k x| ≤ K) (l j : ℕ) :
    ∀ᵐ z ∂cylMeasure U T, |b j (⌊z.1/h j⌋₊+l) z.2| ≤ K := by
  unfold cylMeasure
  have a : ∀ᵐ z ∂(volume.restrict (Ico (0:ℝ) T)).prod (domainMeasure U),
      ∀ k, |b j k z.2| ≤ K := Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr (bb j))
  exact a.mono fun z hz => hz _

end SpatialRDAttractor.Entry
