module

public import SpatialRelaxation.PresenceDichotomy
public import SpatialRelaxation.PresenceClosure
public import SpatialRelaxation.TiltIntegral

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

variable {U : Set (Fin n → ℝ)} {q : S → ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}

/-- Species reached by the initial mean support are present almost everywhere
at almost every positive time, even if their initial supports are disjoint. -/
theorem spatialPresence (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hlo : 0 < lo)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ u₀ x k)
    (fin : Integrable (fun x => entropy q (u₀ x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ u t x k)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂domainMeasure U,
      ∀ k ∈ N.closure {i | 0 < ∫ y, u₀ y i ∂domainMeasure U}, 0 < u t x k := by
  let _ := domainProbability op bd conn.nonempty
  let w := fun i => Classical.choice (presenceFamily_exists hq n hi i)
  have all := ae_all_iff.mpr fun i => h.presenceTime (w i) hlo mi ini nn
  have int := entropy_integrable_coord hq.1 mi.aemeasurable ini fin
  filter_upwards [grad,all,ae_restrict_of_ae nn,ae_restrict_mem measurableSet_Ioi]
    with t ht hall hn tp
  have pos := hn (le_of_lt tp)
  have mt : Measurable (u t) := h.mu.comp (measurable_const.prodMk measurable_id)
  apply N.ae_presence_closure pos
  · exact fun i => presence_dichotomy op bd conn (w i) mt pos ht (hall i).2.2
  · exact ae_all_iff.mpr fun i => (hall i).2.1
  · intro i hi hz
    have hp := ((presenceMean_pos_iff i ini (int i)).mpr hi).trans_le (hall i).1
    exact hp.ne' (presenceMean_zero i hz)

/-- The siphon seed condition forces simultaneous positivity on positive slices. -/
theorem seededSpatialPresence (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hlo : 0 < lo)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ u₀ x k)
    (fin : Integrable (fun x => entropy q (u₀ x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ u t x k)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p)
    (seed : N.Seeded (fun i => ∫ y, u₀ y i ∂domainMeasure U)) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂domainMeasure U, ∀ k, 0 < u t x k := by
  have hm : ∀ i, 0 ≤ ∫ y, u₀ y i ∂domainMeasure U :=
    fun i => integral_nonneg_of_ae (ini.mono fun _ hx => hx i)
  have a := spatialPresence op bd conn h hq hlo mi ini fin nn grad
  have eq := (N.seeded_iff_closure hm).mp seed
  filter_upwards [a] with t ht
  filter_upwards [ht] with x hx
  exact fun k => hx k (by rw [eq]; exact mem_univ _)

end SpatialRDAttractor.Entry
