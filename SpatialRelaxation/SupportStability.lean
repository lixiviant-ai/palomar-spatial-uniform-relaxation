module

public import SpatialRelaxation.SpatialPresence

/-! Eventual stabilization of the spatial support without the seed condition. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi : ℝ} {U : Set (Fin n → ℝ)} {q : S → ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}

/-- Presence cannot decrease between regular times. Since there are only
finitely many species, all that ever occur on these slices are present
simultaneously on a tail. No species outside this closed set occurs even
on the earlier regular slices. -/
theorem support_stability (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hlo : 0 < lo)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ u₀ x k)
    (fin : Integrable (fun x => entropy q (u₀ x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ u t x k)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p) :
    ∃ P : Set S, N.ClosedSupport P ∧
      N.closure {i | 0 < ∫ x, u₀ x i ∂domainMeasure U} ⊆ P ∧
      ∃ T : ℝ, 0 < T ∧ ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂domainMeasure U,
        (∀ i ∉ P, u t x i = 0) ∧ (T ≤ t → ∀ i ∈ P, 0 < u t x i) := by
  let _ := domainProbability op bd conn.nonempty
  let μ := domainMeasure U
  let w := fun i => Classical.choice (presenceFamily_exists hq n hi i)
  choose Q _ full restart using fun i => h.presenceRestart (w i) hlo mi ini nn
  let C := N.closure {i | 0 < ∫ x, u₀ x i ∂μ}
  let active (t : ℝ) := {i | ∀ᵐ x ∂μ, 0 < u t x i}
  let R := {t : ℝ | 0 < t ∧ (∀ i, t ∈ Q i) ∧ N.ClosedSupport (active t) ∧
    C ⊆ active t ∧ ∀ i, (∀ᵐ x ∂μ, u t x i = 0) ∨ i ∈ active t}
  have regular : ∀ᵐ t : ℝ, 0 < t → t ∈ R := by
    apply (ae_restrict_iff' measurableSet_Ioi).mp
    have all := ae_all_iff.mpr fun i => h.presenceTime (w i) hlo mi ini nn
    have reached := spatialPresence op bd conn h hq hlo mi ini fin nn grad
    filter_upwards [grad,all,ae_restrict_of_ae nn,ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (ae_all_iff.mpr full),reached] with t ht hall hn tp qt hp
    have pos := hn (le_of_lt tp)
    have mt : Measurable (u t) := h.mu.comp (measurable_const.prodMk measurable_id)
    exact ⟨tp,fun i => qt i (le_of_lt tp),
      N.ae_closed_support pos (ae_all_iff.mpr fun i => (hall i).2.1),
      fun i hi => hp.mono fun _ hx => hx i hi,
      fun i => presence_dichotomy op bd conn (w i) mt pos ht (hall i).2.2⟩
  have mono : MonotoneOn active R := by
    intro a ha t ht le i hi
    refine (ht.2.2.2.2 i).resolve_left ?_
    intro absent
    have gain := (restart i a (ha.2.1 i) t (ht.2.1 i) le).1
    rw [show traceAt u₀ u a = u a by simp [traceAt,ha.1.ne'],
      show traceAt u₀ u t = u t by simp [traceAt,ht.1.ne'],
      presenceMean_full i (show ∀ᵐ x ∂μ, 0 < u a x i from hi),
      presenceMean_zero i absent,probReal_univ] at gain
    exact one_pos.not_ge gain
  let P := {i | ∃ t ∈ R, i ∈ active t}
  have late : ∀ᶠ t : ℝ in atTop, ∀ i, i ∈ P → t ∈ R → i ∈ active t := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ P
    · obtain ⟨a,ha,hi⟩ := hi
      filter_upwards [eventually_ge_atTop a] with t le _ ht
      exact mono ha ht le hi
    exact Eventually.of_forall fun _ h => (hi h).elim
  obtain ⟨T,after⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and late)
  have tp := (after T le_rfl).1
  obtain ⟨a,ha,ra⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((Measure.measure_Ioo_pos volume).mpr (lt_add_one T)).ne' (ae_restrict_of_ae regular)
  have ar := ra (tp.trans ha.1)
  have eq : active a = P :=
    Subset.antisymm (fun _ hi => ⟨a,ar,hi⟩) (fun i hi => (after a ha.1.le).2 i hi ar)
  refine ⟨P,eq ▸ ar.2.2.1,eq ▸ ar.2.2.2.1,T,tp,?_⟩
  filter_upwards [regular] with t ht pos
  have rt := ht pos
  have outside (i) : ∀ᵐ x ∂μ, i ∉ P → u t x i = 0 := by
    rcases rt.2.2.2.2 i with zero|inside
    · exact zero.mono fun _ hz _ => hz
    exact Eventually.of_forall fun _ hi => (hi ⟨t,rt,inside⟩).elim
  have inside (i) : ∀ᵐ x ∂μ, i ∈ active t → 0 < u t x i := by
    by_cases hi : i ∈ active t
    · exact (show ∀ᵐ x ∂μ, 0 < u t x i from hi).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [ae_all_iff.mpr outside,ae_all_iff.mpr inside] with x hx hy
  exact ⟨hx,fun le i hi => hy i ((after t le).2 i hi rt)⟩

end SpatialRDAttractor.Entry
