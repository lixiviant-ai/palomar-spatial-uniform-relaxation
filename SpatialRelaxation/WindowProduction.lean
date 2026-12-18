module

public import SpatialRelaxation.PresenceCorrected

@[expose] public section

open Real Filter Topology Set MeasureTheory

namespace SpatialRDAttractor.Entry.PresenceFamily

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {hi : ℝ} (w : PresenceFamily N n hi i)

/-- Keep the production term of the presence estimate even when the target
species has a small positive concentration. -/
theorem corrected_production {lo : ℝ} (j : ℕ) {z : S → ℝ}
    (hz : ∀ k, 0 ≤ z k) (p : Fin n → S → ℝ)
    {A : S → Fin n → Fin n → ℝ} (ha : Elliptic lo hi A) :
    w.X j z ^ 2 * N.production z i /
      (logLevel (w.K j) (w.δ j) * (z i + w.δ j)) ≤ w.corrected lo j z p A := by
  obtain ⟨hx,box,hc⟩ := w.box j z hz
  obtain ⟨_,eg,_⟩ := w.agree j z hz
  obtain ⟨hb,hr⟩ := w.shell j ha hz p
  have hm := zero_le_one.trans (w.mpos j)
  have hD := div_nonneg w.dpos.le (w.pos j).le
  have hl := logLevel_pos (w.kpos j) (w.d j)
  have b := presence_debit ha (w.kpos j) (w.d j) (hz i) (w.smoothX j) (w.sg j)
    eg hx box hm hc hD hr hb
  refine le_trans (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (div_nonneg (mul_pos ha.positive hl).le (by norm_num)) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (b.trans ?_)
  unfold corrected allowance multiplier
  exact le_of_eq (by ring)

/-- The same cutoff index works throughout the box, without restrictions
on the size of the gradients or a positive floor on the target species. -/
theorem production_large (hw : w.coversBoxes) (B : ℝ) {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∀ᶠ j in atTop, ∀ {lo : ℝ} (z : S → ℝ) (p : Fin n → S → ℝ)
      (A : S → Fin n → Fin n → ℝ), (∀ k, 0 ≤ z k) → (∀ k, z k ≤ B) →
      Elliptic lo hi A → b ≤ N.production z i → z i ≤ w.δ j →
      M ≤ w.corrected lo j z p A := by
  have lim : Tendsto (fun j : ℕ => |M| * (2 * (1 / ((j:ℝ)+1)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_mul |M|
  filter_upwards [hw B, lim.eventually (gt_mem_nhds hb)] with j box small
  intro lo z p A hz hB ha hp hz'
  have cost := w.corrected_production j hz p ha
  rw [box z hz hB, one_pow, one_mul] at cost
  have hl := logLevel_pos (w.kpos j) (w.d j)
  have pos := mul_pos hl (add_pos_of_nonneg_of_pos (hz i) (w.d j))
  refine le_trans ((le_div_iff₀ pos).mpr ?_) cost
  apply le_trans _ (le_trans (le_of_lt small) hp)
  refine mul_le_mul (le_abs_self _) ?_ pos.le (abs_nonneg _)
  calc
    _ ≤ logLevel (w.K j) (w.δ j) * (w.δ j + w.δ j) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hz' _) hl.le
    _ = 2 * (w.δ j * logLevel (w.K j) (w.δ j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (w.small j) (by norm_num)

/-- A bounded integral leaves little room for an enabled target to be
below the cutoff on a production event. Choose the index before choosing
the profiles, the event, or the finite measure. -/
theorem production_small_set {Y : Type*} [MeasurableSpace Y] (hw : w.coversBoxes)
    (B : ℝ) {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ {ν : Measure Y} [IsFiniteMeasure ν] {lo : ℝ} {z : Y → S → ℝ}
      {p : Y → Fin n → S → ℝ} {A : Y → S → Fin n → Fin n → ℝ} {D : Set Y},
      Measurable z → MeasurableSet D →
      (∀ᵐ y ∂ν.restrict D, (∀ k, 0 ≤ z y k) ∧ (∀ k, z y k ≤ B) ∧
        Elliptic lo hi (A y) ∧ b ≤ N.production (z y) i) →
      Integrable (fun y => w.corrected lo j (z y) (p y) (A y)) ν →
      (∀ᵐ y ∂ν, 0 ≤ w.corrected lo j (z y) (p y) (A y)) →
      (∫ y, w.corrected lo j (z y) (p y) (A y) ∂ν) ≤ 2 →
      ν.real {y | y ∈ D ∧ z y i ≤ w.δ j} ≤ η := by
  filter_upwards [w.production_large hw B hb (2 / η)] with j large
  intro ν _ lo z p A D mz md event integ nn budget
  let W := {y | y ∈ D ∧ z y i ≤ w.δ j}
  have mw : MeasurableSet W :=
    md.inter (measurableSet_le ((measurable_pi_apply i).comp mz) measurable_const)
  have cost : (∫ y, W.indicator (fun _ => 2 / η) y ∂ν) ≤ 2 := by
    refine le_trans (integral_mono_ae ((integrable_const _).indicator mw) integ ?_) budget
    filter_upwards [ae_imp_of_ae_restrict event, nn] with y hy hn
    by_cases h : y ∈ W
    · rw [Set.indicator_of_mem h]
      obtain ⟨hz, hB, ha, hp⟩ := hy h.1
      exact large _ _ _ hz hB ha hp h.2
    · rw [Set.indicator_of_notMem h]
      exact hn
  rw [integral_indicator_const _ mw, smul_eq_mul, ← mul_div_assoc, div_le_iff₀ hη] at cost
  change ν.real W ≤ η
  linarith

end SpatialRDAttractor.Entry.PresenceFamily
