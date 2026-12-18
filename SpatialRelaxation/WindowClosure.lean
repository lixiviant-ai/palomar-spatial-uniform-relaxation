module

public import SpatialRelaxation.WindowRounds

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X]
    {N : Network S E} {hi lo B P : ℝ} {q : S → ℝ} {w : ∀ i, PresenceFamily N n hi i}

/-- A uniform mark for every species reached in m rounds. The witnesses
may occur at different regular times in the same trajectory. -/
theorem window_rounds (μ : Measure X) [IsProbabilityMeasure μ] (F T : ℝ)
    {b₀ p₀ : ℝ} (hq : ∀ i, 0 < q i) (hw : ∀ i, (w i).coversBoxes)
    (hB : 0 ≤ B) (hl : 0 < lo) (hP : 0 ≤ P) (hb : 0 < b₀) (hp : 0 < p₀)
    (m : ℕ) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ {v R}, WindowTrack μ q w lo B F P T v R →
      ∀ t ∈ R, (m:ℝ) ≤ t → t ≤ T →
      ∀ i ∈ N.rounds {k | p₀ ≤ μ.real {x | b₀ < v 0 x k}} m,
        ∃ r ∈ R, r ≤ (m:ℝ) ∧ p ≤ μ.real {x | b < v r x i} := by
  induction m with
  | zero =>
    refine ⟨b₀,p₀,hb,hp,?_⟩
    intro v R h t ht hmt htT i hi
    exact ⟨0,h.zero,by simp,hi⟩
  | succ m ih =>
    obtain ⟨b,p,bp,pp,old⟩ := ih
    obtain ⟨d,dp,db,step⟩ := window_step μ F T hq hw hB hl hP bp pp
    refine ⟨d,min p (1/4),dp,lt_min pp (by norm_num),?_⟩
    intro v R h t ht hmt htT i hi
    rw [Nat.cast_succ] at hmt ⊢
    have prev := old h t ht ((le_add_of_nonneg_right zero_le_one).trans hmt) htT
    let J := N.rounds {k | p₀ ≤ μ.real {x | b₀ < v 0 x k}} m
    by_cases hj : i ∈ J
    · obtain ⟨r,hr,lr,frac⟩ := prev i hj
      refine ⟨r,hr,lr.trans (le_add_of_nonneg_right zero_le_one),
        (min_le_left _ _).trans (frac.trans (measureReal_mono ?_))⟩
      exact fun x hx => lt_of_le_of_lt db hx
    rw [Network.rounds] at hi
    obtain ⟨e,he,hd⟩ := hi.resolve_left hj
    have src : N.src e i = 0 := Nat.eq_zero_of_not_pos fun hpos => hj (he i hpos)
    obtain ⟨r,hr,lr,frac⟩ := step h t ht htT m (Nat.cast_nonneg _) hmt e i src hd
      (fun k hk => prev k (he k hk))
    exact ⟨r,hr,lr,(min_le_right _ _).trans frac⟩

/-- Finite-window bound at all regular endpoints, with the threshold
chosen before the track and before its regular times. -/
theorem window_tracks (μ : Measure X) [IsProbabilityMeasure μ] (F T : ℝ)
    {γ η : ℝ} (hq : ∀ i, 0 < q i) (hw : ∀ i, (w i).coversBoxes)
    (hB : 0 ≤ B) (hl : 0 < lo) (hP : 0 ≤ P) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ {v R}, WindowTrack μ q w lo B F P T v R →
      (∀ Z, N.Siphon Z → γ ≤ ∑ i ∈ Z, ∫ x, v 0 x i ∂μ) →
      ∀ t ∈ R, (Fintype.card S:ℝ)+1 ≤ t → t ≤ T →
        ∀ i, μ.real {x | v t x i ≤ d} < η := by
  obtain ⟨b₀,p₀,hb,hp,cl⟩ := windowSeedClosure μ N hq hB hγ
  obtain ⟨b,p,bp,pp,marks⟩ := window_rounds μ F T hq hw hB hl hP hb hp (Fintype.card S)
  choose c hc finish using fun i => windowFinish μ F T i hq (hw i) hB hl hP bp pp hη
  obtain ⟨d,hd,dc⟩ := common_window_floor hc
  refine ⟨d,hd,?_⟩
  intro v R h margin t ht hmt htT i
  obtain ⟨int,bd⟩ := h.entropy_bound 0 h.zero
  have eq := cl (v 0) (h.slice 0) (h.nn 0 h.zero) int bd margin
  have mark := marks h t ht ((le_add_of_nonneg_right zero_le_one).trans hmt) htT
  rw [N.rounds_eq_closure,eq] at mark
  obtain ⟨r,hr,lr,frac⟩ := mark i (mem_univ _)
  have small := finish i h r hr t ht ((add_le_add_left lr 1).trans hmt) htT frac
  exact lt_of_le_of_lt (measureReal_mono fun x hx => (show v t x i ≤ d from hx).trans (dc i)) small

end SpatialRDAttractor.Entry
