module

public import SpatialRelaxation.Returns
public import SpatialRelaxation.ReturnsFloor

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

/-- Exclusion after selection of a boundary face. In the sequence of moving
windows, x is the total missing mean. The admissible sets Q are regular
times inside the windows. The fixed cap need only be positive on strip
limits. Early positivity may use a different cap for each fixed window A.
Neither cap is required to have a uniform modulus of continuity. -/
theorem excludeFace {X D : Type*} [TopologicalSpace X]
    {u : ℕ → ℝ → X} {Q R : ℕ → Set ℝ} {x : X → ℝ} {K : Set X}
    {G : D → X → ℝ} {z : X} {b : ℕ → ℝ} {l h f : ℝ} {d : D}
    {err : ℕ → ℕ → ℝ} {tube : X → Prop}
    (hx : Continuous x) (hu : ∀ i, Continuous (fun t => x (u i t)))
    (dense : ∀ i, Dense (R i))
    (extract : ∀ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop →
      Tendsto t atTop atTop → (∀ n, t n ∈ Q (i n)) →
      ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n => u (i (σ n)) (t (σ n))) atTop (𝓝 y))
    (hl : 0 < l) (hlh : l < h) (hf : 0 < f)
    (pos : ∀ y ∈ K, x y ∈ Icc l h → ContinuousAt (G d) y ∧ 0 < G d y)
    (endTime : Tendsto b atTop atTop) (regB : ∀ i, b i ∈ R i)
    (within : ∀ i, ∀ t ∈ R i, 0 ≤ t → t ≤ b i → t ∈ Q i)
    (endLim : Tendsto (fun i => u i (b i)) atTop (𝓝 z))
    (zero : x z = 0) (vanish : ∀ e, ContinuousAt (G e) z ∧ G e z = 0)
    (inside : ∀ᶠ A : ℕ in atTop, ∀ᶠ i in atTop, ∀ t ∈ Icc (A : ℝ) (b i),
      x (u i t) < h → tube (u i t))
    (early : ∀ᶠ A : ℕ in atTop, ∃ e, ∀ᶠ i in atTop, ∀ t ∈ R i,
      t ∈ Icc (A : ℝ) (A + 1) → x (u i t) < l → f ≤ G e (u i t))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ A in atTop, ∀ᶠ i in atTop, err A i < ε)
    (budget : ∀ (A : ℕ) i e c, c ∈ R i → b i ∈ R i → c ∈ Icc (A : ℝ) (b i) →
      (∀ t ∈ Icc c (b i), tube (u i t)) → G e (u i c) ≤ G e (u i (b i)) + err A i) :
    False := by
  obtain ⟨δ, hδ, N, floorG⟩ := lateStripFloor extract hx pos
  let g := min f δ
  have hg : 0 < g := lt_min hf hδ
  obtain ⟨A, hA, hTube, ⟨e, he⟩, hs⟩ :=
    ((eventually_ge_atTop N).and (inside.and (early.and (small _ (half_pos hg))))).exists
  choose a ha ha' using fun i => (dense i).exists_between
    (show (A : ℝ) < A + 1 from lt_add_of_pos_right _ zero_lt_one)
  have na (i : ℕ) : (N : ℝ) ≤ a i := (Nat.cast_le.mpr hA).trans (ha' i).1.le
  have ab : ∀ᶠ i in atTop, a i ≤ b i := by
    filter_upwards [endTime.eventually (eventually_ge_atTop ((A : ℝ) + 1))] with i hi
    exact (ha' i).2.le.trans hi
  refine twoCap_exclusion (G := fun i e t => G e (u i t)) (tube := fun i t => tube (u i t))
    (d₀ := d) hu dense ab ha regB hl hlh hg ?_ ?_ ?_ ⟨e, ?_⟩ hs ?_ ?_
  · filter_upwards [hTube] with i hi
    exact fun t ht => hi t ⟨(ha' i).1.le.trans ht.1, ht.2⟩
  · exact fun i j c hc hb hci => budget A i j c hc hb ⟨(ha' i).1.le.trans hci.1, hci.2⟩
  · filter_upwards [eventually_ge_atTop N] with i hi
    intro c hc hci hcx
    have nc := (na i).trans hci.1
    exact (min_le_right f δ).trans (floorG i hi c
      (within i c hc ((Nat.cast_nonneg N).trans nc) hci.2) nc
      ⟨(sub_le_self l hδ.le).trans hcx.1, hcx.2.le.trans (le_add_of_nonneg_right hδ.le)⟩)
  · filter_upwards [he] with i hi
    exact fun hlt => (min_le_left f δ).trans
      (hi (a i) (ha i) (Ioo_subset_Icc_self (ha' i)) hlt)
  · rw [← zero]
    exact (hx.tendsto z).comp endLim
  · intro j
    rw [← (vanish j).2]
    exact (vanish j).1.tendsto.comp endLim

end SpatialRDAttractor
