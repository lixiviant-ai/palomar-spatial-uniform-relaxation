module

public import SpatialRelaxation.ReturnsAssembly
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

variable {S X : Type*} [Fintype S] {K : Set X} {m : S → X → ℝ}

/-- Choose a limit with the largest number of vanishing species. At every
other limit with zero total over that face, precisely the same species vanish. -/
theorem selectMinimalFace (ne : K.Nonempty) (nn : ∀ y ∈ K, ∀ i, 0 ≤ m i y)
    (bd : ∀ y ∈ K, ∃ i, m i y = 0) :
    ∃ z ∈ K, ∃ Z : Finset S, Z.Nonempty ∧ (∀ i ∈ Z, m i z = 0) ∧
      ∀ y ∈ K, (∑ i ∈ Z, m i y) = 0 → ∀ i ∉ Z, 0 < m i y := by
  classical
  let missing := fun y => Finset.univ.filter (fun i => m i y = 0)
  obtain ⟨Z, ⟨z, hz, rfl⟩, best⟩ := Set.exists_max_image (missing '' K)
    Finset.card (Set.toFinite _) (ne.image missing)
  have mem (i : S) (y : X) : i ∈ missing y ↔ m i y = 0 := by simp [missing]
  obtain ⟨s, hs⟩ := bd z hz
  refine ⟨z, hz, missing z, ⟨s, (mem s z).mpr hs⟩, fun i hi => (mem i z).mp hi, ?_⟩
  intro y hy hsum i hi
  have sub : missing z ⊆ missing y := fun j hj =>
    (mem j y).mpr ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn y hy k)).mp hsum j hj)
  have eq := Finset.eq_of_subset_of_card_le sub (best _ ⟨y, hy, rfl⟩)
  exact (nn y hy i).lt_of_ne fun e => hi (eq.symm ▸ (mem i y).mpr e.symm)

variable [TopologicalSpace X] {u : ℕ → ℝ → X} {Q : ℕ → Set ℝ}

/-- The uniform resident bound also covers an empty resident set. The floor
is fixed before choosing the barrier. The same floor works on limiting profiles. -/
theorem residentFloor {Z : Finset S}
    (extract : ∀ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop →
      Tendsto t atTop atTop → (∀ n, t n ∈ Q (i n)) →
      ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n => u (i (σ n)) (t (σ n))) atTop (𝓝 y))
    (realized : ∀ y ∈ K, ∃ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop ∧
      Tendsto t atTop atTop ∧ (∀ n, t n ∈ Q (i n)) ∧
      Tendsto (fun n => u (i n) (t n)) atTop (𝓝 y))
    (cm : ∀ i, Continuous (m i))
    (nn : ∀ i, ∀ t ∈ Q i, ∀ j, 0 ≤ m j (u i t))
    (pos : ∀ y ∈ K, (∑ i ∈ Z, m i y) = 0 → ∀ i ∉ Z, 0 < m i y) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ y ∈ K, (∑ i ∈ Z, m i y) < δ → ∀ j ∉ Z, δ ≤ m j y) ∧
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Q i, (N : ℝ) ≤ t →
        (∑ j ∈ Z, m j (u i t)) ≤ δ → ∀ j ∉ Z, δ ≤ m j (u i t) := by
  classical
  let x (y : X) := ∑ i ∈ Z, m i y
  have hx : Continuous x := continuous_finsetSum _ fun i _ => cm i
  have aux : ∃ G : X → ℝ, Continuous G ∧ (∀ y j, j ∉ Z → G y ≤ m j y) ∧
      ∀ y ∈ K, x y = 0 → 0 < G y := by
    by_cases h : Zᶜ.Nonempty
    · refine ⟨fun y => Zᶜ.inf' h (fun i => m i y),
        Continuous.finset_inf'_apply (f := m) h (fun i _ => cm i), ?_, ?_⟩
      · exact fun y j hj => Finset.inf'_le _ (Finset.mem_compl.mpr hj)
      · intro y hy hxy
        exact (Finset.lt_inf'_iff h).mpr fun i hi =>
          pos y hy hxy i (Finset.mem_compl.mp hi)
    · exact ⟨fun _ => 1, continuous_const, fun _ j hj =>
        False.elim (h ⟨j, Finset.mem_compl.mpr hj⟩), fun _ _ _ => zero_lt_one⟩
  obtain ⟨G, hG, leG, hp⟩ := aux
  obtain ⟨δ, hd, N, hN⟩ := lateStripFloor (l := 0) (h := 0) (G := G) extract hx
    fun y hy hh => ⟨hG.continuousAt, hp y hy (le_antisymm hh.2 hh.1)⟩
  have floor (i : ℕ) (hi : N ≤ i) (t : ℝ) (ht : t ∈ Q i) (ht' : (N : ℝ) ≤ t)
      (hs : x (u i t) ≤ δ) (j : S) (hj : j ∉ Z) : δ ≤ m j (u i t) := by
    have hn : 0 ≤ x (u i t) := Finset.sum_nonneg (fun k _ => nn i t ht k)
    exact (hN i hi t ht ht' ⟨(sub_le_self _ hd.le).trans hn, by rwa [zero_add]⟩).trans
      (leG _ _ hj)
  refine ⟨δ, hd, ?_, N, floor⟩
  intro y hy hxy j hj
  obtain ⟨i, t, hi, ht, hq, conv⟩ := realized y hy
  apply ge_of_tendsto ((cm j).continuousAt.tendsto.comp conv)
  filter_upwards [hi.eventually (eventually_ge_atTop N), ht.eventually (eventually_ge_atTop (N : ℝ)),
    ((hx.tendsto y).comp conv).eventually (gt_mem_nhds hxy)] with n hn hn' hn''
  exact floor (i n) hn (t n) (hq n) hn' (le_of_lt hn'') j hj

end SpatialRDAttractor
