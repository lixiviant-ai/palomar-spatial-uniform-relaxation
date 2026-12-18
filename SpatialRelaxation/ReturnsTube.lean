module

public import SpatialRelaxation.ReturnsFace
public import SpatialRelaxation.ReturnsRefine

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

variable {S X : Type*} [Fintype S] [PseudoMetricSpace X] {K : Set X}
    {m : S → X → ℝ} {u : ℕ → ℝ → X} {L : ℕ → ℝ}

/-- The tube of Proposition 3.1, expressed on the profile via its coordinate means. -/
def faceTube (m : S → X → ℝ) (Z : Finset S) (B κ s : ℝ) (y : X) : Prop :=
  (∀ i, m i y ∈ Icc 0 B) ∧ (∀ i ∉ Z, 2 * κ ≤ m i y) ∧ (∑ i ∈ Z, m i y) < s

/-- Select a face and fix a positive resident margin before choosing the
barrier radius. All sufficiently late visits with missing mean at most
twice the high threshold lie in the tube. This includes nonregular times.
After selection, one can still choose the dense regular set for the endpoints. -/
theorem prepareFace {B : ℝ} (ne : K.Nonempty)
    (bd : ∀ y ∈ K, ∃ i, m i y = 0)
    (extract : ∀ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop →
      Tendsto t atTop atTop → (∀ n, t n ∈ Icc 0 (L (i n))) →
      ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n => u (i (σ n)) (t (σ n))) atTop (𝓝 y))
    (realized : ∀ y ∈ K, ∃ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop ∧
      Tendsto t atTop atTop ∧ (∀ n, t n ∈ Icc 0 (L (i n))) ∧
      Tendsto (fun n => u (i n) (t n)) atTop (𝓝 y))
    (cu : ∀ i, Continuous (u i)) (cm : ∀ i, Continuous (m i))
    (box : ∀ i, ∀ t ∈ Icc 0 (L i), ∀ j, m j (u i t) ∈ Icc 0 B) :
    ∃ z ∈ K, ∃ Z : Finset S, Z.Nonempty ∧ (∑ j ∈ Z, m j z) = 0 ∧ (∀ j ∉ Z, 0 < m j z) ∧
    ∃ δ : ℝ, 0 < δ ∧
      (∀ κ s h : ℝ, 2 * κ ≤ δ → 2 * h < δ → 2 * h < s →
        (∀ y ∈ K, (∑ j ∈ Z, m j y) ≤ 2 * h → faceTube m Z B κ s y) ∧
        ∀ᶠ A : ℕ in atTop, ∀ᶠ i in atTop, ∀ t ∈ Icc (A : ℝ) (L i),
          (∑ j ∈ Z, m j (u i t)) ≤ 2 * h → faceTube m Z B κ s (u i t)) ∧
      ∀ R : ℕ → Set ℝ, (∀ i, Dense (R i)) →
        ∃ (i : ℕ → ℕ) (b : ℕ → ℝ), Tendsto i atTop atTop ∧ Tendsto b atTop atTop ∧
          (∀ n, b n ∈ R (i n)) ∧ (∀ n, b n ≤ L (i n)) ∧
          Tendsto (fun n => u (i n) (b n)) atTop (𝓝 z) := by
  have limBox (y : X) (hy : y ∈ K) (j : S) : m j y ∈ Icc 0 B := by
    obtain ⟨i, t, _, _, hq, conv⟩ := realized y hy
    exact isClosed_Icc.mem_of_tendsto ((cm j).continuousAt.tendsto.comp conv)
      (Eventually.of_forall (fun n => box _ _ (hq n) j))
  obtain ⟨z, hz, Z, hZ, zero, pos⟩ :=
    selectMinimalFace ne (fun y hy j => (limBox y hy j).1) bd
  obtain ⟨δ, hd, floorK, N, floorN⟩ :=
    residentFloor (Q := fun i => Icc 0 (L i)) extract realized cm
      (fun i t ht j => (box i t ht j).1) pos
  refine ⟨z, hz, Z, hZ, Finset.sum_eq_zero zero, pos z hz (Finset.sum_eq_zero zero), δ, hd, ?_, ?_⟩
  · intro κ s h hk hh hs
    constructor
    · intro y hy he
      exact ⟨limBox y hy, fun j hj => hk.trans (floorK y hy
        (he.trans_lt hh) j hj), he.trans_lt hs⟩
    · filter_upwards [eventually_ge_atTop N] with A hA
      filter_upwards [eventually_ge_atTop N] with i hi
      intro t ht he
      have hq : t ∈ Icc 0 (L i) := ⟨(Nat.cast_nonneg A).trans ht.1, ht.2⟩
      exact ⟨box i t hq, fun j hj => hk.trans (floorN i hi t hq
        ((Nat.cast_le.mpr hA).trans ht.1) (he.trans hh.le) j hj), he.trans_lt hs⟩
  · intro R dense
    obtain ⟨i, t, hi, ht, hq, conv⟩ := realized z hz
    obtain ⟨b, hb, hr, hb', hlim⟩ := refineEndpoint (u := fun n => u (i n))
      (R := fun n => R (i n)) (fun n => cu (i n)) (fun n => dense (i n)) ht conv
    exact ⟨i, b, hi, hb, hr, fun n => (hb' n).le.trans (hq n).2, hlim⟩

end SpatialRDAttractor
