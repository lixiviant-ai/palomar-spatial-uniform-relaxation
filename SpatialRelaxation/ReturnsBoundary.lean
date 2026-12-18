module

public import SpatialRelaxation.ReturnsTube

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

/-- Boundary exclusion for moving windows. The analytic inputs are profile
compactness, a local family of barriers on each face, their early-window
floor and their one-sided budget inequalities. The window ends L can move
independently of the times realizing the limit. No floor on a return strip
or tube condition on the trajectories is assumed. -/
theorem noBoundaryFamily {S X D : Type*} [Fintype S] [PseudoMetricSpace X]
    {K : Set X} {m : S → X → ℝ} {u : ℕ → ℝ → X} {L : ℕ → ℝ}
    {B : ℝ} (pB : 0 < B) (ne : K.Nonempty)
    (bd : ∀ y ∈ K, ∃ i, m i y = 0)
    (extract : ∀ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop →
      Tendsto t atTop atTop → (∀ n, t n ∈ Icc 0 (L (i n))) →
      ∃ y ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n => u (i (σ n)) (t (σ n))) atTop (𝓝 y))
    (realized : ∀ y ∈ K, ∃ (i : ℕ → ℕ) (t : ℕ → ℝ), Tendsto i atTop atTop ∧
      Tendsto t atTop atTop ∧ (∀ n, t n ∈ Icc 0 (L (i n))) ∧
      Tendsto (fun n => u (i n) (t n)) atTop (𝓝 y))
    (cu : ∀ i, Continuous (u i)) (cm : ∀ i, Continuous (m i))
    (box : ∀ i, ∀ t ∈ Icc 0 (L i), ∀ j, m j (u i t) ∈ Icc 0 B)
    (barrier : ∀ z ∈ K, ∀ Z : Finset S, Z.Nonempty → (∑ j ∈ Z, m j z) = 0 → (∀ j ∉ Z, 0 < m j z) →
      ∀ κ : ℝ, 0 < κ → 2 * κ ≤ 1 / (B + 1) →
      ∃ (s f : ℝ) (G : D → X → ℝ) (d : D) (R : ℕ → Set ℝ) (err : ℕ → ℕ → ℝ),
      0 < s ∧ 0 < f ∧ (∀ i, Dense (R i)) ∧
      (∀ e, ContinuousAt (G e) z ∧ G e z = 0) ∧
      (∀ y ∈ K, faceTube m Z B κ s y → 0 < (∑ j ∈ Z, m j y) →
        ContinuousAt (G d) y ∧ 0 < G d y) ∧
      (∀ᶠ A : ℕ in atTop, ∃ e, ∀ᶠ i in atTop, ∀ t ∈ R i,
        t ∈ Icc (A : ℝ) (A + 1) → faceTube m Z B κ s (u i t) →
        f ≤ G e (u i t)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ A in atTop, ∀ᶠ i in atTop, err A i < ε) ∧
      (∀ (A : ℕ) i e c b, c ∈ R i → b ∈ R i → c ∈ Icc (A : ℝ) b → b ≤ L i →
        (∀ t ∈ Icc c b, faceTube m Z B κ s (u i t)) →
          G e (u i c) ≤ G e (u i b) + err A i)) : False := by
  obtain ⟨z, hz, Z, hZ, zero, residents, δ, hd, tube, pick⟩ :=
    prepareFace ne bd extract realized cu cm box
  let κ := min δ (1 / (B + 1)) / 2
  have pk : 0 < κ := half_pos (lt_min hd (by positivity))
  have hk : 2 * κ = min δ (1 / (B + 1)) := mul_div_cancel₀ _ (by norm_num)
  obtain ⟨s, f, G, d, R, err, ps, pf, dense, vanish, strip, early, small, budget⟩ :=
    barrier z hz Z hZ zero residents κ pk (hk.le.trans (min_le_right _ _))
  let h := min δ s / 4
  have ph : 0 < h := by unfold h; positivity
  have hs : 2 * h < min δ s := by unfold h; linarith [lt_min hd ps]
  obtain ⟨onK, inside⟩ := tube κ s h (hk.le.trans (min_le_left _ _))
    (hs.trans_le (min_le_left _ _)) (hs.trans_le (min_le_right _ _))
  obtain ⟨i, b, hi, hb, reg, bl, conv⟩ := pick R dense
  let x (y : X) := ∑ j ∈ Z, m j y
  have hx : Continuous x := continuous_finsetSum _ fun j _ => cm j
  have hl : h / 2 < h := half_lt_self ph
  have h2 : h ≤ 2 * h := by linarith
  refine excludeFace (u := fun n => u (i n)) (R := fun n => R (i n))
    (Q := fun n => Icc 0 (L (i n))) (K := K) (tube := faceTube m Z B κ s)
    (err := fun A n => err A (i n)) (d := d)
    hx (fun n => hx.comp (cu (i n))) (fun n => dense (i n)) ?_
    (half_pos ph) hl pf ?_ hb reg ?_ conv zero vanish ?_ ?_ ?_ ?_
  · exact fun j t hj ht ok => extract (i ∘ j) t (hi.comp hj) ht ok
  · exact fun y hy hxy => strip y hy (onK y hy (hxy.2.trans h2))
      ((half_pos ph).trans_le hxy.1)
  · exact fun n t _ ht ht' => ⟨ht, ht'.trans (bl n)⟩
  · filter_upwards [inside] with A hA
    filter_upwards [hi.eventually hA] with n hn
    exact fun t ht hxt => hn t ⟨ht.1, ht.2.trans (bl n)⟩ (hxt.le.trans h2)
  · filter_upwards [inside, early] with A hA hE
    obtain ⟨e, he⟩ := hE
    refine ⟨e, ?_⟩
    filter_upwards [hi.eventually hA, hi.eventually he,
      hb.eventually (eventually_ge_atTop ((A : ℝ) + 1))] with n hn hn' hbn
    exact fun t ht hti hxt => hn' t ht hti (hn t
      ⟨hti.1, hti.2.trans (hbn.trans (bl n))⟩ ((hxt.trans hl).le.trans h2))
  · intro ε hε
    filter_upwards [small ε hε] with A hA
    exact hi.eventually hA
  · exact fun A n e c hc hr hci => budget A (i n) e c (b n) hc hr hci (bl n)

end SpatialRDAttractor
