module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

/-- After the last excursion to the high threshold, any dense set of regular
times meets the open strip on the way back to a low endpoint. -/
theorem lastReturn {a b l h : ℝ} {x : ℝ → ℝ} {R : Set ℝ}
    (hx : Continuous x) (hr : Dense R) (hl : l < h) (hb : x b < l)
    (hit : ∃ t ∈ Icc a b, h ≤ x t) :
    ∃ c ∈ R, c ∈ Ioo a b ∧ x c ∈ Ioo l h ∧ ∀ t ∈ Icc c b, x t < h := by
  obtain ⟨u, hu, hu'⟩ := hit
  have compact : IsCompact (Icc a b ∩ x ⁻¹' Ici h) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hx)
  obtain ⟨d, hd, hmax⟩ := compact.exists_isMaxOn ⟨u, hu, hu'⟩ continuous_id.continuousOn
  have high : h ≤ x d := hd.2
  obtain ⟨y, hy, hy'⟩ := exists_between hl
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc' hd.1.2 hx.continuousOn
    (show y ∈ Icc (x b) (x d) from ⟨(hb.trans hy).le, hy'.le.trans high⟩)
  have ds : d < s := hs.1.lt_of_ne (by rintro rfl; exact (hy'.trans_le high).ne hsy.symm)
  have sb : s < b := hs.2.lt_of_ne (by rintro rfl; exact (hb.trans hy).ne hsy)
  obtain ⟨c, hc, hdc, hcx⟩ := hr.exists_mem_open
    (show IsOpen (Ioo d b ∩ x ⁻¹' Ioo l h) from isOpen_Ioo.inter (isOpen_Ioo.preimage hx))
    ⟨s, ⟨ds, sb⟩, show x s ∈ Ioo l h by rw [hsy]; exact ⟨hy, hy'⟩⟩
  have ac := hd.1.1.trans_lt hdc.1
  refine ⟨c, hc, ⟨ac, hdc.2⟩, hcx, ?_⟩
  intro t ht
  by_contra! he
  exact (hdc.1.trans_le ht.1).not_ge
    (isMaxOn_iff.mp hmax t ⟨⟨ac.le.trans ht.1, ht.2⟩, he⟩)

/-- The two-cap estimate uses only intervals inside the tube. The start cap
can depend on the initial window. The return cap works on every regular strip visit. -/
theorem twoCap_bound {a b l h g e : ℝ} {x : ℝ → ℝ} {R : Set ℝ} {D : Type*}
    {G : D → ℝ → ℝ} {tube : ℝ → Prop} {d₀ d₁ : D}
    (hx : Continuous x) (hr : Dense R) (hab : a ≤ b) (ha : a ∈ R) (hb : b ∈ R)
    (hl : l < h) (low : x b < l)
    (inside : ∀ t ∈ Icc a b, x t < h → tube t)
    (budget : ∀ d c, c ∈ R → b ∈ R → c ∈ Icc a b → (∀ t ∈ Icc c b, tube t) →
      G d c ≤ G d b + e)
    (strip : ∀ c ∈ R, c ∈ Icc a b → x c ∈ Ico l h → g ≤ G d₀ c)
    (early : x a < l → g ≤ G d₁ a) :
    g ≤ max (G d₀ b) (G d₁ b) + e := by
  have step (c : ℝ) (hc : c ∈ R) (hc' : c ∈ Icc a b)
      (stay : ∀ t ∈ Icc c b, x t < h) (d : D) (floorG : g ≤ G d c)
      (endG : G d b ≤ max (G d₀ b) (G d₁ b)) :
      g ≤ max (G d₀ b) (G d₁ b) + e := by
    apply le_trans (floorG.trans (budget d c hc hb hc' ?_)) (add_le_add_left endG _)
    exact fun t ht => inside t ⟨hc'.1.trans ht.1, ht.2⟩ (stay t ht)
  by_cases hit : ∃ t ∈ Icc a b, h ≤ x t
  · obtain ⟨c, hc, hc', hcx, stay⟩ := lastReturn hx hr hl low hit
    have mem := Ioo_subset_Icc_self hc'
    exact step c hc mem stay d₀ (strip c hc mem ⟨hcx.1.le, hcx.2⟩) (le_max_left _ _)
  · have stay : ∀ t ∈ Icc a b, x t < h := fun t ht => lt_of_not_ge fun hh => hit ⟨t, ht, hh⟩
    have mem := left_mem_Icc.mpr hab
    rcases lt_or_ge (x a) l with hs | hs
    · exact step a ha mem stay d₁ (early hs) (le_max_right _ _)
    · exact step a ha mem stay d₀ (strip a ha mem ⟨hs, stay a mem⟩) (le_max_left _ _)


/-- Along a sequence tending to a face, a single cap chosen for the initial
window and a single cap chosen for returns suffice. Endpoint control is only
pointwise in each fixed cap. -/
theorem twoCap_exclusion {a b err : ℕ → ℝ} {l h g : ℝ} {x : ℕ → ℝ → ℝ}
    {R : ℕ → Set ℝ} {D : Type*} {G : ℕ → D → ℝ → ℝ}
    {tube : ℕ → ℝ → Prop} {d₀ : D}
    (hx : ∀ n, Continuous (x n)) (hr : ∀ n, Dense (R n))
    (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (ha : ∀ n, a n ∈ R n) (hb : ∀ n, b n ∈ R n)
    (hl : 0 < l) (hlh : l < h) (hg : 0 < g)
    (inside : ∀ᶠ n in atTop, ∀ t ∈ Icc (a n) (b n), x n t < h → tube n t)
    (budget : ∀ n d c, c ∈ R n → b n ∈ R n → c ∈ Icc (a n) (b n) →
      (∀ t ∈ Icc c (b n), tube n t) → G n d c ≤ G n d (b n) + err n)
    (strip : ∀ᶠ n in atTop, ∀ c ∈ R n, c ∈ Icc (a n) (b n) →
      x n c ∈ Ico l h → g ≤ G n d₀ c)
    (early : ∃ d₁, ∀ᶠ n in atTop, x n (a n) < l → g ≤ G n d₁ (a n))
    (small : ∀ᶠ n in atTop, err n < g / 2)
    (low : Tendsto (fun n => x n (b n)) atTop (𝓝 0))
    (finish : ∀ d, Tendsto (fun n => G n d (b n)) atTop (𝓝 0)) : False := by
  obtain ⟨d₁, hearly⟩ := early
  have hp : 0 < g / 2 := half_pos hg
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [hab, inside, strip, hearly, small, low.eventually (gt_mem_nhds hl),
    (finish d₀).eventually (gt_mem_nhds hp), (finish d₁).eventually (gt_mem_nhds hp)]
    with n ab tubeN stripN earlyN eN lowN end₀ end₁
  have hbound := twoCap_bound (hx n) (hr n) ab (ha n) (hb n) hlh lowN
    tubeN (budget n) stripN earlyN
  have hlt := add_lt_add (max_lt end₀ end₁) eN
  rw [add_halves] at hlt
  exact hlt.not_ge hbound

end SpatialRDAttractor
