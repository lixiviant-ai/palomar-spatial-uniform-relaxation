module

public import SpatialRelaxation.FlowCommon
public import SpatialRelaxation.Returns

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

variable {γ : ℝ}
namespace Failure
variable (h : Failure U N q lo hi B γ)
variable (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo)

include op bd conn lip hq hl


/-- Apply the two-cap estimate on one sufficiently late member of the
refined sequence. The tail and both floors precede the choice of A.
Only the stay cap may depend on A. -/
theorem exclude (Z : Finset S) {z : S → ℝ} (hz : z ∈ h.limits)
    (zero : ∀ i ∈ Z, z i = 0)
    (x : ℕ → ℝ → ℝ) (R : ℕ → Set ℝ) (G : ℕ → ℕ → ℝ → ℝ)
    (cx : ∀ j, Continuous (x j)) (dense : ∀ j, Dense (R j))
    (full : ∀ j, ∀ᵐ t : ℝ, 0 < t → t ∈ R j)
    (agree : ∀ j t, t ∈ R j → 0 < t → t ∈ h.D j ∧ x j t = ∑ i ∈ Z, h.mean j t i)
    {l r C : ℝ} (lp : 0 < l) (lr : l < r) (cp : 0 < C) (M : ℕ)
    (budget : ∀ j e c b, c ∈ R j → b ∈ R j → h.valid j c → h.valid j b →
      (M:ℝ) ≤ c → c ≤ b → (∀ t ∈ Icc c b, x j t < r) →
      G e j c ≤ G e j b + C * ((h.g j).loss U N q c b).toReal)
    (strip : ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ j ≥ L, ∀ t, h.valid j t → (L:ℝ) ≤ t →
      (∑ i ∈ Z, h.mean j t i) ∈ Icc l r → δ ≤ G 0 j t)
    (early : ∀ᶠ A : ℕ in atTop, ∃ e : ℕ, ∀ᶠ j in atTop, ∀ t, h.valid j t →
      t ∈ Icc (A:ℝ) (A+1) → (∑ i ∈ Z, h.mean j t i) ≤ l → 1/4 ≤ G e j t)
    (finish : ∀ e (s : ℕ → ℕ) (a : ℕ → ℝ), (∀ j, h.valid (s j) (a j)) →
      (∀ i, Tendsto (fun j => ∫ y, |(h.g (s j)).u (a j) y i - z i| ∂domainMeasure U)
        atTop (𝓝 0)) → Tendsto (fun j => G e (s j) (a j)) atTop (𝓝 0)) : False := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨δ,dp,L,floorG⟩ := strip
  let g := min δ (1/4)
  have gp : 0 < g := lt_min dp (by norm_num)
  obtain ⟨A,am,al,⟨e,good⟩,tiny⟩ := ((eventually_ge_atTop M).and
    ((eventually_ge_atTop L).and (early.and (h.tail (g/2/C) (by positivity))))).exists
  obtain ⟨s,b,hs,hb,vb,rb,lim⟩ := h.realize_refined op bd conn lip hq hl hz full
  have ml := h.mean_limit op bd conn hq vb lim
  have sum : Continuous (fun y : S → ℝ => ∑ i ∈ Z, y i) := by fun_prop
  have low : Tendsto (fun j => ∑ i ∈ Z, h.mean (s j) (b j) i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Finset.sum_eq_zero zero] using (sum.tendsto z).comp ml
  have small := gt_mem_nhds (half_pos gp)
  obtain ⟨j,big,late,ga,loss,loB,fin0,finE⟩ :=
    ((hs.eventually (eventually_ge_atTop L)).and
      ((hb.eventually (eventually_ge_atTop ((A:ℝ)+1))).and
      ((hs.eventually good).and ((hs.eventually tiny).and
      ((low.eventually (gt_mem_nhds lp)).and
      (((finish 0 s b vb lim).eventually small).and
       ((finish e s b vb lim).eventually small))))))).exists
  obtain ⟨a,ra,ia⟩ := (dense (s j)).exists_between (lt_add_one (A:ℝ))
  have ab := ia.2.le.trans late
  have ap := (Nat.cast_nonneg A).trans_lt ia.1
  have bj := (le_add_of_nonneg_right zero_le_one).trans (vb j).2
  have valid' (t) (rt : t ∈ R (s j)) (it : t ∈ Icc a (b j)) :
      h.valid (s j) t ∧ x (s j) t = ∑ i ∈ Z, h.mean (s j) t i := by
    obtain ⟨dt,eq⟩ := agree _ _ rt (ap.trans_le it.1)
    exact ⟨⟨dt,(add_le_add_left it.2 1).trans (vb j).2⟩,eq⟩
  have lowx : x (s j) (b j) < l := by
    rw [(valid' _ (rb j) (right_mem_Icc.mpr ab)).2]
    exact loB
  have cost : C * ((h.g (s j)).loss U N q A (s j)).toReal < g/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ cp).mp loss
  have bound := twoCap_bound (G := fun d => G d (s j)) (tube := fun t => x (s j) t < r)
    (d₀ := 0) (d₁ := e) (g := g) (e := C * ((h.g (s j)).loss U N q A (s j)).toReal)
    (cx _) (dense _) ab ra (rb j) lr lowx (fun _ _ hx => hx)
  apply (add_halves g ▸ (add_lt_add (max_lt fin0 finE) cost) :
    max (G 0 (s j) (b j)) (G e (s j) (b j)) +
      C * ((h.g (s j)).loss U N q A (s j)).toReal < g).not_ge
  apply bound
  · intro d c rc rb' ic stay
    have ac := ia.1.le.trans ic.1
    refine (budget _ d _ _ rc rb' (valid' _ rc ic).1 (vb j)
      ((Nat.cast_le.mpr am).trans ac) ic.2 stay).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      ((h.reg _).toEnergyTimes.finite (Nat.cast_nonneg A) (Nat.cast_nonneg (s j)))
      (loss_mono ac bj)) cp.le) _
  · intro c rc ic strip'
    obtain ⟨vc,eq⟩ := valid' _ rc ic
    rw [eq] at strip'
    exact (min_le_left _ _).trans (floorG _ big _ vc
      ((Nat.cast_le.mpr al).trans (ia.1.le.trans ic.1)) ⟨strip'.1,strip'.2.le⟩)
  · intro xa
    obtain ⟨va,eq⟩ := valid' _ ra (left_mem_Icc.mpr ab)
    rw [eq] at xa
    exact (min_le_right _ _).trans (ga a va (Ioo_subset_Icc_self ia) xa.le)

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
