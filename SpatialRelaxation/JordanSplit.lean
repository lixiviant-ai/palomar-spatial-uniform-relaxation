module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Sum unit-window estimates, clipping the last window at the endpoint. -/
theorem split_bound {a b : ℝ} {m : ℕ} {f : ℝ → ℝ} {B : ℕ → ℝ}
    (hb : b ∈ Ioc (a+m) (a+m+1)) (hi : IntegrableOn f (Ioc a b))
    (h : ∀ i ∈ Finset.range (m+1), (∫ t in Ioc (a+i) (min (a+i+1) b), f t) ≤ B i) :
    (∫ t in Ioc a b, f t) ≤ ∑ i ∈ Finset.range (m+1), B i := by
  induction m generalizing b with
  | zero =>
    have l := h 0 (by simp)
    rw [min_eq_right hb.2] at l
    simpa using l
  | succ m ih =>
    let c := a + ((m+1:ℕ):ℝ)
    have ac : a ≤ c := le_add_of_nonneg_right (by positivity)
    have cb : c < b := hb.1
    have ic := hi.mono_set (Ioc_subset_Ioc ac (le_refl b))
    have ia := hi.mono_set (Ioc_subset_Ioc (le_refl a) cb.le)
    rw [← Ioc_union_Ioc_eq_Ioc ac cb.le,setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ia ic,Finset.sum_range_succ]
    have last := h (m+1) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    rw [min_eq_right hb.2] at last
    refine add_le_add (ih ?_ ia ?_) last
    · simp [c,add_assoc]
    intro i hi'
    have l := h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi')))
    have e : a+i+1 ≤ c := by
      rw [add_assoc]
      apply add_le_add le_rfl
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi')
    rw [min_eq_left e]
    rwa [min_eq_left (e.trans cb.le)] at l

end SpatialRDAttractor.Entry
