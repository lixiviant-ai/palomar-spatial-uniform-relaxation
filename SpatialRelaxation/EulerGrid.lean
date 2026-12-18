module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set
namespace SpatialRDAttractor.Entry

private theorem grid_pair {τ : ℝ} (tp : 0 < τ) (f : ℕ → ℝ) (k : ℕ) :
    IntegrableOn (fun t => f ⌊t/τ⌋₊) (Ico (0:ℝ) ((k:ℝ)*τ)) ∧
    (∫ t in Ico (0:ℝ) ((k:ℝ)*τ), f ⌊t/τ⌋₊) = τ * ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := (k:ℝ)*τ
    let b := ((k+1:ℕ):ℝ)*τ
    have h : b = a + τ := by simp [a,b,add_mul]
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) tp.le
    have hab : a ≤ b := h.symm ▸ le_add_of_nonneg_right tp.le
    have ae : (fun t : ℝ => f ⌊t/τ⌋₊) =ᵐ[volume.restrict (Ico a b)] (fun _ => f k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      have eq : ⌊t/τ⌋₊ = k := by
        rw [Nat.floor_eq_iff (div_nonneg (ha.trans ht.1) tp.le),le_div_iff₀ tp,div_lt_iff₀ tp]
        exact ⟨ht.1, by simpa only [b,Nat.cast_add,Nat.cast_one] using ht.2⟩
      exact congrArg f eq
    have ri : IntegrableOn (fun t => f ⌊t/τ⌋₊) (Ico a b) :=
      (show Integrable (fun _ : ℝ => f k) (volume.restrict (Ico a b)) from
        integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).congr ae.symm
    have eq : (∫ t in Ico a b, f ⌊t/τ⌋₊) = τ * f k := by
      rw [integral_congr_ae ae,setIntegral_const,Real.volume_real_Ico_of_le hab,
        smul_eq_mul,h,add_sub_cancel_left]
    rw [← Ico_union_Ico_eq_Ico ha hab]
    refine ⟨ih.1.union ri,?_⟩
    have disj : Disjoint (Ico (0:ℝ) a) (Ico a b) :=
      Set.disjoint_left.mpr fun _ ht hu => not_lt_of_ge hu.1 ht.2
    rw [setIntegral_union disj measurableSet_Ico ih.1 ri,
      ih.2,eq,Finset.sum_range_succ,mul_add]

theorem euler_grid {τ : ℝ} (tp : 0 < τ) (f : ℕ → ℝ) (k : ℕ) :
    (∫ t in Ico (0:ℝ) ((k:ℝ)*τ), f ⌊t/τ⌋₊) = τ * ∑ j ∈ Finset.range k, f j :=
  (grid_pair tp f k).2

theorem euler_grid_int {τ : ℝ} (tp : 0 < τ) (f : ℕ → ℝ) (k : ℕ) :
    IntegrableOn (fun t => f ⌊t/τ⌋₊) (Ico (0:ℝ) ((k:ℝ)*τ)) :=
  (grid_pair tp f k).1

theorem euler_grid_bound {τ : ℝ} (tp : 0 < τ) (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i)
    {B : ℝ} (b : ∀ k : ℕ, τ * ∑ j ∈ Finset.range k, f j ≤ B) (T : ℝ) :
    IntegrableOn (fun t => f ⌊t/τ⌋₊) (Ico 0 T) ∧ (∫ t in Ico (0:ℝ) T, f ⌊t/τ⌋₊) ≤ B := by
  obtain ⟨k,hk⟩ := exists_nat_gt (T/τ)
  have sub : Ico 0 T ⊆ Ico 0 ((k:ℝ)*τ) := Ico_subset_Ico le_rfl ((div_lt_iff₀ tp).mp hk).le
  obtain ⟨int,eq⟩ := grid_pair tp f k
  exact ⟨int.mono_set sub,(setIntegral_mono_set int (ae_of_all _ fun _ => nn _)
    (ae_of_all _ fun _ h => sub h)).trans (eq.le.trans (b k))⟩

end SpatialRDAttractor.Entry
