module

public import SpatialRelaxation.EulerGrid

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

theorem euler_grid_full {τ T : ℝ} (tp : 0 < τ) (ht : 0 ≤ T) (f : ℕ → ℝ)
    (stop : ∀ j : ℕ, T-τ ≤ j*τ → f j = 0) :
    (∫ t in Ico (0:ℝ) T, f ⌊t/τ⌋₊) = τ * ∑ j ∈ Finset.range ⌊T/τ⌋₊, f j := by
  let m := ⌊T/τ⌋₊
  let a := (m:ℝ)*τ
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) tp.le
  have hb : a ≤ T := (le_div_iff₀ tp).mp (Nat.floor_le (div_nonneg ht tp.le))
  have hc : T-τ ≤ a := by
    have h : T < ((m:ℝ)+1)*τ := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one _)
    unfold a
    linarith
  have z : (fun t : ℝ => f ⌊t/τ⌋₊) =ᵐ[volume.restrict (Ico a T)] fun _ => (0:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t h
    have l : m ≤ ⌊t/τ⌋₊ := Nat.le_floor ((le_div_iff₀ tp).mpr h.1)
    exact stop _ (hc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) tp.le))
  have it : IntegrableOn (fun t : ℝ => f ⌊t/τ⌋₊) (Ico a T) :=
    (integrable_zero _ _ _).congr z.symm
  rw [← Ico_union_Ico_eq_Ico ha hb,setIntegral_union
    (show Disjoint (Ico 0 a) (Ico a T) from Set.disjoint_left.mpr
      fun _ h k => not_lt_of_ge k.1 h.2) measurableSet_Ico (euler_grid_int tp f m) it,
      integral_congr_ae z,integral_zero,add_zero]
  exact euler_grid tp f m

theorem euler_telescope {τ : ℝ} (tp : 0 < τ) (P : ℕ → ℕ → ℝ) (W D : ℕ → ℝ)
    (m : ℕ) (pe : P m m = 0) (we : W m = 0) :
    |P 0 0 + τ*W 0 + τ * ∑ j ∈ Finset.range m,
      ((P (j+1) (j+1)-P j (j+1))/τ + W (j+1)-D j)| ≤
    ∑ j ∈ Finset.range m, |P j (j+1)-P j j+τ*D j-τ*W j| := by
  let F := fun j => P j j + τ*W j
  let G := fun j => (P (j+1) (j+1)-P j (j+1))/τ + W (j+1)-D j
  let r := fun j => P j (j+1)-P j j+τ*D j-τ*W j
  have h (j) : r j = F (j+1)-F j-τ*G j := by
    unfold r F G
    field_simp
    ring
  have eq : (∑ j ∈ Finset.range m, r j) = -(P 0 0 + τ*W 0 + τ * ∑ j ∈ Finset.range m, G j) := by
    simp_rw [h]
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub,← Finset.mul_sum]
    unfold F
    rw [pe,we]
    ring
  refine le_trans ?_ (Finset.abs_sum_le_sum_abs r (Finset.range m))
  rw [eq,abs_neg]

theorem euler_grid_balance {τ T B C : ℝ} (tp : 0 < τ) (ht : 0 ≤ T) (bp : 0 ≤ B)
    (P : ℕ → ℕ → ℝ) (W D : ℕ → ℝ)
    (stop : ∀ j : ℕ, T-τ ≤ j*τ → (∀ k, P j k = 0) ∧ W j = 0 ∧ D j = 0)
    (bd : ∀ m : ℕ, (∑ j ∈ Finset.range m, |P j (j+1)-P j j+τ*D j-τ*W j|) ≤
        C + m*(B*τ^2)) :
    let S := fun j => (P (j+1) (j+1)-P j (j+1))/τ
    |P 0 0 + τ*W 0 + (∫ t in Ico (0:ℝ) T, S ⌊t/τ⌋₊) +
      (∫ t in Ico (0:ℝ) T, W (⌊t/τ⌋₊+1)) -
      (∫ t in Ico (0:ℝ) T, D ⌊t/τ⌋₊)| ≤ C + T*B*τ := by
  intro S
  let m := ⌊T/τ⌋₊
  have h : T < ((m:ℝ)+1)*τ := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one _)
  have hm := stop m (by linarith)
  have nxt (j : ℕ) (a : T-τ ≤ j*τ) := stop (j+1) (by push_cast; linarith)
  have ss (j : ℕ) (a : T-τ ≤ j*τ) : S j = 0 := by
    unfold S
    rw [(nxt j a).1,(stop j a).1,sub_zero,zero_div]
  rw [euler_grid_full tp ht S ss,euler_grid_full tp ht (fun j => W (j+1))
    (fun j a => (nxt j a).2.1),euler_grid_full tp ht D (fun j a => (stop j a).2.2)]
  have hb := (euler_telescope tp P W D m (hm.1 m) hm.2.1).trans (bd m)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_sub,mul_add,← add_sub_assoc,
    ← add_assoc] at hb
  refine hb.trans (add_le_add le_rfl ?_)
  have le : (m:ℝ)*τ ≤ T := (le_div_iff₀ tp).mp (Nat.floor_le (div_nonneg ht tp.le))
  exact (show (m:ℝ)*(B*τ^2) = (m:ℝ)*τ*B*τ by ring).le.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le bp) tp.le)

end SpatialRDAttractor.Entry
