module

public import SpatialRelaxation.TensorBoundCore
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    {lo hi : ℝ} {A : S → Fin n → Fin n → ℝ}

/-- Superpose the separate species bases. A constant contribution to
every diffusivity avoids zero entries on the other species. -/
theorem Elliptic.frame_of_eigen (h : Elliptic lo hi A)
    (e : S → Fin n → Fin n → ℝ) (v : S → Fin n → ℝ)
    (range_v : ∀ a l, lo ≤ v a l ∧ v a l ≤ hi)
    (orth : ∀ a j k, ∑ l, e a l j * e a l k = if j = k then 1 else 0)
    (spec : ∀ a j k, A a j k = ∑ l, v a l * e a l j * e a l k) :
    ∃ (u : S × Fin n → Fin n → ℝ) (d : S × Fin n → S → ℝ),
      (∀ l i, lo / (2 * (Fintype.card S : ℝ)) ≤ d l i ∧ d l i ≤ hi) ∧
      (∀ j k, ∑ l, u l j * u l k = if j = k then (Fintype.card S : ℝ) else 0) ∧
      ∀ i j k, A i j k = ∑ l, d l i * u l j * u l k := by
  classical
  let m : ℝ := Fintype.card S
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := S)))
  have mp : 0 < m := zero_lt_one.trans_le hm
  let b := lo / (2*m)
  have bp := h.positive
  have half : b ≤ lo / 2 := by
    apply div_le_div_of_nonneg_left bp.le (by norm_num)
    linarith
  let u := fun l : S × Fin n => e l.1 l.2
  let d := fun (l : S × Fin n) (i : S) => b + if l.1 = i then v i l.2 - lo/2 else 0
  have tight (j k) : ∑ l, u l j * u l k = if j = k then m else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [u,orth,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    split <;> simp [m]
  refine ⟨u,d,?_,tight,?_⟩
  · intro l i
    change b ≤ d l i ∧ d l i ≤ hi
    have low := (range_v i l.2).1
    have high := (range_v i l.2).2
    dsimp only [d]
    split <;> constructor <;> linarith
  · intro i j k
    have base : b * m = lo/2 := by unfold b; field_simp
    calc
      A i j k = b * (∑ l, u l j * u l k) +
          ∑ l, (v i l - lo/2) * e i l j * e i l k := by
        rw [spec, tight]
        simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,orth]
        split <;> simp [base]
      _ = ∑ l, d l i * u l j * u l k := by
        simp only [d,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        simp [ite_mul,u,Finset.sum_ite_irrel]

end SpatialRDAttractor.Entry
