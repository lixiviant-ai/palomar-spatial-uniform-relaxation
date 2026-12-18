module

public import SpatialRelaxation.EulerTelescope
public import SpatialRelaxation.EulerCutJet

@[expose] public section
open Set
namespace SpatialRDAttractor.Entry

noncomputable def nodeBlend (m : ℕ) (r : ℕ → ℝ → ℝ) (b : ℕ → ℝ) (t : ℝ) :=
  b 0 + ∑ j ∈ Finset.range m, r j t * (b (j+1)-b j)

variable {τ : ℝ} {r : ℕ → ℝ → ℝ}

theorem nodeBlend_end (tp : 0 < τ)
    (hi : ∀ (j : ℕ) t, ((j:ℝ)+1)*τ ≤ t → r j t = 1)
    (b : ℕ → ℝ) (m : ℕ) {t : ℝ} (ht : m*τ ≤ t) : nodeBlend m r b t = b m := by
  have e (j : ℕ) (hj : j ∈ Finset.range m) :
      r j t * (b (j+1)-b j) = b (j+1)-b j := by
    have l : ((j:ℝ)+1) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj : j+1 ≤ m)
    rw [hi j t ((mul_le_mul_of_nonneg_right l tp.le).trans ht),one_mul]
  unfold nodeBlend
  rw [Finset.sum_congr rfl e,Finset.sum_range_sub]
  ring

theorem nodeBlend_bound (tp : 0 < τ)
    (lo : ∀ (j : ℕ) t, t ≤ (j:ℝ)*τ → r j t = 0)
    (hi : ∀ (j : ℕ) t, ((j:ℝ)+1)*τ ≤ t → r j t = 1)
    (hr : ∀ (j : ℕ) t, r j t ∈ Icc (0:ℝ) 1)
    {b : ℕ → ℝ} {B : ℝ} (bb : ∀ j, |b j| ≤ B) (m : ℕ) (t : ℝ) :
    |nodeBlend m r b t| ≤ B := by
  induction m with
  | zero => simpa [nodeBlend] using bb 0
  | succ m ih =>
    have eq : nodeBlend (m+1) r b t =
        nodeBlend m r b t + r m t * (b (m+1)-b m) := by
      rw [nodeBlend,nodeBlend,Finset.sum_range_succ,add_assoc]
    rw [eq]
    rcases le_total t (m*τ) with h|h
    · simpa [lo m t h] using ih
    rw [nodeBlend_end tp hi b m h,show b m + r m t * (b (m+1)-b m) =
      (1-r m t)*b m+r m t*b (m+1) by ring]
    refine (abs_add_le _ _).trans ?_
    obtain ⟨l,u⟩ := hr m t
    rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg (sub_nonneg.mpr u)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (bb m) (sub_nonneg.mpr u))
      (mul_le_mul_of_nonneg_left (bb (m+1)) l)).trans_eq (by ring)

theorem nodeBlend_deriv (sm : ∀ j, ContDiff ℝ 1 (r j))
    (b : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (nodeBlend m r b)
      (∑ j ∈ Finset.range m, deriv (r j) t * (b (j+1)-b j)) t := by
  unfold nodeBlend
  exact (HasDerivAt.fun_sum (u := Finset.range m) (fun j _ =>
    (((sm j).differentiable one_ne_zero t).hasDerivAt.mul_const
      (b (j+1)-b j)))).const_add (b 0)

end SpatialRDAttractor.Entry
