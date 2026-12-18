module

public import SpatialRelaxation.MoserIteration

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Only the higher moments need continuous representatives. A constant
majorant can replace the first moment inside each Nash inequality. -/
theorem moser_window {n : ℕ} (hn : 0 < n) {A C D : ℝ}
    (ap : 0 < A) (cp : 0 < C) (dp : 0 < D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (L : ℝ) (Y : ℕ → ℝ → ℝ), 0 ≤ L →
      (∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 → Y 1 t ≤ L) →
      (∀ m : ℕ, 0 < m → AbsolutelyContinuousOnInterval (Y (2*m)) 0 1) →
      (∀ m : ℕ, 0 < m → ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 →
        0 ≤ Y m t ∧ 0 ≤ Y (2*m) t ∧ ∃ G : ℝ, 0 ≤ G ∧
          deriv (Y (2*m)) t ≤ C*m*Y (2*m) t-D*G ∧
          ∀ s : ℝ, 0 < s → s ≤ 1/2 →
            Y (2*m) t ≤ A*(s^2*G+((s^n)⁻¹)^2*(Y m t)^2)) →
      ∀ j : ℕ, 0 < j → Y (2^j) 1 ≤ (B*L)^(2^j : ℕ) := by
  obtain ⟨B,bp,step⟩ := moser_iteration hn ap cp dp
  refine ⟨B,bp,?_⟩
  intro L Y lp base ac law j jp
  let Z := fun m : ℕ => if m = 1 then fun _ : ℝ => L else Y m
  have eq (m : ℕ) : Z (2*m) = Y (2*m) := by
    simp [Z,show 2*m ≠ 1 by omega]
  have same : Z (2^j) = Y (2^j) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    rw [pow_succ',eq]
  rw [← same]
  refine step L Z lp (by simp [Z]) (fun m hm => by rw [eq]; exact ac m hm) ?_ j
  intro m mp
  rw [eq]
  filter_upwards [base,law m mp] with t ht h mem
  obtain ⟨yp,dp',G,gp,v,nash⟩ := h mem
  have le : Y m t ≤ Z m t := by
    by_cases e : m = 1
    · subst m
      simpa [Z] using ht mem
    simp [Z,e]
  refine ⟨yp.trans le,dp',G,gp,v,?_⟩
  intro s sp su
  refine (nash s sp su).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yp le 2)
      (sq_nonneg _))) ap.le)

end SpatialRDAttractor.Entry

