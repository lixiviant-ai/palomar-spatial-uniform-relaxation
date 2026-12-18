module

public import SpatialRelaxation.MoserWindow
public import SpatialRelaxation.MoserShift

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

theorem moser_bridge {n : ℕ} (hn : 0 < n) {A C D : ℝ}
    (ap : 0 < A) (cp : 0 < C) (dp : 0 < D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X V : ℕ → ℝ → ℝ) (b : ℕ → ℝ),
    (∀ m T, 0 < T → IntervalIntegrable (V m) volume 0 T) →
    (∀ m, ∀ᵐ t : ℝ, 0 < t → Even m → X m t = primitive (b m) (V m) t) →
    (∀ m t, 0 ≤ X m t) →
    (∀ m : ℕ, 0 < m → ∀ᵐ t : ℝ, 0 < t → ∃ G : ℝ, 0 ≤ G ∧
      V (2*m) t ≤ C*m*X (2*m) t-D*G ∧
      ∀ s : ℝ, 0 < s → s ≤ 1/2 →
        X (2*m) t ≤ A*(s^2*G+((s^n)⁻¹)^2*(X m t)^2)) →
    ∀ᵐ t : ℝ, 1 ≤ t → ∀ L : ℝ, 0 ≤ L →
      (∀ᵐ r : ℝ, r ∈ Ioc (t-1) t → X 1 r ≤ L) →
      ∀ j : ℕ, 0 < j → X (2^j) t ≤ (K*L)^(2^j : ℕ) := by
  obtain ⟨K,kp,step⟩ := moser_window hn ap cp dp
  refine ⟨K,kp,?_⟩
  intro X V b loc eq nn law
  filter_upwards [ae_all_iff.mpr eq] with t et ht L lp base
  let a := t-1
  have ha : 0 ≤ a := sub_nonneg.mpr ht
  have at1 : a+1 = t := sub_add_cancel _ _
  let Y := fun m r => if Even m then primitive (b m) (V m) (a+r) else X m (a+r)
  have idY (m) : ∀ᵐ r : ℝ, r ∈ Ioc (0:ℝ) 1 → Y m r = X m (a+r) := by
    filter_upwards [moser_translate ha (eq m)] with r hr mem
    unfold Y
    split
    · exact (hr mem ‹Even m›).symm
    · rfl
  have first : ∀ᵐ r : ℝ, r ∈ Ioc (0:ℝ) 1 → Y 1 r ≤ L := by
    have w : ∀ᵐ r : ℝ, 0 < r → r ∈ Ioc (t-1) t → X 1 r ≤ L :=
      base.mono fun _ h _ => h
    filter_upwards [idY 1,moser_translate ha w] with r e h mem
    rw [e mem]
    exact h mem ⟨lt_add_of_pos_right _ mem.1,(add_le_add_right mem.2 a).trans_eq at1⟩
  have ac (m : ℕ) (_ : 0 < m) : AbsolutelyContinuousOnInterval (Y (2*m)) 0 1 := by
    simp only [Y,ite_eq_left (even_two_mul m)]
    exact (moser_shift (b := b (2*m)) ha (loc (2*m))).1
  have iter := step L Y lp first ac
  have res : ∀ j : ℕ, 0 < j → Y (2^j) 1 ≤ (K*L)^(2^j : ℕ) := by
    apply iter
    intro m mp
    have hd := (moser_shift (b := b (2*m)) ha (loc (2*m))).2
    filter_upwards [idY m,idY (2*m),hd,moser_translate ha (law m mp)] with r e f d h mem
    have de : deriv (Y (2*m)) r = V (2*m) (a+r) := by
      simp only [Y,ite_eq_left (even_two_mul m)]
      exact (d mem).deriv
    rw [de,e mem,f mem]
    exact ⟨nn _ _,nn _ _,h mem⟩
  intro j jp
  have ev : Even (2^j : ℕ) := even_two.pow_of_ne_zero jp.ne'
  have e := res j jp
  simp only [Y,ite_eq_left ev,at1] at e
  exact (et _ (by linarith) ev).trans_le e

end SpatialRDAttractor.Entry
