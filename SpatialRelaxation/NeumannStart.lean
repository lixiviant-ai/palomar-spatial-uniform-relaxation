module

public import SpatialRelaxation.NeumannInitialRate

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi r l : ℝ}

theorem bootstrap_start [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi)
    (hd : ∀ i, lo ≤ d i) (lp : 0 < l) (lr : l < r) (b : NeumannBasis U)
    (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) :
    ∃ δ K k : ℝ, 0 < δ ∧ 0 < K ∧ 0 < k ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
    ∀ y : b.ι → ModePath S, (∀ j, ∀ᵐ t : ℝ, 0 < t → CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) →
    ∀ᵐ a : ℝ, 0 < a → f.energy U q a ≤ δ →
      let H := fun m : ℕ => f.energy U q (a+m)
      (∀ m : ℕ, H m ≤ H 0 * exp (-k*m)) ∧ Bootstrap.Decays H k 0 ∧
      (∀ m, 0 ≤ H m) ∧ Antitone H ∧
      ∀ (m : ℕ) (Y : ℝ), (∀ v ∈ Ioc (a+m) (a+m+1), (∑ j ∈ s, ∑ i, (y j).value v i^2) ≤ Y^2) →
        H (m+1) ≤ exp (-2*l)*H m + K*Y^2 := by
  obtain ⟨δ,K,dp,_,kp,law⟩ := entropy_grid op bd conn.nonempty lip hq hl hh hd lp lr b s hz high M mp
  obtain ⟨ε,k,ep,pp,rate⟩ := initial_entropy_rate hn op bd conn lip hq hl hh hd
  refine ⟨min δ ε,K,k,lt_min dp ep,kp,pp,?_⟩
  intro B hb f h ha y ctl
  obtain ⟨R,reg,est⟩ := rate B hb f h ha
  filter_upwards [regular_grid reg.full,law B hb f h ha y ctl] with a grid step ap small
  have ar : a ∈ R := by simpa using grid ap 0
  have tv : f.traceEnergy U q a = f.energy U q a := ite_eq_right ap.ne'
  have base := step ap (le_min_iff.mp small).1
  let H := fun m : ℕ => f.energy U q (a+m)
  have decay (m : ℕ) : H m ≤ H 0 * exp (-k*m) := by
    have w := est a (mem_insert_of_mem _ ar) _ (grid ap m) (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (tv.le.trans (le_min_iff.mp small).2)
    rw [tv] at w
    apply le_of_mul_le_mul_left _ (exp_pos (k*(a+m)))
    rw [show H 0 = f.energy U q a by simp [H]]
    calc
      _ ≤ exp (k*a)*f.energy U q a := w
      _ = _ := by
        rw [mul_comm (f.energy U q a) (exp _),← mul_assoc,← exp_add]
        ring_nf
  exact ⟨decay,⟨H 0,base.1 0,fun m => by simpa only [pow_zero,mul_one] using decay m⟩,base⟩

end SpatialRDAttractor.Entry

