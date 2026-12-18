module

public import SpatialRelaxation.ProfileTransfer
public import SpatialRelaxation.ProfilePairTest

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q : S → ℝ} {ρ C lo hi B γ R α : ℝ} {k : ℕ}
    {b : NeumannBasis U} {s : Finset b.ι}

theorem profile_all (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (rp : 0 < ρ) (ag : ρ < α) (gg : 2*ρ < γ) (cp : 0 < C) (pr : 0 < R)
    (s : Finset b.ι) (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) (k : ℕ) (lo : ℝ) :
    ∃ β σ T P A : ℝ, 0 < β ∧ β < ρ ∧ ρ < σ ∧ σ < α ∧ 2*ρ < β+σ ∧
    0 < T ∧ 0 < P ∧ 0 < A ∧ ∀ (f : SpatialFlow S n) (y : b.ι → ModePath S) (D ε : ℝ),
    0 < ε → ε ≤ 1 → f.Admitted U N q lo hi B → f.HasEnvelope U q ρ k C D ε →
    (∀ j, ∀ t, 0 ≤ t → j = b.zero → N.meanMode q ((y j).value t)) →
    (∀ᵐ t : ℝ, 0 < t →
      (∀ j ∈ s, CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) ∧
      f.energy U q t - bandSq s y t/2 ≤ R*exp (-γ*t)) →
    ∀ v, f.Represents U v → ∀ t : ℝ, T ≤ t →
      let u := fun x i => v i t x
      (∀ j ∈ s, ∀ i, |(y j).value t i| ≤ M j*(A*exp (-β*t))) ∧
      profileError U q u (b.synthesis s (fun j => (y j).value t)) ≤ P*exp (-σ*t) ∧
      |(∫ x, entropy q (u x) ∂domainMeasure U) - bandSq s y t/2| ≤ P*exp (-σ*t)^2 := by
  obtain ⟨β,σ,bp,br,rs,sa,sg,sb,prod⟩ := profile_exponents rp ag gg
  obtain ⟨A,ap,env⟩ := SpatialFlow.envelope_absorb U q k
    (show 2*β < 2*ρ by linarith) cp
  obtain ⟨J,K,jp,kp,test⟩ := profile_test_pair op bd conn.nonempty lip N hq.1 s M mp
  obtain ⟨T,P,tp,pp,rate⟩ := profile_rate bp (br.trans rs) sg sb jp kp ap pr
  refine ⟨β,σ,T,P,1+√A,bp,br,rs,sa,prod,tp,pp,by positivity,?_⟩
  intro f y D ε ep eu h he mean control v hv t late u
  have pos := tp.trans_le late
  let H := fun r => (1+√A)*exp (-β*r)
  have ch : Continuous H := by unfold H; fun_prop
  have ph (r) : 0 ≤ H r := by unfold H; positivity
  have bound : ∀ᵐ r : ℝ, 0 < r → f.energy U q r ≤ H r ^ 2 := by
    filter_upwards [env f ε he] with r hr pr
    refine (hr pr).trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ap.le
      (pow_le_one₀ ep.le eu)) (exp_pos _).le).trans ?_)
    unfold H
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    rw [mul_assoc (2 : ℝ) β r]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_sqrt ap.le,sqrt_nonneg A]) (exp_pos _).le
  obtain ⟨size,cost⟩ := profile_transfer op bd conn.nonempty lip hv y mp mean
    (control.mono fun _ hr pr => (hr pr).1) ch ph bound t pos.le
  let g := fun r => bandSq s y (max 0 r)/2 + R*exp (-γ*r)
  have cg : Continuous g :=
    ((band_clamped s y).div_const 2).add (by fun_prop)
  have tail : ∀ᵐ r : ℝ, 0 < r → f.energy U q r ≤ g r := by
    filter_upwards [control] with r hr pr
    unfold g
    rw [max_eq_right pr.le,add_comm]
    exact sub_le_iff_le_add.mp (hr pr).2
  obtain ⟨sl,ie,upper⟩ := h.energy_upgrade op bd conn hq hh hb hv (le_refl (0 : ℝ)) cg tail t pos.le
  unfold g at upper
  rw [max_eq_right pos.le,add_comm] at upper
  obtain ⟨_,ah,jh,finish⟩ := rate t late
  have est := test u (fun j => (y j).value t) _ (H t) sl.2.1 sl.2.2 ie
    (fun _ => mean _ _ pos.le rfl) size cost (exp_pos _).le ah jh
  refine ⟨size,?_⟩
  exact finish _ _ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
    est (sub_le_iff_le_add.mpr upper)

end SpatialRDAttractor.Entry

