module

public import SpatialRelaxation.ProfileTest
public import SpatialRelaxation.ProfileRate
public import SpatialRelaxation.SlowFamily

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q : S → ℝ} {ρ C lo hi B γ R α : ℝ} {k : ℕ}
    {b : NeumannBasis U} {s : Finset b.ι}

theorem profile_exponents (rp : 0 < ρ) (ag : ρ < α) (gg : 2*ρ < γ) :
    ∃ β σ : ℝ, 0 < β ∧ β < ρ ∧ ρ < σ ∧ σ < α ∧ 2*σ < γ ∧
      2*σ < 3*β ∧ 2*ρ < β+σ := by
  obtain ⟨δ,dp,du⟩ := exists_between (show 0 < min (ρ/7) (min ((α-ρ)/2) ((γ-2*ρ)/4))
    from lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  rw [lt_min_iff,lt_min_iff] at du
  exact ⟨ρ-δ,ρ+2*δ,by split_ands <;> linarith [du.1,du.2.1,du.2.2]⟩

theorem profile_regular (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (rp : 0 < ρ) (ag : ρ < α) (gg : 2*ρ < γ) (cp : 0 < C) (pr : 0 < R)
    (s : Finset b.ι) (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) (k : ℕ) (lo : ℝ) :
    ∃ β σ T P : ℝ, 0 < β ∧ β < ρ ∧ ρ < σ ∧ σ < α ∧ 2*ρ < β+σ ∧
    0 < T ∧ 0 < P ∧ ∀ (f : SpatialFlow S n) (y : b.ι → ModePath S) (D ε : ℝ),
    0 < ε → ε ≤ 1 → f.Admitted U N q lo hi B → f.HasEnvelope U q ρ k C D ε →
    (∀ j, ∀ t, 0 ≤ t → j = b.zero → N.meanMode q ((y j).value t)) →
    (∀ᵐ t : ℝ, 0 < t →
      (∀ j ∈ s, CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) ∧
      f.energy U q t - bandSq s y t/2 ≤ R*exp (-γ*t)) →
    ∀ᵐ t : ℝ, T ≤ t →
      profileError U q (f.u t) (b.synthesis s (fun j => (y j).value t)) ≤ P*exp (-σ*t) ∧
      |f.energy U q t - bandSq s y t/2| ≤ P*exp (-σ*t)^2 := by
  obtain ⟨β,σ,bp,br,rs,sa,sg,sb,prod⟩ := profile_exponents rp ag gg
  obtain ⟨A,ap,env⟩ := SpatialFlow.envelope_absorb U q k
    (show 2*β < 2*ρ by linarith) cp
  obtain ⟨J,K,jp,kp,test⟩ := profile_test op bd ne lip N hq.1 s M mp
  obtain ⟨T,P,tp,pp,rate⟩ := profile_rate bp (br.trans rs) sg sb jp kp ap pr
  refine ⟨β,σ,T,P,bp,br,rs,sa,prod,tp,pp,?_⟩
  intro f y D ε ep eu h he mean control
  obtain ⟨W,reg⟩ := h.energyTimes op bd ne hq hh hb
  obtain ⟨v,hv⟩ := he.1
  filter_upwards [env f ε he,reg.full,control,
    ae_all_iff.mpr (fun i => (hv i).2.2)] with t ht rt ct vt late
  have pos := tp.trans_le late
  obtain ⟨small,ah,jh,finish⟩ := rate t late
  have en := (ht pos).trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ap.le
    (pow_le_one₀ ep.le eu)) (exp_pos _).le).trans small)
  have iu (i) : Integrable (fun x => f.u t x i) (domainMeasure U) :=
    (L1.integrable_coeFn (v i t)).congr (vt i pos)
  have est := test (f.u t) (fun j => (y j).value t) _ _ (reg.nn _ (rt pos)) iu
    (reg.fin _ (rt pos)) (fun _ => mean _ t pos.le rfl) (ct pos).1 en (exp_pos _).le ah jh
  exact finish _ _ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
    est (ct pos).2

end SpatialRDAttractor.Entry

