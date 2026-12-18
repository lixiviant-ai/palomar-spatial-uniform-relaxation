module

public import SpatialRelaxation.SlowDecay
public import SpatialRelaxation.SlowForce
public import SpatialRelaxation.SlowSystem

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ C lo hi B : ℝ} {k : ℕ}
    {b : NeumannBasis U} {s : Finset b.ι}

theorem band_remainder (band : SharpBand N q d b s ρ k)
    (high : ∀ j ∉ s, ∀ i, ρ+1 ≤ b.μ j*d i)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i) (hb : 0 ≤ B) (cp : 0 < C)
    (M : b.ι → ℝ) (F : b.ι → S → ℝ) (mp : ∀ j, 0 < M j) (fp : ∀ j i, 0 < F j i) :
    ∃ γ L : ℝ, 2*ρ < γ ∧ 0 < L ∧
      ∀ (f : SpatialFlow S n) (y : b.ι → ModePath S) (D ε : ℝ), 0 < ε → ε ≤ 1 →
      f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
      f.HasEnvelope U q ρ k C D ε → (∀ j, PathControl N q d b j (M j) (F j) f (y j)) →
      ∀ᵐ t : ℝ, 0 < t → f.energy U q t - bandSq s y t/2 ≤ L*exp (-γ*t) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨β,γ,bp,bl,gl,gu,gpwr,gprod⟩ := faster_powers band.2.1 n
  have gp : 0 < γ := lt_trans bp (bl.trans gl)
  obtain ⟨A,ap,env⟩ := SpatialFlow.envelope_absorb U q k bl cp
  obtain ⟨K,kp,force⟩ := weighted_band_force b s N q d M F mp fp bp gp gprod ap
  obtain ⟨P,pp,powers⟩ := weighted_powers n gpwr ap
  obtain ⟨J,jp,step⟩ := integrated_gap_uniform op bd conn.nonempty lip hq hl hh hd
    (half_pos gp) b s band.1 (fun j hj i => le_trans (by linarith only [gu]) (high j hj i)) M mp
  refine ⟨γ,exp (γ*(A/β+1))*B+J*P+K,gl,by positivity,?_⟩
  intro f y D ε ep eu h diag he ctl
  obtain ⟨R,reg,ineq⟩ := step B hb f h diag y (fun j => (ctl j).2.mono fun _ v tp => (v tp).1)
  have decay : ∀ᵐ t : ℝ, 0 < t → 0 ≤ f.energy U q t ∧ f.energy U q t ≤ A*exp (-β*t) := by
    filter_upwards [env f ε he,reg.full] with t ht rt tp
    refine ⟨integral_nonneg_of_ae ((reg.nn t (rt tp)).mono fun _ hx =>
      Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)),(ht tp).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ap.le
      (pow_le_one₀ ep.le eu)) (exp_pos _).le
  obtain ⟨pi,pb⟩ := powers _ (h.energy_measurable hq) decay
  obtain ⟨fi,fb⟩ := force f y ctl (decay.mono fun _ ht tp => (ht tp).2)
  exact signed_decay reg hb gp jp ap bp pp kp (h.energy_measurable hq) decay pi pb fi fb ineq

end SpatialRDAttractor.Entry

