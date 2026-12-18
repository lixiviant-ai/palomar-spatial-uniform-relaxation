module

public import SpatialRelaxation.JordanSingle

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ C lo hi l r : ℝ} {k : ℕ}

theorem system_grid [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i)
    (rp : 0 < ρ) (gap : ρ < l) (lr : l < r)
    (b : NeumannBasis U) (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    (cp : 0 < C) (flow : ∀ j ∈ s, ∀ t : ℝ, 0 ≤ t → ∀ x : N.modeSpace q (b.μ j),
      ‖jordanFlow (N.modeEnd q d (b.μ j)) t x‖ ≤ C*((1+t)^k*exp (-ρ*t))*‖x‖)
    (M : b.ι → ℝ) (F : b.ι → S → ℝ) (mp : ∀ j, 0 < M j) (fp : ∀ j i, 0 < F j i) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
    ∀ y : b.ι → ModePath S, (∀ j, PathControl N q d b j (M j) (F j) f (y j)) →
    ∀ᵐ a : ℝ, 0 < a → f.energy U q a ≤ δ →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → f.energy U q a ≤ ε^2 →
    ∀ m : ℕ, f.energy U q (a+m) ≤ ε^2*(L*(1+m:ℝ)^(2*k)*exp (-(2*ρ)*m)) ∧
      ∀ t ∈ Ioc (a+m) (a+m+1), bandSq s y t ≤ (ε*(L*(1+m:ℝ)^k*exp (-ρ*m)))^2 := by
  obtain ⟨δ,K,β,dp,kp,bp,start⟩ := bootstrap_start hn op bd conn lip hq hl hh hd
    (rp.trans gap) lr b s hz high M mp
  choose D _pos disc using fun j : s =>
    single_grid b j rp.le cp (mp j) (fp j) (flow j j.property)
  obtain ⟨L,lp,env⟩ := band_envelope (S := S) s D k gap kp bp
  refine ⟨δ,L,dp,lp,?_⟩
  intro B hb f h ha y ctl
  have init := start B hb f h ha y (fun j => (ctl j).2.mono fun _ z tp => (z tp).1)
  filter_upwards [init,ae_all_iff.mpr (fun j : s => disc j f (y j) (ctl j))]
    with a ia da ap small ε ep eu hε
  let H := fun m : ℕ => f.energy U q (a+m)
  have h0 : H 0 ≤ ε^2 := by simpa [H] using hε
  obtain ⟨first,_,hp,_,step⟩ := ia ap small
  exact env y a ε H ep h0 hp first step (fun j => da j ap ε ep eu h0 hp)

end SpatialRDAttractor.Entry

