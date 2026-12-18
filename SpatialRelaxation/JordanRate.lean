module

public import SpatialRelaxation.JordanGlobal

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi B γ ρ δ L : ℝ} {k : ℕ}

theorem SharpGrid.uniform (g : SharpGrid U N q d lo hi ρ k δ L)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (rp : 0 < ρ) (dp : 0 < δ) (du : δ ≤ 1)
    (lp : 0 < L) (hb : 0 ≤ B) (hg : 0 < γ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) → f.Margin U N γ →
      f.HasEnvelope U q ρ k C D 1 := by
  obtain ⟨T,tp,tail⟩ := SpatialFlow.uniform_regular op bd conn lip hq hl hh hb hg δ dp
  let C := B*exp (2*ρ*(T+1)) + (1:ℝ)^2*L*exp (2*ρ*(T+2))
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨D,dp',transfer⟩ := envelope_transfer (lo := lo) op bd conn hq hh hb cp ρ k
  refine ⟨C,D,cp,dp',?_⟩
  intro f h zero diag mar
  refine transfer f 1 one_pos h zero ?_
  have late := g.tail rp lp hb h zero diag tp one_pos le_rfl
    ((tail f h mar).mono fun _ z ht => ⟨(z ht.le).le,by simpa using (z ht.le).le.trans du⟩)
  obtain ⟨R,reg⟩ := h.energyTimes op bd conn.nonempty hq hh hb
  have base := reg.full.mono fun t ht pos => reg.bound t (ht pos)
  simpa only [one_pow,one_mul,C] using extend_decay hb (by positivity) (by positivity) base late

theorem SharpGrid.small (g : SharpGrid U N q d lo hi ρ k δ L)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) (hh : 0 < hi) (rp : 0 < ρ) (lp : 0 < L) (hb : 0 ≤ B) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε^2 ≤ δ →
      (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ ε^2 →
      f.HasEnvelope U q ρ k C D ε := by
  let C := exp (2*ρ*(0+1)) + L*exp (2*ρ*(0+2))
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨D,dp,transfer⟩ := envelope_transfer (lo := lo) op bd conn hq hh hb cp ρ k
  refine ⟨C,D,cp,dp,?_⟩
  intro f h zero diag ε ep eu es init
  refine transfer f ε ep h zero ?_
  obtain ⟨R,reg⟩ := h.energyTimes op bd conn.nonempty hq hh hb
  have base : ∀ᵐ t : ℝ, 0 < t → f.energy U q t ≤ ε^2 := by
    filter_upwards [h.trace_bounds op bd conn.nonempty hq hh reg 0 (mem_insert _ _)] with t ht pos
    exact (ht pos).2.trans (by simpa [SpatialFlow.traceEnergy] using init)
  have late := g.tail rp lp hb h zero diag (le_refl 0) ep eu
    (base.mono fun _ z ht => ⟨(z ht).trans es,z ht⟩)
  filter_upwards [extend_decay (sq_nonneg ε) (by positivity) (by positivity) base late] with t ht pos
  exact (ht pos).trans_eq (by unfold C; ring)

end SpatialRDAttractor.Entry

