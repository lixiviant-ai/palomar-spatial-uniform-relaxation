module

public import SpatialRelaxation.JordanGlobal

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q : S → ℝ} {lo hi l B γ δ M : ℝ}

/-- Transfer any regular-time estimate from the small entropy regime to all
times of the continuous representative. The entry time is independent of
the transport bound, which is used only to obtain the representative. -/
theorem tensor_rate_transfer (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ)
    (lp : 0 < l) (dp : 0 < δ) (mp : 0 < M) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n,
      f.Admitted U N q lo hi B → f.Margin U N γ → f.DriftBound U →
      (∃ R : Set ℝ, f.EnergyTimes U N q B R ∧
        ∀ a ∈ R, ∀ t ∈ R, a ≤ t → f.energy U q a ≤ δ →
          exp (l*t)*f.energy U q t ≤ M*exp (l*a)) →
      f.HasEnvelope U q (l/2) 0 C D 1 := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨T,tp,enter⟩ := SpatialFlow.uniform_regular_both op bd conn lip hq hl hh hb hg dp
  let L := M*exp (l*(T+1))
  let C := B*exp (l*(T+1))+L
  have pp : 0 < L := by unfold L; positivity
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨D,dd,dist⟩ := jordan_distance (U := U) hq.1 hb cp
  refine ⟨C,D,cp,dd,?_⟩
  rintro f h margin drift ⟨R,reg,rate⟩
  obtain ⟨a,ha,hr,small⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((Measure.measure_Ioo_pos volume).mpr (lt_add_one T)).ne'
    (ae_restrict_of_ae (reg.full.and (enter f h margin)))
  have ar := hr (tp.trans ha.1)
  have ad := (small ha.1.le).2.1.le
  have late : ∀ᵐ t : ℝ, T+1 ≤ t → f.energy U q t ≤ L*(1+t)^(0:ℕ)*exp (-l*t) := by
    filter_upwards [reg.full] with t ht tl
    have at' := ha.2.le.trans tl
    have r := rate a ar t (ht (tp.trans (ha.1.trans_le at'))) at' ad
    rw [pow_zero,mul_one,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
    exact r.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha.2.le lp.le)) mp.le)
  have base : ∀ᵐ t : ℝ, 0 < t → f.energy U q t ≤ B :=
    reg.full.mono fun t ht pos => reg.bound t (ht pos)
  have endpt : ∀ᵐ t : ℝ, 0 < t →
      f.energy U q t ≤ (1:ℝ)^2*C*(1+t)^(2*0:ℕ)*exp (-(2*(l/2))*t) := by
    simpa only [one_pow,one_mul,Nat.mul_zero,
      show 2*(l/2) = l by ring,C] using extend_decay hb pp.le lp.le base late
  refine ⟨h.representative op bd conn hq hh hb drift,?_⟩
  intro v hv t ht z
  have cg : Continuous (fun u : ℝ => (1:ℝ)^2*C*(1+u)^(2*0:ℕ)*exp (-(2*(l/2))*u)) := by fun_prop
  obtain ⟨sl,fin,e⟩ := h.energy_upgrade op bd conn hq hh hb hv le_rfl cg endpt t ht
  have be := (h.energy_upgrade op bd conn hq hh hb hv le_rfl
    (show Continuous (fun _ : ℝ => B) from continuous_const) base t ht).2.2
  exact ⟨sl,fin,e,dist 0 (l/2) t 1 ht one_pos z sl fin be e⟩

end SpatialRDAttractor.Entry
