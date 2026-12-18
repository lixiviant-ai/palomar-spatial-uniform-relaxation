module

public import SpatialRelaxation.MoserSmoothing
public import SpatialRelaxation.JordanGlobal

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo hi R C D ε ρ : ℝ} {k : ℕ}

theorem SpatialFlow.HasEnvelope.local_mass {f : SpatialFlow S n}
    (h : f.HasEnvelope U q ρ k C D ε) (dp : 0 < D) (ep : 0 < ε) (rp : 0 < ρ) :
    ∀ᵐ r : ℝ, 0 < r → ∀ t : ℝ, r ∈ Ioc (t-1) t →
      powerMass U q (f.u r) 1 ≤ D*exp ρ*(ε*((1+t)^k*exp (-ρ*t))) := by
  obtain ⟨v,hv⟩ := h.1
  filter_upwards [ae_all_iff.mpr fun i => (hv i).2.2] with r eq hr t mem
  have cmp := (h.2 v hv r hr.le).2.2.2
  refine le_trans (b := ∑ i, ∫ x, |v i r x-q i| ∂domainMeasure U) ?_ (cmp.trans ?_)
  · apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [eq i hr] with x hx
    simp only [pow_one,hx]
  · have he : exp (-ρ*r) ≤ exp ρ * exp (-ρ*t) := by
      rw [← exp_add,exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left mem.1.le rp.le]
    have hp : (1+r)^k ≤ (1+t)^k :=
      pow_le_pow_left₀ (by positivity) (by linarith [mem.2]) _
    calc
      _ ≤ D*(ε*((1+t)^k*(exp ρ*exp (-ρ*t)))) := by
        have := hr.trans_le mem.2
        gcongr
      _ = _ := by ring

theorem moser_envelope [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (rp : 0 < R)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i)
    (dp : 0 < D) (ep : 0 < ε) (ρp : 0 < ρ) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (B : ℝ), 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
    (∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂domainMeasure U, ‖f.u t x‖ ≤ R) →
    f.HasEnvelope U q ρ k C D ε →
    ∀ᵐ t : ℝ, 1 ≤ t → ∀ j : ℕ,
      powerMass U q (f.u t) (2^j) ≤ (M*(ε*((1+t)^k*exp (-ρ*t))))^(2^j : ℕ) := by
  obtain ⟨K,kp,sm⟩ := moser_smoothing hn op bd ne lip hq rp hl hh hd
  have kp' := zero_lt_one.trans_le kp
  refine ⟨K*(D*exp ρ),by positivity,?_⟩
  intro B hb f h z a ub env
  have mass := env.local_mass dp ep ρp
  filter_upwards [sm B hb f h z a ub,mass] with t e m ht j
  have tp := zero_lt_one.trans_le ht
  let L := D*exp ρ*(ε*((1+t)^k*exp (-ρ*t)))
  have lp : 0 ≤ L := by unfold L; positivity
  rw [mul_assoc K]
  by_cases jp : 0 < j
  · refine e ht L lp ?_ j jp
    filter_upwards [mass] with r hr mem
    exact hr (lt_of_le_of_lt (sub_nonneg.mpr ht) mem.1) t mem
  · have jz := Nat.eq_zero_of_not_pos jp
    rw [jz,pow_zero,pow_one]
    exact (m tp t ⟨by linarith,le_rfl⟩).trans (le_mul_of_one_le_left lp kp)

end SpatialRDAttractor.Entry
