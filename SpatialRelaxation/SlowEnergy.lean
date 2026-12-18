module

public import SpatialRelaxation.JordanGlobal
public import SpatialRelaxation.SlowGap

@[expose] public section

open MeasureTheory Filter Set Real
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {f : SpatialFlow S n} {q : S → ℝ} {ρ C D ε : ℝ} {k : ℕ}

/-- Return from a continuous representative to the original measurable
field on a simultaneous set of full measure for all species. -/
theorem HasEnvelope.ae_energy (h : f.HasEnvelope U q ρ k C D ε) :
    ∀ᵐ t : ℝ, 0 < t → f.energy U q t ≤ ε^2*C*(1+t)^(2*k)*exp (-(2*ρ)*t) := by
  obtain ⟨v,hv⟩ := h.1
  filter_upwards [ae_all_iff.mpr (fun i => (hv i).2.2)] with t ht tp
  refine le_trans (le_of_eq ?_) (h.2 v hv t tp.le).2.2.1
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => ht i tp)] with x hx
  exact congrArg (entropy q) (funext fun i => (hx i).symm)

/-- The polynomial in the squared envelope is absorbed uniformly
at any smaller exponential rate, keeping the original quadratic scale. -/
theorem envelope_absorb (U : Set (Fin n → ℝ)) (q : S → ℝ) (k : ℕ)
    {β ρ C : ℝ} (gap : β < 2*ρ) (cp : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : SpatialFlow S n) (ε : ℝ) {D : ℝ},
      f.HasEnvelope U q ρ k C D ε → ∀ᵐ t : ℝ, 0 < t → f.energy U q t ≤ ε^2*K*exp (-β*t) := by
  obtain ⟨A,ap,b⟩ := poly_absorb gap (2*k)
  refine ⟨C*A,mul_pos cp ap,?_⟩
  intro f ε D h
  filter_upwards [h.ae_energy] with t ht tp
  refine (ht tp).trans ?_
  rw [mul_assoc (ε^2*C),← mul_assoc (ε^2) C A,mul_assoc (ε^2*C) A]
  exact mul_le_mul_of_nonneg_left (b t tp.le) (by positivity)

end SpatialRDAttractor.Entry.SpatialFlow
