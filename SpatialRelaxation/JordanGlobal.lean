module

public import SpatialRelaxation.JordanTail
public import SpatialRelaxation.JordanUpgrade
public import SpatialRelaxation.JordanDistance

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi B C ρ : ℝ} {k : ℕ}

/-- Simultaneous sharp estimates for every continuous representative,
including the trace. The scale is one for the full family. -/
def SpatialFlow.HasEnvelope (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (ρ : ℝ) (k : ℕ) (C D ε : ℝ) : Prop :=
  (∃ v, f.Represents U v) ∧ ∀ v, f.Represents U v → ∀ t : ℝ, 0 ≤ t →
    let z := fun x i => v i t x
    SpatialFlow.Slice U z ∧ Integrable (fun x => entropy q (z x)) (domainMeasure U) ∧
    (∫ x, entropy q (z x) ∂domainMeasure U) ≤ ε^2*C*(1+t)^(2*k)*exp (-(2*ρ)*t) ∧
    (∑ i, ∫ x, |z x i-q i| ∂domainMeasure U) ≤ D*(ε*((1+t)^k*exp (-ρ*t)))

theorem envelope_transfer (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B) (cp : 0 < C) (ρ : ℝ) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : SpatialFlow S n) (ε : ℝ), 0 < ε →
    f.Admitted U N q lo hi B → f.b = 0 →
    (∀ᵐ t : ℝ, 0 < t → f.energy U q t ≤ ε^2*C*(1+t)^(2*k)*exp (-(2*ρ)*t)) →
    f.HasEnvelope U q ρ k C D ε := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨D,dp,dist⟩ := jordan_distance (U := U) hq.1 hb cp
  refine ⟨D,dp,?_⟩
  intro f ε ep h zero tail
  have drift : f.DriftBound U := by
    unfold SpatialFlow.DriftBound
    rw [zero]
    exact ⟨measurable_const,fun _ _ => ⟨0,ae_of_all _ fun _ => (norm_zero).le⟩⟩
  refine ⟨h.representative op bd conn hq hh hb drift,?_⟩
  intro v hv t ht z
  have cg : Continuous (fun u : ℝ => ε^2*C*(1+u)^(2*k)*exp (-(2*ρ)*u)) := by fun_prop
  obtain ⟨sl,fin,e⟩ := h.energy_upgrade op bd conn hq hh hb hv le_rfl cg tail t ht
  obtain ⟨R,reg⟩ := h.energyTimes op bd conn.nonempty hq hh hb
  have base : ∀ᵐ u : ℝ, 0 < u → f.energy U q u ≤ B :=
    reg.full.mono fun u hu up => reg.bound u (hu up)
  have be := (h.energy_upgrade op bd conn hq hh hb hv le_rfl
    (show Continuous (fun _ : ℝ => B) from continuous_const) base t ht).2.2
  exact ⟨sl,fin,e,dist k ρ t ε ht ep z sl fin be e⟩

end SpatialRDAttractor.Entry

