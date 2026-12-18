module

public import SpatialRelaxation.SelectorOrbit
public import SpatialRelaxation.TensorDistance

@[expose] public section

open MeasureTheory Set Real
open SpatialBarrier.Entry (joint deviation sampleTotal)
open SpatialBarrier.Network (mean)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : Network S E} {q : S → ℝ}
    {lo hi B : ℝ}

/-- Integrating over independent slots charges one copy of the deviation per
slot. The same constant works for every interval and every admitted flow. -/
theorem tensor_joint (Y : Type*) [Fintype Y] (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hl : 0 < lo) (hq : N.Balanced q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B : ℝ} {f : SpatialFlow S n} {D : Set ℝ} {a b : ℝ},
      f.Admitted U N q lo hi B → f.EnergyTimes U N q B D → 0 ≤ a → a ≤ b →
      (∀ᵐ y ∂(volume.restrict (Ioc a b)).prod (domainMeasure U), ∀ i, 0 < f.u y.1 y.2 i) →
      let ν := Measure.pi (fun _ : Y => domainMeasure U)
      let m := (volume.restrict (Ioc a b)).prod ν
      let J := fun z : ℝ × (Y → Fin n → ℝ) =>
        joint N.selector q (mean (domainMeasure U) f.u z.1) (f.u z.1 ∘ z.2)
      Integrable J m ∧ (∫ z, J z ∂m) ≤ K * (f.loss U N q a b).toReal := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨C,cp,dist⟩ := tensor_distance (N := N) (q := q) (hi := hi) op bd conn lip hl
  refine ⟨(Fintype.card Y : ℝ)*(1+C),by positivity,?_⟩
  intro B f D a b h r ha ab pos ν m J
  obtain ⟨idiss,dd⟩ := tensor_dissipation_loss h r hq ha ab pos
  obtain ⟨ivar,dv⟩ := dist h r ha ab
  let τ := volume.restrict (Ioc a b)
  let F := fun z : ℝ × (Fin n → ℝ) =>
    deviation N.selector q (mean (domainMeasure U) f.u z.1) (f.u z.1 z.2)
  have fi : Integrable F (τ.prod (domainMeasure U)) := idiss.add ivar
  obtain ⟨ij,eq⟩ := sampleTotal (fun i : Y => fun x : Y → Fin n → ℝ => x i)
    (fun i => measurePreserving_eval (fun _ : Y => domainMeasure U) i) F fi
  refine ⟨ij,le_trans (le_of_eq eq) ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq (integral_add idiss ivar)) ?_
  rw [add_mul,one_mul]
  exact add_le_add dd dv

end SpatialRDAttractor.Entry
