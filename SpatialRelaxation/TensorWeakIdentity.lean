module

public import SpatialRelaxation.TensorForcingWeak
public import SpatialRelaxation.TensorTimeWeak
public import SpatialRelaxation.TensorBalance
public import SpatialRelaxation.EulerAmbientTest

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo hi Z : ℝ} {q : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

set_option maxHeartbeats 1000000 in
theorem tensor_weak_identity (D : TensorCoefficients U S lo hi Z) (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    let H := ∫ x, entropy q (u x) ∂domainMeasure U
    ∃ (v : ℝ × (Fin n → ℝ) → S → ℝ)
      (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ),
      Measurable v ∧ (∀ z i, 0 ≤ v z i) ∧ (∀ i, Measurable (g i)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
        (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k)) ∧
      (∀ m : ℕ, Integrable (fun z => entropy q (v z)) (cylMeasure U m) ∧
        (∫ z, entropy q (v z) ∂cylMeasure U m) ≤ (∫ _t in Ico (0:ℝ) m, H) ∧
        ∀ i, MemLp (fun z => √(v z i)) 2 (cylMeasure U m) ∧
          ∀ k, MemLp (fun z => g i z k) 2 (cylMeasure U m) ∧
            (∫ z, (g i z k)^2 ∂cylMeasure U m) ≤ H/(4*lo)) ∧
      WeakIdentity (domainMeasure U) N (fun t x => D.A (t,x)) (fun t x => D.b (t,x)) u
        (fun t x => v (t,x)) (fun t x k i => g i (t,x) k) := by
  intro H
  obtain ⟨v,g,mv,nv,mg,grad,est,law⟩ := tensor_balance D op bd conn lip hq lp mu nn fin
  refine ⟨v,g,mv,nv,mg,grad,est,?_⟩
  intro φ sm kg T tp η se ke off
  let a := fun t x (k : Fin n) => fderiv ℝ η (t,x) (0,Pi.single k 1)
  obtain ⟨M,L,mp,st,be,de,ca,ba,ha,offa,dt⟩ := euler_ambient_test (U := U) se ke off
  obtain ⟨m,hm⟩ := exists_nat_gt T
  have sub : cylMeasure U T ≤ cylMeasure U m := cylMeasure_mono hm.le
  have mh (i) := ((est m).2.2 i).1.mono_measure sub
  have mem (i k) := (((est m).2.2 i).2 k).1.mono_measure sub
  obtain ⟨W,bal⟩ := law φ sm kg
  have h := bal T tp (fun t x => η (t,x)) a M L mp se.continuous st be de ca ba ha offa
  dsimp only at h
  obtain ⟨ih,et⟩ := tensor_time_weak D tp mv nv mh sm kg se de dt
    (a := Function.uncurry a) ca ba (fun _ _ _ => rfl)
  have ft := tensor_forcing_weak D W N tp sm kg mv nv grad mg mem se.continuous.measurable
    (a := Function.uncurry a) ca.measurable (fun z hz => be _ hz _) (fun z hz => ba _ hz _) ha ih
  dsimp only [Function.uncurry] at ft
  rw [ft] at h
  have comm (x) : φ (u x)*η (0,x) = η (0,x)*φ (u x) := mul_comm _ _
  simp_rw [comm] at h
  have key (s t r b c : ℝ) (eq : s+t+(r+b)=0) (e : t+b=c) : r = -s-c := by linarith
  exact key _ _ _ _ _ h et

end SpatialRDAttractor.Entry
