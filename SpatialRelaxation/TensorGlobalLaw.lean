module

public import SpatialRelaxation.EulerGlobalLaw
public import SpatialRelaxation.TensorGlobal
public import SpatialRelaxation.EulerBlendLaw
public import SpatialRelaxation.TensorCapFlux

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo hi Z : ℝ} {q : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

omit [DecidableEq S] in
private theorem tensor_compact_mem {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {v : X → S → ℝ} (mv : Measurable v) {φ : (S → ℝ) → ℝ}
    (cf : Continuous φ) (kf : HasCompactSupport φ) : MemLp (fun z => φ (v z)) 2 μ := by
  obtain ⟨C,hc⟩ := kf.exists_bound_of_continuous cf
  exact MemLp.of_bound (cf.measurable.comp mv).aestronglyMeasurable C (ae_of_all _ fun _ => hc _)

set_option maxHeartbeats 1000000 in
theorem tensor_global_law (D : TensorCoefficients U S lo hi Z) (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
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
      ∀ (m : ℕ) (A M : ℝ), 0 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      CapEquation U m M (C/R*H) (fun x => φ (u x)) (fun z => φ (v z))
        (fun z => fderiv ℝ φ (v z) (N.field (v z))) (tensorCapFlux D φ v g) := by
  intro H
  obtain ⟨v,g,mv,nv,mg,grad,est,eq⟩ := tensor_global D op bd conn lip hq lp mu nn fin
  refine ⟨v,g,mv,nv,mg,grad,est,?_⟩
  intro m A M mp
  obtain ⟨C,cp,hc⟩ := eq m A M mp
  refine ⟨C,cp,?_⟩
  intro R hr i
  obtain ⟨φ,sm,kg,e,e1,law⟩ := hc R hr i
  have mem (i k) := (((est m).2.2 i).2 k).1
  refine ⟨φ,sm,kg,e,e1,tensor_compact_mem mu sm.continuous kg,tensor_compact_mem mv sm.continuous kg,
    ?_,tensorCapFlux_mem D sm kg mv mem,?_⟩
  · let f := fun z => fderiv ℝ φ z (N.field z)
    have field : Continuous N.field := by
      apply continuous_pi
      intro l
      unfold Network.field Network.flux Network.monomial
      fun_prop
    have cf : Continuous f := (sm.continuous_fderiv (by simp)).clm_apply field
    refine tensor_compact_mem mv cf ?_
    apply HasCompactSupport.of_support_subset_isCompact (kg.fderiv ℝ)
    intro z hz
    by_contra a
    have h : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp a).self_of_nhds
    exact hz (by simp [f,h])
  · intro η a L ce ca se cd hv vb ab tb stop
    have l := law η a L ce ca se cd hv vb ab tb stop
    rw [tensorCapFlux_integral D sm kg mv mem ca ab] at l
    exact l

end SpatialRDAttractor.Entry

