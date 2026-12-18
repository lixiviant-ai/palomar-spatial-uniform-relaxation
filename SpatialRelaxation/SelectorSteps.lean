module

public import SpatialRelaxation.SelectorCorners
public import SpatialRelaxation.TensorSteps
public import SpatialRelaxation.Equilibrium

@[expose] public section

open MeasureTheory Real Set
open SpatialRDAttractor.Entry (SpatialFlow domainMeasure)

/-- The chemistry used by the local selector has the original reaction
indices, multiplicities and rates, including self-arrows and zero complexes. -/
def SpatialRDAttractor.Network.selector {S E : Type*} (N : SpatialRDAttractor.Network S E) :
    SpatialBarrier.Network S E := ⟨N.src,N.dst,N.k,N.positive⟩

namespace SpatialBarrier.Entry

open SpatialBarrier.Frame SpatialBarrier.Network

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : SpatialRDAttractor.Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (D : Selection N.selector A F e ι)
    {m : ℕ} {Ω : Set (Fin m → ℝ)} [IsProbabilityMeasure (domainMeasure Ω)]
    {q M : S → ℝ} {lo hi κ B : ℝ}
    {G : (Fin n → ℝ) → ℝ} {L R H Z : ℝ}

/-- Choose a common physical size before the cutoff. After the cutoff
is chosen the same profile scaling works for all flows, all labels,
and all sufficiently small positive shifts. -/
theorem selectorSteps
    (ne : A.Nonempty) (lp : 0 < lo) (hp : 0 < hi) (kp : 0 < κ)
    (fam : terminalFamily (departureSupport (N.selector.departure A)) F)
    (pk : ∀ k : F, N.selector.Picks A k.val (D.pick k))
    (reg : D.Regular (residentBox A M κ))
    (price : ValidPrice G L R H Z) (gz : G 0 = 0) (I : Finset (Fin n))
    (base : Fin n) (hn : 0 ≤ H) (pos : ∀ i j, 0 < (D.T i).K j) :
    ∃ C ≥ (0:ℝ), ∃ ε > (0:ℝ), ∃ τ > (0:ℝ),
    ∀ s χ, s ≤ τ → PhysicalCut A M κ s χ →
      let P : Selection N.selector A F e ι := { D with cut := χ }
      P.Regular (residentBox A M κ) ∧
      ∃ α ≥ (1:ℝ), ∀ {B : ℝ} (f : SpatialFlow S m), f.Admitted Ω N q lo hi B →
      ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ δ > (0:ℝ), δ ≤ 1 → ∀ t > (0:ℝ), n*t ≤ ε → ∀ l,
      let W := fun x => (translate t α (P.raw l x)).kernel D.T G I δ
      let ν := Measure.pi (fun _ : Fin n => domainMeasure Ω)
      (∀ x : Fin n → S → ℝ, (∀ i j, 0 < x i j) → |W x| ≤ 1*(14+|log δ|)) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u a y i) →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u b y i) →
      (∀ᵐ z ∂(volume.restrict (Ioc a b)).prod ν, ∀ i j, 0 < f.u z.1 (z.2 i) j) →
      TestStep ν ((volume.restrict (Ioc a b)).prod ν)
        (fun x => W (f.u a ∘ x)) (fun x => W (f.u b ∘ x))
        (fun z => fderiv ℝ W (f.u z.1 ∘ z.2) (N.field ∘ f.u z.1 ∘ z.2))
        (C*(1+|log δ|)*(Fintype.card (Fin n) : ℝ) *
          ∫ z, fisherSum (f.p z.1 z.2) ∂(volume.restrict (Ioc a b)).prod (domainMeasure Ω)) := by
  have : Nonempty S := ⟨ne.choose⟩
  have dl : 0 < lo / (2*(Fintype.card S:ℝ)) := by positivity
  obtain ⟨V,vp,ready⟩ := uniformCorners D reg isCompact_Icc dl hp
  obtain ⟨C,cp,b,bp,η,ep,steps⟩ := tensorUniformSteps (Ω := Ω) (N := N) (q := q)
    (lo := lo) (hi := hi) D.T price gz I id base hn pos vp 1
  obtain ⟨ε,εp,chart⟩ := ready b bp η ep
  obtain ⟨τ,tp,size⟩ := D.supportSize fam pk M kp εp
  refine ⟨C,cp,ε,εp,τ,tp,?_⟩
  intro s χ st cut P
  have pr : P.Regular (residentBox A M κ) :=
    ⟨reg.share,reg.stationary,reg.speed,reg.yield,reg.motion,reg.patch,
      fun y _ => ⟨(cut.bound y).1,(cut.bound y).2,(cut.smooth y).self_of_nhds⟩⟩
  obtain ⟨α,ap,valid⟩ := chart χ pr cut.compact
    (fun v m p => cut.interior v m (fun i => by linarith [show 0 ≤ v i from p i]))
    cut.square (size s χ st cut)
  refine ⟨pr,α,ap,?_⟩
  intro B f hf
  obtain ⟨T,ht,law⟩ := steps f hf
  exact ⟨T,ht,fun δ pd du t pt small l => law δ pd du _ (valid t pt small l)⟩

end SpatialBarrier.Entry
