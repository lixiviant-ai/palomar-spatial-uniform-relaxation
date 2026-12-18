module

public import SpatialRelaxation.SelectorDirection

@[expose] public section

open MeasureTheory Real Set
open SpatialRDAttractor.Entry (SpatialFlow domainMeasure)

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

/-- Return to the unscaled physical cutoff. The scale factor applies
both to the pointwise bound and to the integrated Fisher error. -/
theorem selectorRescaleUniform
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
      let W := fun x => (translate t 1 (P.raw l x)).kernel D.T G I δ
      let ν := Measure.pi (fun _ : Fin n => domainMeasure Ω)
      (∀ x : Fin n → S → ℝ, (∀ i j, 0 < x i j) → |W x| ≤ α*(1*(14+|log δ|))) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u a y i) →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u b y i) →
      (∀ᵐ z ∂(volume.restrict (Ioc a b)).prod ν, ∀ i j, 0 < f.u z.1 (z.2 i) j) →
      TestStep ν ((volume.restrict (Ioc a b)).prod ν)
        (fun x => W (f.u a ∘ x)) (fun x => W (f.u b ∘ x))
        (fun z => fderiv ℝ W (f.u z.1 ∘ z.2) (N.field ∘ f.u z.1 ∘ z.2))
        ((α*(C*(1+|log δ|)*(Fintype.card (Fin n) : ℝ))) *
          ∫ z, fisherSum (f.p z.1 z.2) ∂(volume.restrict (Ioc a b)).prod (domainMeasure Ω)) := by
  obtain ⟨C,cp,ε,ep,τ,tp,steps⟩ := selectorSteps (Ω := Ω) (q := q)
    D ne lp hp kp fam pk reg price gz I base hn pos
  refine ⟨C,cp,ε,ep,τ,tp,?_⟩
  intro s χ st cut P
  obtain ⟨pr,α,ap,law⟩ := steps s χ st cut
  refine ⟨pr,α,ap,?_⟩
  intro B f hf
  obtain ⟨T,ht,allSteps⟩ := law f hf
  refine ⟨T,ht,?_⟩
  intro δ pd du t pt small l W ν
  obtain ⟨size,step⟩ := allSteps δ pd du t pt small l
  have pa := zero_lt_one.trans_le ap
  let V := fun x => (translate t α (P.raw l x)).kernel D.T G I δ
  have eq : α • V = W :=
    funext fun x => scaleKernel D.T G I δ t α (P.raw l x) pa
  rw [← eq]
  constructor
  · intro x hx
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos pa]
    exact mul_le_mul_of_nonneg_left (size x hx) pa.le
  · intro a ha b hb a0 ab h₁ h₂ h₃
    rw [mul_assoc α]
    exact scaledStep (X := ℝ × (Fin n → Fin m → ℝ)) V (fun x => f.u a ∘ x) (fun x => f.u b ∘ x)
      (fun z => f.u z.1 ∘ z.2) (fun z => N.field ∘ f.u z.1 ∘ z.2) _
      (step a ha b hb a0 ab h₁ h₂ h₃) pa.le

/-- Specialization to a prescribed initial entropy bound. -/
theorem selectorRescale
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
      ∃ α ≥ (1:ℝ), ∀ f : SpatialFlow S m, f.Admitted Ω N q lo hi B →
      ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ δ > (0:ℝ), δ ≤ 1 → ∀ t > (0:ℝ), n*t ≤ ε → ∀ l,
      let W := fun x => (translate t 1 (P.raw l x)).kernel D.T G I δ
      let ν := Measure.pi (fun _ : Fin n => domainMeasure Ω)
      (∀ x : Fin n → S → ℝ, (∀ i j, 0 < x i j) → |W x| ≤ α*(1*(14+|log δ|))) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u a y i) →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u b y i) →
      (∀ᵐ z ∂(volume.restrict (Ioc a b)).prod ν, ∀ i j, 0 < f.u z.1 (z.2 i) j) →
      TestStep ν ((volume.restrict (Ioc a b)).prod ν)
        (fun x => W (f.u a ∘ x)) (fun x => W (f.u b ∘ x))
        (fun z => fderiv ℝ W (f.u z.1 ∘ z.2) (N.field ∘ f.u z.1 ∘ z.2))
        ((α*(C*(1+|log δ|)*(Fintype.card (Fin n) : ℝ))) *
          ∫ z, fisherSum (f.p z.1 z.2) ∂(volume.restrict (Ioc a b)).prod (domainMeasure Ω)) := by
  obtain ⟨C,cp,ε,ep,τ,tp,steps⟩ := selectorRescaleUniform (Ω := Ω) (q := q)
    D ne lp hp kp fam pk reg price gz I base hn pos
  refine ⟨C,cp,ε,ep,τ,tp,?_⟩
  intro s χ st cut
  obtain ⟨pr,α,ap,law⟩ := steps s χ st cut
  exact ⟨pr,α,ap,law (B := B)⟩

end SpatialBarrier.Entry
