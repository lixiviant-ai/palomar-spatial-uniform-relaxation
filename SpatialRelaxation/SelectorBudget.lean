module

public import SpatialRelaxation.SelectorJoint
public import SpatialRelaxation.SelectorPositive
public import SpatialRelaxation.SelectorUnshift

@[expose] public section

open MeasureTheory Set Filter Topology
open SpatialBarrier (TestStep fisherSum)
open SpatialBarrier.Entry
open SpatialBarrier.Network (mean)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E L : Type*} [Fintype S] [Fintype E]
    [Fintype L]
    {U : Set (Fin n → ℝ)} {N : Network S E} {q : S → ℝ}
    {lo hi B : ℝ}

/-- The coefficient K is fixed before choosing any caps or shifts.
The domination constant R may depend on both the cap and the tube.
It disappears from the final cost. -/
theorem tensor_orbit_budget_uniform (Y : Type*) [Fintype Y] [DecidableEq Y]
    (op : IsOpen U) (box : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hl : 0 < lo) (hq : N.Balanced q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B : ℝ} {w : SpatialFlow S n} {D : Set ℝ} {l r : ℝ},
    w.Admitted U N q lo hi B → w.EnergyTimes U N q B D →
    0 ≤ l → l ≤ r → l ∈ D → r ∈ D →
    (∀ t ∈ D, t ∈ Icc l r → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < w.u t x i) →
    let μ := domainMeasure U
    let τ := volume.restrict (Ioc l r)
    let ρ := Measure.pi (fun _ : Y => μ)
    let F := ∫ z, fisherSum (w.p z.1 z.2) ∂τ.prod μ
    ∀ (tube : (S → ℝ) → Prop) (a : Y → ℝ)
      (φ : ℕ → L → (Y → S → ℝ) → ℝ) (g : ℕ → (S → ℝ) → ℝ)
      (f : L → (Y → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ) (M R C A W : ℝ),
    0 ≤ C → 0 ≤ A → 0 ≤ W → (∀ j, 0 ≤ a j) → (∑ j, a j) = 1 →
    (∀ᵐ t ∂τ, tube (mean μ w.u t)) →
    (∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) → ∀ i,
      Tendsto (fun k => φ k i v) atTop (𝓝 (f i v)) ∧
      Tendsto (fun k => fderiv ℝ (φ k i) v (N.field ∘ v)) atTop
        (𝓝 (fderiv ℝ (f i) v (N.field ∘ v)))) →
    (∀ x : S → ℝ, (∀ i, 0 < x i) →
      Tendsto (fun k => g k x) atTop (𝓝 (b x)) ∧
      Tendsto (fun k => fderiv ℝ (g k) x) atTop (𝓝 (fderiv ℝ b x))) →
    (∀ k, ∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) →
      |assemble a (φ k) (g k) v| ≤ M) →
    (∀ m, (∀ i, 0 < m i) → tube m → ∀ v : Y → S → ℝ, (∀ i j, 0 < v i j) →
      (∀ k, drift N.selector a (φ k) (g k) v ≤ R*(1+joint N.selector q m v)) ∧
      orbit (drift N.selector a f b) v ≤ C*joint N.selector q m v) →
    ((∀ᵐ z ∂τ.prod ρ, ∀ i j, 0 < w.u z.1 (z.2 i) j) →
      ∀ k i, TestStep ρ (τ.prod ρ)
        (fun y => φ k i (w.u l ∘ y)) (fun y => φ k i (w.u r ∘ y))
        (fun z => fderiv ℝ (φ k i) (w.u z.1 ∘ z.2) (N.field ∘ w.u z.1 ∘ z.2)) (A*F)) →
    (∀ k i, TestStep ρ (τ.prod ρ)
      (fun y => g k (w.u l (y i))) (fun y => g k (w.u r (y i)))
      (fun z => fderiv ℝ (g k) (w.u z.1 (z.2 i)) (N.field (w.u z.1 (z.2 i)))) (W*F)) →
    (∫ y, assemble a f b (w.u r ∘ y) ∂ρ) - (∫ y, assemble a f b (w.u l ∘ y) ∂ρ) ≤
      (C*K + ((Fintype.card L : ℝ)*A + W)*(1/(4*lo))) * (w.loss U N q l r).toReal := by
  let _ := domainProbability op box conn.nonempty
  obtain ⟨K,kp,pay⟩ := tensor_joint (hi := hi) Y op box conn lip hl hq
  refine ⟨K,kp,?_⟩
  intro B w D l r h en pl lr ld rd pos μ τ ρ F tube a φ g f b M R C A W cp ap wp
    prob mass win ad bd bound upper main corr
  obtain ⟨p,mp⟩ := selector_positive h en hq pl lr pos
  obtain ⟨ji,jb⟩ := pay h en pl lr p
  have pp : ∀ᵐ z ∂τ.prod ρ, ∀ i j, 0 < w.u z.1 (z.2 i) j :=
    eventually_all.mpr fun i =>
      ((MeasurePreserving.id τ).prod
        (measurePreserving_eval (fun _ : Y => μ) i)).quasiMeasurePreserving.ae p
  let X := (Fintype.card L : ℝ)*A + W
  have result := orbitUnshift N.selector q μ τ w.u l r (fun m => (∀ i, 0 < m i) ∧ tube m)
    a φ g f b M R C (X*F) ad bd bound (fun m hm => upper m hm.1 hm.2)
    (fun k => addSteps (sumSteps _ _ _ (main pp k))
      (mixSteps _ _ _ a prob mass (corr k)) (by unfold X; exact le_of_eq (by ring)))
    (pos l ld ⟨le_rfl,lr⟩) (pos r rd ⟨lr,le_rfl⟩) pp (mp.and win) ji
  refine result.trans ?_
  rw [add_mul (C*K), mul_assoc C, mul_assoc (_ + W)]
  exact add_le_add (mul_le_mul_of_nonneg_left jb cp)
    (mul_le_mul_of_nonneg_left (tensor_fisher_loss h en hl pl lr).2 (by positivity))

/-- Specialization to a prescribed initial entropy bound. -/
theorem tensor_orbit_budget (Y : Type*) [Fintype Y] [DecidableEq Y]
    (op : IsOpen U) (box : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hl : 0 < lo) (hq : N.Balanced q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {w : SpatialFlow S n} {D : Set ℝ} {l r : ℝ},
    w.Admitted U N q lo hi B → w.EnergyTimes U N q B D →
    0 ≤ l → l ≤ r → l ∈ D → r ∈ D →
    (∀ t ∈ D, t ∈ Icc l r → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < w.u t x i) →
    let μ := domainMeasure U
    let τ := volume.restrict (Ioc l r)
    let ρ := Measure.pi (fun _ : Y => μ)
    let F := ∫ z, fisherSum (w.p z.1 z.2) ∂τ.prod μ
    ∀ (tube : (S → ℝ) → Prop) (a : Y → ℝ)
      (φ : ℕ → L → (Y → S → ℝ) → ℝ) (g : ℕ → (S → ℝ) → ℝ)
      (f : L → (Y → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ) (M R C A W : ℝ),
    0 ≤ C → 0 ≤ A → 0 ≤ W → (∀ j, 0 ≤ a j) → (∑ j, a j) = 1 →
    (∀ᵐ t ∂τ, tube (mean μ w.u t)) →
    (∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) → ∀ i,
      Tendsto (fun k => φ k i v) atTop (𝓝 (f i v)) ∧
      Tendsto (fun k => fderiv ℝ (φ k i) v (N.field ∘ v)) atTop
        (𝓝 (fderiv ℝ (f i) v (N.field ∘ v)))) →
    (∀ x : S → ℝ, (∀ i, 0 < x i) →
      Tendsto (fun k => g k x) atTop (𝓝 (b x)) ∧
      Tendsto (fun k => fderiv ℝ (g k) x) atTop (𝓝 (fderiv ℝ b x))) →
    (∀ k, ∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) →
      |assemble a (φ k) (g k) v| ≤ M) →
    (∀ m, (∀ i, 0 < m i) → tube m → ∀ v : Y → S → ℝ, (∀ i j, 0 < v i j) →
      (∀ k, drift N.selector a (φ k) (g k) v ≤ R*(1+joint N.selector q m v)) ∧
      orbit (drift N.selector a f b) v ≤ C*joint N.selector q m v) →
    ((∀ᵐ z ∂τ.prod ρ, ∀ i j, 0 < w.u z.1 (z.2 i) j) →
      ∀ k i, TestStep ρ (τ.prod ρ)
        (fun y => φ k i (w.u l ∘ y)) (fun y => φ k i (w.u r ∘ y))
        (fun z => fderiv ℝ (φ k i) (w.u z.1 ∘ z.2) (N.field ∘ w.u z.1 ∘ z.2)) (A*F)) →
    (∀ k i, TestStep ρ (τ.prod ρ)
      (fun y => g k (w.u l (y i))) (fun y => g k (w.u r (y i)))
      (fun z => fderiv ℝ (g k) (w.u z.1 (z.2 i)) (N.field (w.u z.1 (z.2 i)))) (W*F)) →
    (∫ y, assemble a f b (w.u r ∘ y) ∂ρ) - (∫ y, assemble a f b (w.u l ∘ y) ∂ρ) ≤
      (C*K + ((Fintype.card L : ℝ)*A + W)*(1/(4*lo))) * (w.loss U N q l r).toReal := by
  obtain ⟨K,kp,pay⟩ := tensor_orbit_budget_uniform (L := L) (hi := hi) Y op box conn lip hl hq
  exact ⟨K,kp,pay (B := B)⟩

end SpatialRDAttractor.Entry
