module

public import SpatialRelaxation.SelectorBudget
public import SpatialRelaxation.MeanTube

@[expose] public section

open MeasureTheory Set Filter Topology Real
open SpatialBarrier (TestStep fisherSum)
open SpatialBarrier.Entry
open SpatialBarrier.Network (mean)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E L : Type*} [Fintype S] [Fintype E] [Fintype L]
    {U : Set (Fin n → ℝ)} {N : Network S E} {q : S → ℝ}
    {lo hi B : ℝ}

noncomputable def averagedCap {Y Ω : Type*} [Fintype Y] [MeasurableSpace Ω]
    (μ : Measure Ω) (δ : ℝ) (a : Y → ℝ) (f : L → (Y → S → ℝ) → ℝ)
    (b : (S → ℝ) → ℝ) (u : Ω → S → ℝ) :=
  -(∫ y, assemble a f b (u ∘ y) ∂Measure.pi (fun _ : Y => μ)) / (1+|log δ|)

/-- Dividing by the logarithmic scale leaves the entire budget uniform in
the cap. Neither the domination constant nor the endpoint bounds enter it. -/
theorem normalized_budget_tube (Y : Type*) [Fintype Y] [DecidableEq Y]
    (op : IsOpen U) (box : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hl : 0 < lo) (hq : N.Balanced q)
    (Z : Finset S) {κ s : ℝ} {M₀ : ℝ} (ceil : M₀ ≤ 1/κ)
    {C A W : ℝ} (cp : 0 ≤ C) (ap : 0 ≤ A) (wp : 0 ≤ W) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {B : ℝ} {w : SpatialFlow S n} {D : Set ℝ} {l r : ℝ},
    w.Admitted U N q lo hi B → w.EnergyTimes U N q B D →
    l ≤ r → l ∈ D → r ∈ D →
    (∀ t ∈ D, t ∈ Icc l r → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < w.u t x i) →
    let μ := domainMeasure U
    let τ := volume.restrict (Ioc l r)
    let ρ := Measure.pi (fun _ : Y => μ)
    let F := ∫ z, fisherSum (w.p z.1 z.2) ∂τ.prod μ
    ∀ (δ : ℝ) (a : Y → ℝ)
      (φ : ℕ → L → (Y → S → ℝ) → ℝ) (g : ℕ → (S → ℝ) → ℝ)
      (f : L → (Y → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ) (M R : ℝ),
    (∀ j, 0 ≤ a j) → (∑ j, a j) = 1 →
    (∀ᵐ t : ℝ, t ∈ Icc l r → SpatialFlow.MeanTube M₀ Z κ s (mean μ w.u t)) →
    (∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) → ∀ i,
      Tendsto (fun k => φ k i v) atTop (𝓝 (f i v)) ∧
      Tendsto (fun k => fderiv ℝ (φ k i) v (N.field ∘ v)) atTop
        (𝓝 (fderiv ℝ (f i) v (N.field ∘ v)))) →
    (∀ x : S → ℝ, (∀ i, 0 < x i) →
      Tendsto (fun k => g k x) atTop (𝓝 (b x)) ∧
      Tendsto (fun k => fderiv ℝ (g k) x) atTop (𝓝 (fderiv ℝ b x))) →
    (∀ k, ∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) →
      |assemble a (φ k) (g k) v| ≤ M) →
    (∀ m, (∀ i, 0 < m i) → (N.selector.SameClass m q ∧ ∀ i, m i ≤ 1/κ) →
      Tube Z κ s m → ∀ v : Y → S → ℝ, (∀ i j, 0 < v i j) →
      (∀ k, drift N.selector a (φ k) (g k) v ≤ R*(1+joint N.selector q m v)) ∧
      orbit (drift N.selector a f b) v ≤ C*(1+|log δ|)*joint N.selector q m v) →
    ((∀ᵐ z ∂τ.prod ρ, ∀ i j, 0 < w.u z.1 (z.2 i) j) →
      ∀ k i, TestStep ρ (τ.prod ρ)
        (fun y => φ k i (w.u l ∘ y)) (fun y => φ k i (w.u r ∘ y))
        (fun z => fderiv ℝ (φ k i) (w.u z.1 ∘ z.2) (N.field ∘ w.u z.1 ∘ z.2))
        (A*(1+|log δ|)*F)) →
    (∀ k i, TestStep ρ (τ.prod ρ)
      (fun y => g k (w.u l (y i))) (fun y => g k (w.u r (y i)))
      (fun z => fderiv ℝ (g k) (w.u z.1 (z.2 i)) (N.field (w.u z.1 (z.2 i)))) (W*F)) →
    averagedCap μ δ a f b (w.u l) ≤ averagedCap μ δ a f b (w.u r) +
      P * (w.loss U N q l r).toReal := by
  obtain ⟨K,kp,pay⟩ := tensor_orbit_budget_uniform (L := L) (hi := hi) Y op box conn lip hl hq
  let J := (Fintype.card L : ℝ)
  let H := 1/(4*lo)
  have hp : 0 ≤ H := by unfold H; positivity
  refine ⟨C*K + (J*A+W)*H,by unfold J; positivity,?_⟩
  intro B w D l r h en lr ld rd pos μ τ ρ F δ a φ g f b M R prob mass win ad bd bound upper main corr
  let tube := fun m => (N.selector.SameClass m q ∧ ∀ i, m i ≤ 1/κ) ∧ Tube Z κ s m
  have pl := en.positive l ld
  have tw : ∀ᵐ t ∂τ, tube (mean μ w.u t) := by
    filter_upwards [ae_restrict_of_ae win,ae_restrict_of_ae en.full,
      ae_restrict_mem measurableSet_Ioc] with t ht reg mem
    have x := ht (Ioc_subset_Icc_self mem)
    exact ⟨⟨en.cls t (reg (pl.trans mem.1)),fun i => (x.1 i).2.trans ceil⟩,x.2.2,x.2.1⟩
  let T := 1+|log δ|
  have tp : 0 < T := by unfold T; positivity
  have z := pay h en pl.le lr ld rd pos tube a φ g f b M R (C*T) (A*T) W
    (by positivity) (by positivity) wp prob mass tw ad bd bound
    (fun m hm m₀ => upper m hm m₀.1 m₀.2) main corr
  let loss := (w.loss U N q l r).toReal
  have cost : (C*T*K + (J*(A*T)+W)*H)*loss ≤ (C*K+(J*A+W)*H)*loss*T := by
    have nn : 0 ≤ loss := ENNReal.toReal_nonneg
    have diff := mul_nonneg (mul_nonneg (mul_nonneg wp hp) nn) (abs_nonneg (log δ))
    unfold T
    linarith only [diff]
  unfold averagedCap
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ tp, neg_sub_neg]
  exact z.trans cost

theorem normalized_budget (Y : Type*) [Fintype Y] [DecidableEq Y]
    (op : IsOpen U) (box : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hl : 0 < lo) (hq : N.Balanced q)
    (Z : Finset S) {κ s : ℝ} (ceil : meanCeiling q B ≤ 1/κ)
    {C A W : ℝ} (cp : 0 ≤ C) (ap : 0 ≤ A) (wp : 0 ≤ W) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {w : SpatialFlow S n} {D : Set ℝ} {l r : ℝ},
    w.Admitted U N q lo hi B → w.EnergyTimes U N q B D →
    l ≤ r → l ∈ D → r ∈ D →
    (∀ t ∈ D, t ∈ Icc l r → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < w.u t x i) →
    let μ := domainMeasure U
    let τ := volume.restrict (Ioc l r)
    let ρ := Measure.pi (fun _ : Y => μ)
    let F := ∫ z, fisherSum (w.p z.1 z.2) ∂τ.prod μ
    ∀ (δ : ℝ) (a : Y → ℝ)
      (φ : ℕ → L → (Y → S → ℝ) → ℝ) (g : ℕ → (S → ℝ) → ℝ)
      (f : L → (Y → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ) (M R : ℝ),
    (∀ j, 0 ≤ a j) → (∑ j, a j) = 1 →
    (∀ᵐ t : ℝ, t ∈ Icc l r → SpatialFlow.Box q B Z κ s (mean μ w.u t)) →
    (∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) → ∀ i,
      Tendsto (fun k => φ k i v) atTop (𝓝 (f i v)) ∧
      Tendsto (fun k => fderiv ℝ (φ k i) v (N.field ∘ v)) atTop
        (𝓝 (fderiv ℝ (f i) v (N.field ∘ v)))) →
    (∀ x : S → ℝ, (∀ i, 0 < x i) →
      Tendsto (fun k => g k x) atTop (𝓝 (b x)) ∧
      Tendsto (fun k => fderiv ℝ (g k) x) atTop (𝓝 (fderiv ℝ b x))) →
    (∀ k, ∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) →
      |assemble a (φ k) (g k) v| ≤ M) →
    (∀ m, (∀ i, 0 < m i) → (N.selector.SameClass m q ∧ ∀ i, m i ≤ 1/κ) →
      Tube Z κ s m → ∀ v : Y → S → ℝ, (∀ i j, 0 < v i j) →
      (∀ k, drift N.selector a (φ k) (g k) v ≤ R*(1+joint N.selector q m v)) ∧
      orbit (drift N.selector a f b) v ≤ C*(1+|log δ|)*joint N.selector q m v) →
    ((∀ᵐ z ∂τ.prod ρ, ∀ i j, 0 < w.u z.1 (z.2 i) j) →
      ∀ k i, TestStep ρ (τ.prod ρ)
        (fun y => φ k i (w.u l ∘ y)) (fun y => φ k i (w.u r ∘ y))
        (fun z => fderiv ℝ (φ k i) (w.u z.1 ∘ z.2) (N.field ∘ w.u z.1 ∘ z.2))
        (A*(1+|log δ|)*F)) →
    (∀ k i, TestStep ρ (τ.prod ρ)
      (fun y => g k (w.u l (y i))) (fun y => g k (w.u r (y i)))
      (fun z => fderiv ℝ (g k) (w.u z.1 (z.2 i)) (N.field (w.u z.1 (z.2 i)))) (W*F)) →
    averagedCap μ δ a f b (w.u l) ≤ averagedCap μ δ a f b (w.u r) +
      P * (w.loss U N q l r).toReal := by
  obtain ⟨P,pp,pay⟩ := normalized_budget_tube (L := L) (hi := hi) (s := s)
    Y op box conn lip hl hq Z ceil cp ap wp
  exact ⟨P,pp,pay (B := B)⟩

end SpatialRDAttractor.Entry
