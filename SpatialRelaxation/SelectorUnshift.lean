module

public import SpatialRelaxation.SelectorOrbit

/-! Removing the inward shifts after permutation averaging. Only the
permutation average of the limiting reaction needs the sharp bound.
The shifted upper bound is used solely for domination on a finite interval. -/

@[expose] public section

open MeasureTheory Filter Topology
open SpatialBarrier.Network

namespace SpatialBarrier.Entry

variable {S E Ω Y L : Type*} [Fintype S] [Fintype E] [MeasurableSpace Ω]
    [Fintype Y] [DecidableEq Y] [Fintype L]

theorem orbitUnshift (N : Network S E) (q : S → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Measure ℝ) [IsFiniteMeasure τ]
    (u : ℝ → Ω → S → ℝ) (l r : ℝ) (tube : (S → ℝ) → Prop)
    (a : Y → ℝ) (φ : ℕ → L → (Y → S → ℝ) → ℝ) (g : ℕ → (S → ℝ) → ℝ)
    (f : L → (Y → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ) (M R C err : ℝ)
    (ad : ∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) → ∀ i,
      Tendsto (fun n => φ n i v) atTop (𝓝 (f i v)) ∧
      Tendsto (fun n => fderiv ℝ (φ n i) v (N.field ∘ v)) atTop
        (𝓝 (fderiv ℝ (f i) v (N.field ∘ v))))
    (bd : ∀ x : S → ℝ, (∀ i, 0 < x i) →
      Tendsto (fun n => g n x) atTop (𝓝 (b x)) ∧
      Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ b x)))
    (bound : ∀ n, ∀ v : Y → S → ℝ, (∀ j i, 0 < v j i) →
      |assemble a (φ n) (g n) v| ≤ M)
    (upper : ∀ m, tube m → ∀ v : Y → S → ℝ, (∀ i j, 0 < v i j) →
      (∀ n, drift N a (φ n) (g n) v ≤ R*(1+joint N q m v)) ∧
      orbit (drift N a f b) v ≤ C*joint N q m v)
    (step : ∀ n, TestStep (Measure.pi (fun _ : Y => μ)) (τ.prod (Measure.pi fun _ : Y => μ))
      (fun y => assemble a (φ n) (g n) (u l ∘ y))
      (fun y => assemble a (φ n) (g n) (u r ∘ y))
      (fun z => drift N a (φ n) (g n) (u z.1 ∘ z.2)) err)
    (pl : ∀ᵐ y ∂μ, ∀ i, 0 < u l y i) (pr : ∀ᵐ y ∂μ, ∀ i, 0 < u r y i)
    (pos : ∀ᵐ z ∂τ.prod (Measure.pi fun _ : Y => μ), ∀ i j, 0 < u z.1 (z.2 i) j)
    (win : ∀ᵐ t ∂τ, tube (mean μ u t))
    (ji : Integrable (fun z => joint N q (mean μ u z.1) (u z.1 ∘ z.2))
      (τ.prod (Measure.pi fun _ : Y => μ))) :
    let ρ := Measure.pi (fun _ : Y => μ)
    (∫ y, assemble a f b (u r ∘ y) ∂ρ) - (∫ y, assemble a f b (u l ∘ y) ∂ρ) ≤
      C * (∫ z, joint N q (mean μ u z.1) (u z.1 ∘ z.2) ∂τ.prod ρ) + err := by
  intro ρ
  let J := fun z : ℝ × (Y → Ω) => joint N q (mean μ u z.1) (u z.1 ∘ z.2)
  have positive (t : ℝ) (p : ∀ᵐ y ∂μ, ∀ i, 0 < u t y i) :
      ∀ᵐ y ∂ρ, ∀ j i, 0 < (u t ∘ y) j i :=
    eventually_all.mpr fun j =>
      (measurePreserving_eval (fun _ : Y => μ) j).quasiMeasurePreserving.ae p
  have conv (v : Y → S → ℝ) (p : ∀ j i, 0 < v j i) :=
    driftLimit N a v (ad v p) (fun j => bd (v j) (p j))
  have good := pos.and ((Measure.quasiMeasurePreserving_fst (ν := ρ)).ae win)
  have test (n) := orbitStep μ τ u (drift N a (φ n) (g n)) (step n)
  rw [← integral_const_mul]
  refine TestStep.removeShift _ _ _ err test _ _
    (fun z => orbit (drift N a f b) (u z.1 ∘ z.2))
    (fun z => R * (1 + J z)) (fun z => C * J z) M
    (fun n => (positive l pl).mono fun _ h => bound n _ h)
    (fun n => (positive r pr).mono fun _ h => bound n _ h)
    ((positive l pl).mono fun _ h => (conv _ h).1)
    ((positive r pr).mono fun _ h => (conv _ h).1)
    (((integrable_const (1:ℝ)).add ji).const_mul R) (ji.const_mul C) ?_ ?_ ?_
  · intro n
    filter_upwards [good] with z h
    exact orbitBound (fun v p => (upper _ h.2 v p).1 n) _ h.1
  · filter_upwards [pos] with z h
    exact orbitLimit (fun v p => (conv v p).2) _ h
  · exact good.mono fun _ h => (upper _ h.2 _ h.1).2

end SpatialBarrier.Entry
