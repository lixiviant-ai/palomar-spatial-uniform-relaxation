module

public import SpatialRelaxation.TensorRadius

/-! Adapted from the energy test in Spatial.Part12 (Apache-2.0).
A countable exhaustion makes the regular times independent of both the
kernel support and the mollification radius. -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open SpatialBarrier (slotConvolution kernelReaction fisherSum sampledFisher)

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : Network S E} {q : S → ℝ}
    {lo hi B : ℝ} {f : SpatialFlow S n}

theorem tensor_energy_test (ι : Type*) [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure (domainMeasure U)] (h : f.Admitted U N q lo hi B) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b → ∀ W : (ι → S → ℝ) → ℝ,
      ContDiff ℝ 1 W → HasCompactSupport W →
      let ρ := Measure.pi (fun _ : ι => domainMeasure U)
      let τ := volume.restrict (Ioc a b)
      let m := τ.prod ρ
      let z := fun y : ℝ × (ι → Fin n → ℝ) => f.u y.1 ∘ y.2
      ∀ C r : ℝ, 0 < r →
      (∀ ψ : ι → (S → ℝ) → ℝ, (∀ i, ContDiff ℝ 2 (ψ i)) →
        (∀ i, HasCompactSupport (ψ i)) → (∀ i x, 0 ≤ ψ i x) →
        (∀ i, ∫ x, ψ i x = 1) → (∀ i x, r < ‖x‖ → ψ i x = 0) →
        ∀ᵐ y ∂m, sampleRate N (slotConvolution ψ W) (z y)
          (f.p y.1 ∘ y.2) (f.A y.1 ∘ y.2) ≤
          kernelReaction (slotConvolution ψ W) N.field (z y)+C*(∑ i, fisherSum (f.p y.1 (y.2 i)))) →
      (∫ x, W (f.u b ∘ x) ∂ρ)-(∫ x, W (f.u a ∘ x) ∂ρ) ≤
        (∫ y, kernelReaction W N.field (z y) ∂m)+
        C*(Fintype.card ι : ℝ)*(∫ y, fisherSum (f.p y.1 y.2) ∂τ.prod (domainMeasure U)) := by
  let s := fun k : ℕ => (k:ℝ)+1
  have pos (k) : 0 < s k := by unfold s; positivity
  let boxes := fun k => closedBall (0 : ι → S → ℝ) (s k)
  choose T good law using fun k => tensor_radius_test ι h
    (1/s k) (one_div_pos.mpr (pos k)) (boxes k) (isCompact_closedBall _ _)
      (measure_closedBall_pos volume _ (pos k)).ne'
  refine ⟨{t | ∀ k, t ∈ T k},ae_all_iff.mpr good,?_⟩
  intro a ha b hb a0 ab W sw kw ρ τ m z C r rp pay
  obtain ⟨D,bd⟩ := kw.isBounded.subset_closedBall (0 : ι → S → ℝ)
  obtain ⟨k,hk⟩ := exists_nat_gt (max D (1/r))
  have dk : D ≤ s k := by unfold s; linarith [(le_max_left D (1/r)).trans hk.le]
  have rk : 1/s k ≤ r := by
    rw [div_le_iff₀ (pos k),mul_comm]
    exact (div_le_iff₀ rp).mp (by unfold s; linarith [(le_max_right D (1/r)).trans hk.le])
  have out (x) (hx : x ∉ boxes k) : W x = 0 := by
    by_contra e
    exact hx (closedBall_subset_closedBall dk (bd (subset_tsupport W e)))
  have tp : 0 < b+1 := by linarith
  have sub : τ.prod (domainMeasure U) ≤ (volume.restrict (Ioc 0 (b+1))).prod (domainMeasure U) :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc a0 (by linarith)) le_rfl) le_rfl
  obtain ⟨fi,eq⟩ := sampledFisher ι τ (domainMeasure U) f.p h.data.mp
    ((h.data.energy _ tp).mono_measure sub) C
  rw [← eq]
  exact law k a (ha k) b (hb k) a0 ab W sw kw out _ fi
    (fun ψ sm cp np mass small => pay ψ sm cp np mass
      (fun i x e => small i x (rk.trans_lt e)))

end SpatialRDAttractor.Entry
