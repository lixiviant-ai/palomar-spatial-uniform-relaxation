module

public import SpatialRelaxation.TensorConvolved
public import SpatialRelaxation.SelectorHessian

/-! Radius removal for the tensor weak identity, adapted from the Apache-2.0
companion radiusTest and removeRadius in SelectorHessian. -/

@[expose] public section

open MeasureTheory Set Filter Topology SpatialBarrier
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : SpatialRDAttractor.Network S E}
    {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

/-- Joint integrability permits the radius limit after bounding the diffusion
cost, without requiring second derivatives of the limiting test. -/
theorem tensor_radius_test [IsProbabilityMeasure (domainMeasure U)]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (h : f.Admitted U N q lo hi B)
    (r : ℝ) (pr : 0 < r)
    (D : Set (ι → S → ℝ)) (cb : IsCompact D) (pb : volume D ≠ 0) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b → ∀ W : (ι → S → ℝ) → ℝ,
      ContDiff ℝ 1 W → HasCompactSupport W → (∀ z, z ∉ D → W z = 0) →
      let ρ := Measure.pi (fun _ : ι => domainMeasure U)
      let m := (volume.restrict (Ioc a b)).prod ρ
      let z := fun q : ℝ × (ι → Fin n → ℝ) => f.u q.1 ∘ q.2
      ∀ F : ℝ × (ι → Fin n → ℝ) → ℝ, Integrable F m →
      (∀ ψ : ι → (S → ℝ) → ℝ, (∀ i, ContDiff ℝ 2 (ψ i)) →
        (∀ i, HasCompactSupport (ψ i)) → (∀ i x, 0 ≤ ψ i x) →
        (∀ i, ∫ x, ψ i x = 1) → (∀ i x, r < ‖x‖ → ψ i x = 0) →
        ∀ᵐ q ∂m, sampleRate N (slotConvolution ψ W) (z q)
          (f.p q.1 ∘ q.2) (f.A q.1 ∘ q.2) ≤
          kernelReaction (slotConvolution ψ W) N.field (z q)+F q) →
      (∫ x, W (f.u b ∘ x) ∂ρ)-(∫ x, W (f.u a ∘ x) ∂ρ) ≤
        (∫ q, kernelReaction W N.field (z q) ∂m)+∫ q, F q ∂m := by
  let s := fun n : ℕ => min r (1 / ((n:ℝ)+1))
  have sp (n) : 0 < s n := lt_min pr (by positivity)
  choose bump sm cp np mass supp using fun n => slotMollifier S (sp n)
  let ψ := fun n (_ : ι) => bump n
  have : ∀ n, IsProbabilityMeasure (displacement (ψ n)) := fun n =>
    displacementProb _ (fun _ => np n) (fun _ => mass n)
  have bd (n) := displacementSmall (ψ n) (sp n).le (fun _ => (sm n).continuous) (fun _ => supp n)
  have unit (n) : ∀ᵐ y ∂displacement (ψ n), ‖y‖ ≤ 1 :=
    (bd n).mono fun _ h => h.trans ((min_le_right _ _).trans (by
      exact div_le_self zero_le_one (by simp)))
  have small (ε : ℝ) (ep : 0 < ε) :
      ∀ᶠ n in atTop, ∀ᵐ y ∂displacement (ψ n), ‖y‖ < ε := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ep)] with n hn
    exact (bd n).mono fun _ h => lt_of_le_of_lt (h.trans (min_le_right _ _)) hn
  choose T good law using fun n => tensor_convolved_test h
    (ψ n) (fun _ => sm n) (fun _ => cp n) (fun _ => np n) D cb pb
  refine ⟨{t | ∀ n, t ∈ T n},ae_all_iff.mpr good,?_⟩
  intro a ha b hb a0 ab W sw kw out ρ m z F fi pay
  have mz : Measurable z := Measurable.of_eval fun i => h.data.mu.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have mt (t : ℝ) : Measurable (fun x : ι → Fin n → ℝ => f.u t ∘ x) :=
    Measurable.of_eval fun i => h.data.mu.comp (measurable_const.prodMk (measurable_pi_apply i))
  have c (j) (_ : ι) : ContDiff ℝ 2 (bump j) :=
    (sm j).of_le (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
  have e := (endpointRadius ρ _ (mt b) W sw kw ψ small).sub
    (endpointRadius ρ _ (mt a) W sw kw ψ small)
  have t := (reactionIntegral N.field W m z mz N.continuousField sw kw ψ unit small).add_const
    (∫ x, F x ∂m)
  refine le_of_tendsto_of_tendsto e t (Eventually.of_forall fun j => ?_)
  obtain ⟨C,_,bc⟩ := convolutionBound N.field W N.continuousField sw kw
  have iq : Integrable (fun x => kernelReaction (slotConvolution (ψ j) W) N.field (z x)) m :=
    (integrable_const C).mono'
      ((convolvedContinuous N.field W N.continuousField sw kw (ψ j)).measurable.comp mz).aestronglyMeasurable
      (Eventually.of_forall fun x => bc (ψ j) (unit j) (z x))
  obtain ⟨iv,eq⟩ := law j a (ha j) b (hb j) a0 (a0.trans ab) W sw.continuous out
  rw [uIoc_of_le ab] at iv
  dsimp only at eq ⊢
  rw [intervalIntegral.integral_of_le ab] at eq
  rw [← eq,← integral_prod _ iv,← integral_add iq fi]
  exact integral_mono_ae iv (iq.add fi)
    (pay (ψ j) (c j) (fun _ => cp j) (fun _ => np j) (fun _ => mass j)
      (fun _ x hx => supp j x (lt_of_le_of_lt (min_le_left _ _) hx)))

end SpatialRDAttractor.Entry
