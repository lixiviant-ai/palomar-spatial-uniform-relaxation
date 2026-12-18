module

public import SpatialRelaxation.SelectorScreen

@[expose] public section

open MeasureTheory Filter Topology Set
namespace SpatialRDAttractor.Entry

variable {S X : Type*} [Fintype S] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ}
    {z : S → ℝ} {u : ℕ → X → S → ℝ}

/-- A measurable extension off the cone can be discontinuous at every
boundary point. Only its relative continuity is used in the limit. -/
theorem cone_kernel_limit (F : (Fin k → S → ℝ) → ℝ)
    (mf : Measurable ((Ici 0).indicator F)) (zp : 0 ≤ z)
    (cont : ContinuousWithinAt F (Ici 0) (fun _ => z))
    {C : ℝ} (bd : ∀ y, 0 ≤ y → |F y| ≤ C)
    (mu : ∀ j, Measurable (u j)) (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (iu : ∀ j i, Integrable (fun x => u j x i) μ)
    (lim : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, F (fun a => u j (x a)) ∂Measure.pi (fun _ : Fin k => μ))
      atTop (𝓝 (F (fun _ => z))) := by
  let G := (Ici 0).indicator F
  have eq (v) (p : 0 ≤ v) : G v = F v := indicator_of_mem p F
  have e : G (fun _ => z) = F (fun _ => z) := eq _ (fun _ => zp)
  have cg : ContinuousWithinAt G (Ici 0) (fun _ => z) :=
    cont.congr (fun y hy => eq y hy) e
  have l := kernel_limit G mf cg (fun y p => (congrArg abs (eq y p)).le.trans (bd y p))
    mu nn iu lim
  rw [e] at l
  refine l.congr' (Eventually.of_forall fun j => integral_congr_ae ?_)
  have p : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), ∀ i a, 0 ≤ u j (x i) a :=
    eventually_all.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae (nn j)
  exact p.mono fun _ px => eq _ px

theorem correction_limit (b : (S → ℝ) → ℝ) (cb : ContinuousOn b (Ici 0)) (zp : 0 ≤ z)
    {C : ℝ} (bd : ∀ y, 0 ≤ y → |b y| ≤ C)
    (mu : ∀ j, Measurable (u j)) (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (iu : ∀ j i, Integrable (fun x => u j x i) μ)
    (lim : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, b (u j x) ∂μ) atTop (𝓝 (b z)) := by
  let f := fun y : S → ℝ => fun i => max (y i) 0
  have cf : Continuous f := by unfold f; fun_prop
  have cg := cb.comp_continuous cf (fun x i => le_max_right _ _)
  have eq (x : S → ℝ) (hx : 0 ≤ x) : f x = x := funext fun i => max_eq_left (hx i)
  let G := fun y : Fin 1 → S → ℝ => b (f (y 0))
  have cG : Continuous G := cg.comp (continuous_apply 0)
  have bound (y : Fin 1 → S → ℝ) (_ : ∀ a i, 0 ≤ y a i) : |G y| ≤ C :=
    bd _ (fun _ => le_max_right _ _)
  have l := kernel_limit G cG.measurable cG.continuousWithinAt bound mu nn iu lim
  change Tendsto _ _ (𝓝 (b (f z))) at l
  rw [eq _ zp] at l
  refine l.congr' (Eventually.of_forall fun j => ?_)
  have mp := measurePreserving_eval (fun _ : Fin 1 => μ) 0
  have m := (cg.measurable.comp (mu j)).aestronglyMeasurable (μ := μ)
  have ae : (fun x => b (f (u j x))) =ᵐ[μ] (fun x => b (u j x)) :=
    (nn j).mono fun _ hx => congrArg b (eq _ hx)
  have mm : AEStronglyMeasurable (fun x => b (f (u j x)))
      ((Measure.pi fun _ : Fin 1 => μ).map (fun y => y 0)) := by
    rw [mp.map_eq]
    exact m
  refine (integral_map mp.measurable.aemeasurable mm).symm.trans ?_
  rw [mp.map_eq]
  exact integral_congr_ae ae

end SpatialRDAttractor.Entry
