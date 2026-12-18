module

public import SpatialRelaxation.SelectorScreen

@[expose] public section

open MeasureTheory Real Set Filter
open SpatialBarrier.Entry (assemble)
open SpatialBarrier (outer)

namespace SpatialRDAttractor.Entry

variable {S L Ω : Type*} [Fintype S] [Fintype L] [MeasurableSpace Ω] {n : ℕ}

/-- Every slot has the same marginal, so the weighted correction contributes
exactly one copy of the single-point integral. -/
private theorem correction_marginal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Fin n → ℝ) (mass : ∑ i, a i = 1) (g : Ω → ℝ) (ig : Integrable g μ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    Integrable (fun y => ∑ i, a i * g (y i)) ν ∧
    (∫ y, ∑ i, a i * g (y i) ∂ν) = ∫ x, g x ∂μ := by
  intro ν
  have mp (i : Fin n) : MeasurePreserving (fun y => y i) ν μ :=
    measurePreserving_eval (fun _ : Fin n => μ) i
  have int (i : Fin n) : Integrable (fun y : Fin n → Ω => a i * g (y i)) ν :=
    (((mp i).integrable_comp ig.aestronglyMeasurable).mpr ig).const_mul _
  have eq (i : Fin n) : (∫ y, g (y i) ∂ν) = ∫ x, g x ∂μ := by
    have am : AEStronglyMeasurable g (ν.map (fun y => y i)) := by
      rw [(mp i).map_eq]
      exact ig.aestronglyMeasurable
    exact (integral_map (mp i).measurable.aemeasurable am).symm.trans (by rw [(mp i).map_eq])
  refine ⟨integrable_finsetSum _ (fun i _ => int i),?_⟩
  rw [integral_finsetSum _ (fun i _ => int i)]
  simp only [integral_const_mul,eq,← Finset.sum_mul,mass,one_mul]

/-- Split the normalized cap into its bounded measurable product kernel
and a single spatial correction. The denominator controls the correction
uniformly over every nonnegative measurable profile. -/
theorem averagedCap_split (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : ℝ)
    (a : Fin n → ℝ) (f : L → (Fin n → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ)
    (χ H : L → (Fin n → S → ℝ) → ℝ) (J : (Fin n → S → ℝ) → ℝ)
    {C : ℝ} {u : Ω → S → ℝ}
    (mass : ∑ i, a i = 1)
    (hf : ∀ l v, (∀ i j, 0 ≤ v i j) → f l v = χ l v * outer δ (H l v))
    (mj : Measurable J)
    (agree : ∀ v, (∀ i j, 0 ≤ v i j) → J v = ∑ l, χ l v * capValue δ (H l v))
    (bound : ∀ v, (∀ i j, 0 ≤ v i j) → |J v| ≤ 5)
    (cb : ContinuousOn b (Ici 0)) (bb : ∀ x, 0 ≤ x → |b x| ≤ C)
    (mu : Measurable u) (nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    let F := fun y => J (u ∘ y)
    Integrable F ν ∧ Integrable (fun x => b (u x)) μ ∧
    Integrable (fun y => assemble a f b (u ∘ y)) ν ∧
    averagedCap μ δ a f b u = (∫ y, F y ∂ν) - (∫ x, b (u x) ∂μ) / (1+|log δ|) ∧
    (4*C ≤ 1+|log δ| → (∫ y, F y ∂ν) - 1/4 ≤ averagedCap μ δ a f b u) := by
  intro ν F
  let G := fun y : Fin n → Ω => ∑ i, a i * b (u (y i))
  let T := 1+|log δ|
  have tp : 0 < T := by unfold T; positivity
  have cone : ∀ᵐ y ∂ν, ∀ i j, 0 ≤ u (y i) j :=
    eventually_all.mpr fun i => (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae nn
  have mv : Measurable (fun y : Fin n → Ω => u ∘ y) :=
    Measurable.of_eval fun i => mu.comp (measurable_pi_apply i)
  have fi : Integrable F ν := by
    refine (integrable_const (5:ℝ)).mono' (mj.comp mv).aestronglyMeasurable ?_
    filter_upwards [cone] with y hy
    exact (Real.norm_eq_abs _).le.trans (bound _ hy)
  have bi : Integrable (fun x => b (u x)) μ := by
    refine (integrable_const C).mono'
      (SpatialBarrier.Correction.coneMeasurable cb mu.aestronglyMeasurable nn) ?_
    filter_upwards [nn] with x hx
    exact (Real.norm_eq_abs _).le.trans (bb _ hx)
  obtain ⟨gi,marg⟩ := correction_marginal μ a mass _ bi
  have form : (fun y => assemble a f b (u ∘ y)) =ᵐ[ν] fun y => -T * F y + G y := by
    filter_upwards [cone] with y hy
    change (∑ l, f l (u ∘ y)) + G y = -T * J (u ∘ y) + G y
    rw [agree (u ∘ y) hy,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hf l (u ∘ y) hy]
    change χ l (u ∘ y) * outer δ (H l (u ∘ y)) =
      -T * (χ l (u ∘ y) * (-(outer δ (H l (u ∘ y))) / T))
    field_simp
  have split : averagedCap μ δ a f b u = (∫ y, F y ∂ν) - (∫ x, b (u x) ∂μ) / T := by
    unfold averagedCap
    rw [integral_congr_ae form,integral_add (fi.const_mul _) gi,integral_const_mul]
    change -(-T * (∫ y, F y ∂ν) + (∫ y, G y ∂ν)) / T = _
    rw [show (∫ y, G y ∂ν) = ∫ x, b (u x) ∂μ from marg]
    field_simp
    ring
  refine ⟨fi,bi,((fi.const_mul (-T)).add gi).congr form.symm,split,?_⟩
  intro small
  rw [split]
  apply sub_le_sub_left
  apply (div_le_iff₀ tp).mpr
  have upper : (∫ x, b (u x) ∂μ) ≤ ∫ _ : Ω, C ∂μ :=
    integral_mono_ae bi (integrable_const _) (nn.mono fun x hx => (le_abs_self _).trans (bb _ hx))
  rw [integral_const,probReal_univ,one_smul] at upper
  unfold T
  linarith only [upper,small]

end SpatialRDAttractor.Entry
