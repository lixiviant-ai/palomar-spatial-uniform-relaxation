module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Interval bounds for weak tests, adapted from the Apache-2.0 companion
Spatial.Part12. -/

@[expose] public section

open MeasureTheory Filter Topology
namespace SpatialBarrier

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']

structure TestStep (ν : Measure Y) (m : Measure X) (a b : Y → ℝ) (r : X → ℝ) (C : ℝ) : Prop where
  left : Integrable a ν
  right : Integrable b ν
  rate : Integrable r m
  bound : (∫ y, b y ∂ν)-(∫ y, a y ∂ν) ≤ (∫ x, r x ∂m)+C

namespace TestStep
variable {ν : Measure Y} {m : Measure X} {ν' : Measure Y'} {m' : Measure X'}
    {a b : Y → ℝ} {r : X → ℝ} {C : ℝ}

theorem lift (h : TestStep ν m a b r C) {f : Y' → Y} {g : X' → X}
    (hf : MeasurePreserving f ν' ν) (hg : MeasurePreserving g m' m) :
    TestStep ν' m' (a ∘ f) (b ∘ f) (r ∘ g) C := by
  refine ⟨(hf.integrable_comp h.left.aestronglyMeasurable).mpr h.left,
    (hf.integrable_comp h.right.aestronglyMeasurable).mpr h.right,
    (hg.integrable_comp h.rate.aestronglyMeasurable).mpr h.rate,?_⟩
  have l : AEStronglyMeasurable a (ν'.map f) := hf.map_eq.symm ▸ h.left.aestronglyMeasurable
  have u : AEStronglyMeasurable b (ν'.map f) := hf.map_eq.symm ▸ h.right.aestronglyMeasurable
  have z : AEStronglyMeasurable r (m'.map g) := hg.map_eq.symm ▸ h.rate.aestronglyMeasurable
  simp only [Function.comp_apply]
  rw [← integral_map hf.measurable.aemeasurable u,← integral_map hf.measurable.aemeasurable l,
    ← integral_map hg.measurable.aemeasurable z,hf.map_eq,hg.map_eq]
  exact h.bound

theorem combine {I : Type*} [Fintype I] (u v : I → Y → ℝ) (s : I → X → ℝ)
    (D w : I → ℝ) (p : ∀ i, 0 ≤ w i) (h : ∀ i, TestStep ν m (u i) (v i) (s i) (D i)) :
    TestStep ν m (fun y => ∑ i, w i*u i y) (fun y => ∑ i, w i*v i y)
      (fun x => ∑ i, w i*s i x) (∑ i, w i*D i) := by
  have l (i) := (h i).left.const_mul (w i)
  have b (i) := (h i).right.const_mul (w i)
  have r (i) := (h i).rate.const_mul (w i)
  refine ⟨integrable_finsetSum _ (fun i _ => l i),integrable_finsetSum _ (fun i _ => b i),
    integrable_finsetSum _ (fun i _ => r i),?_⟩
  rw [integral_finsetSum _ (fun i _ => b i),integral_finsetSum _ (fun i _ => l i),
    integral_finsetSum _ (fun i _ => r i),← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [integral_const_mul,← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (h i).bound (p i)

end TestStep
end SpatialBarrier
