module

public import SpatialRelaxation.TranslationPair
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
open MeasureTheory Filter Set Topology Metric
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}

/-- An integrable field with vanishing distributional derivative agrees
with each sufficiently small translate almost everywhere on interior balls. -/
theorem WeakConstant.translations (h : WeakConstant U f) (hf : Integrable f volume)
    (op : IsOpen U) (x : Fin n → ℝ) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Fin n → ℝ, ‖v‖ < r →
      ∀ᵐ y ∂volume.restrict (ball x r), f (y + v) = f y := by
  obtain ⟨R,hR,b⟩ := Metric.isOpen_iff.mp op x hx
  let r := R/3
  have sub : ball x (3*r) ⊆ U := by
    rw [show 3*r = R by unfold r; ring]
    exact b
  refine ⟨r,by unfold r; positivity,?_⟩
  intro v hv
  have hg : Integrable (fun y => f (y + v)) volume := hf.comp_add_right v
  have hz : ∀ᵐ y ∂volume, y ∈ ball x r → f (y + v) - f y = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun y => f (y + v) - f y)
      ((hg.sub hf).locallyIntegrable.locallyIntegrableOn _) ?_
    intro ψ hs hk su
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hs.continuous
    have a := hg.bdd_mul hs.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have c := hf.bdd_mul hs.continuous.aestronglyMeasurable (ae_of_all _ hB)
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub a c,sub_eq_zero]
    rw [← integral_add_right_eq_self (fun y => ψ y * f (y + v)) (-v)]
    simpa only [neg_add_cancel_right,add_neg_cancel_right,add_assoc,neg_add_cancel,add_zero]
      using h.pair hf sub (show ‖-v‖ < r by simpa using hv) hs hk su
  apply (ae_restrict_iff' measurableSet_ball).mpr
  exact hz.mono fun _ hy m => sub_eq_zero.mp (hy m)

end SpatialRDAttractor.Entry
