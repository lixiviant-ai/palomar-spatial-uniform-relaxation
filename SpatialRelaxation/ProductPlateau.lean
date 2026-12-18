module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

/-! Lower bounds from a common plateau of a multipoint test. -/

@[expose] public section

open MeasureTheory Set
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {G : Set X} {η : ℝ}

/-- At most the sum of the marginal exceptional probabilities is lost.
The conclusion also holds for the empty family of samples. -/
theorem product_good (k : ℕ) (mg : MeasurableSet G) (bad : μ.real Gᶜ < η) :
    1 - k * η ≤ (Measure.pi (fun _ : Fin k => μ)).real {x | ∀ i, x i ∈ G} := by
  let ν := Measure.pi (fun _ : Fin k => μ)
  let B : Fin k → Set (Fin k → X) := fun i => Function.eval i ⁻¹' Gᶜ
  have bm (i : Fin k) : MeasurableSet (B i) := mg.compl.preimage (measurable_pi_apply i)
  have pb (i : Fin k) : ν.real (B i) ≤ η := by
    have mp := measurePreserving_eval (fun _ : Fin k => μ) i
    have e : ν (B i) = μ Gᶜ := mp.measure_preimage mg.compl.nullMeasurableSet
    rw [measureReal_def, e]
    exact bad.le
  have bound : ν.real (⋃ i, B i) ≤ k * η := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => pb i)).trans (le_of_eq ?_))
    simp
  have eq : {x : Fin k → X | ∀ i, x i ∈ G} = (⋃ i, B i)ᶜ := by
    ext x
    simp [B]
  rw [eq,probReal_compl_eq_one_sub (MeasurableSet.iUnion bm)]
  exact sub_le_sub_left bound 1

/-- A nonnegative test retaining three quarters of its plateau on every
good tuple has mean at least one half. -/
theorem product_plateau {k : ℕ} (mg : MeasurableSet G) (bad : μ.real Gᶜ < η)
    (small : k * η ≤ 1/4) {f : (Fin k → X) → ℝ}
    (fi : Integrable f (Measure.pi (fun _ : Fin k => μ)))
    (fnn : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), 0 ≤ f x)
    (plat : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => μ), (∀ i, x i ∈ G) → 3/4 ≤ f x) :
    1/2 ≤ ∫ x, f x ∂Measure.pi (fun _ : Fin k => μ) := by
  let ν := Measure.pi (fun _ : Fin k => μ)
  let H := {x : Fin k → X | ∀ i, x i ∈ G}
  have hm : MeasurableSet H := by
    rw [show H = ⋂ i, Function.eval i ⁻¹' G by ext; simp [H]]
    exact MeasurableSet.iInter fun i => mg.preimage (measurable_pi_apply i)
  have h : (∫ _ in H, (3/4 : ℝ) ∂ν) ≤ ∫ x in H, f x ∂ν :=
    setIntegral_mono_on_ae (integrableOn_const (measure_ne_top _ _)) fi.integrableOn hm plat
  rw [setIntegral_const,smul_eq_mul] at h
  refine le_trans ?_ (h.trans (setIntegral_le_integral fi fnn))
  have p : 1 - k * η ≤ ν.real H := product_good k mg bad
  linarith only [p,small]

end SpatialRDAttractor.Entry
