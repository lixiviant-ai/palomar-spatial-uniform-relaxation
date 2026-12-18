module

public import SpatialRelaxation.EulerCapFlux

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- With unit diffusivity the cutoff flux equals the spatial derivative
of the composition. This gives its square integrability on the cylinder. -/
theorem euler_cap_gradient_mem {n : ℕ} {U : Set (Fin n → ℝ)} {T : ℝ}
    {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}
    {v : ℝ × (Fin n → ℝ) → S → ℝ} {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (mv : Measurable v)
    (mg : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T)) (k : Fin n) :
    MemLp (fun z => fderiv ℝ φ (v z) (gradient (v z) (fun l i => g i z l) k))
      2 (cylMeasure U T) := by
  classical
  refine (capFlux_mem (fun _ => 1) sm kg mv mg k).ae_eq (Filter.Eventually.of_forall fun z => ?_)
  let r := gradient (v z) (fun l i => g i z l) k
  have e : r = ∑ i, r i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change capFlux (fun _ => 1) φ v g k z = fderiv ℝ φ (v z) r
  rw [e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,one_mul]
  unfold r gradient
  ring

end SpatialRDAttractor.Entry
