module

public import SpatialRelaxation.TensorDriftAlgebra
public import SpatialRelaxation.TensorRootField

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

/-- Expand the first-order diffusion term in the regularized root fields.
The transport term already acts on the cutoff and is left unchanged. -/
theorem tensor_first_root {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi Z τ H : ℝ} (p : TensorPath U N q lo hi Z τ H) (φ : (S → ℝ) → ℝ)
    (a : ℕ → (Fin n → ℝ) → Fin n → ℝ) (T : ℝ) :
    ∀ᵐ z ∂cylMeasure U T,
      tensorFirstPart (p.C ⌊z.1/τ⌋₊) φ (p.g ⌊z.1/τ⌋₊) (a ⌊z.1/τ⌋₊) z.2 =
      (∑ k, ∑ i, ∑ l, p.rootField i z l * ((p.C ⌊z.1/τ⌋₊).A z.2 i k l *
        2 * √(p.profile z i+τ) * a ⌊z.1/τ⌋₊ z.2 k * fderiv ℝ φ (p.profile z) (Pi.single i 1))) -
      ∑ k, (p.C ⌊z.1/τ⌋₊).b z.2 k * a ⌊z.1/τ⌋₊ z.2 k * φ (p.profile z) := by
  filter_upwards [p.cyl_nn T] with z hz
  have eq : p.profile z = (fun i => formInclusion U (p.g ⌊z.1/τ⌋₊ i) z.2) :=
    congrFun (p.pair ⌊z.1/τ⌋₊).1 z.2
  simp only [tensorFirstPart,← eq]
  refine congrArg (fun r : ℝ => r - _) ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have r : 0 < √(p.profile z i+τ) := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hz i) p.tp)
  have e : p.rootField i z l =
      (p.g ⌊z.1/τ⌋₊ i).val.snd l z.2 / (2 * √(p.profile z i+τ)) := rfl
  rw [e]
  field_simp

end SpatialRDAttractor.Entry
