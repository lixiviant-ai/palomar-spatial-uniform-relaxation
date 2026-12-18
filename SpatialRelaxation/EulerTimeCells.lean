module

public import SpatialRelaxation.EulerGrid
public import SpatialRelaxation.EulerCellSum
public import SpatialRelaxation.EulerSampleLift

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Integrating the forward nodal slope against the next value cancels
the cell length. The left endpoint contributes a separate pairing. -/
theorem euler_time_cells {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {τ T : ℝ}
    (tp : 0 < τ) (m : ℕ) (mt : (m:ℝ)*τ = T)
    {a v : ℕ → (Fin n → ℝ) → ℝ}
    (ma : ∀ j, MemLp (a j) 2 (domainMeasure U))
    (mv : ∀ j, MemLp (v j) 2 (domainMeasure U)) :
    (∫ x, v 0 x * a 0 x + ∑ j ∈ Finset.range m, v (j+1) x*(a (j+1) x-a j x)
        ∂domainMeasure U) = (∫ x, v 0 x * a 0 x ∂domainMeasure U) +
      ∫ z, ((a (⌊z.1/τ⌋₊+1) z.2-a ⌊z.1/τ⌋₊ z.2)/τ) *
        v (⌊z.1/τ⌋₊+1) z.2 ∂cylMeasure U T := by
  have i₀ : Integrable (fun x => v 0 x * a 0 x) (domainMeasure U) :=
    (mv 0).integrable_mul (ma 0)
  have i₁ : Integrable (fun x => ∑ j ∈ Finset.range m,
      v (j+1) x*(a (j+1) x-a j x)) (domainMeasure U) :=
    integrable_finsetSum _ fun j _ => (mv (j+1)).integrable_mul ((ma (j+1)).sub (ma j))
  have a₀ := (euler_sample_lift tp m mt ma).1
  have a₁ := (euler_sample_lift tp m mt (w := fun j => a (j+1)) fun j => ma (j+1)).1
  have v₁ := (euler_sample_lift tp m mt (w := fun j => v (j+1)) fun j => mv (j+1)).1
  let G := fun z : ℝ × (Fin n → ℝ) =>
    ((a (⌊z.1/τ⌋₊+1) z.2-a ⌊z.1/τ⌋₊ z.2)/τ) * v (⌊z.1/τ⌋₊+1) z.2
  have ig : Integrable G ((volume.restrict (Ico 0 T)).prod (domainMeasure U)) := by
    simp only [G,div_eq_mul_inv]
    exact ((a₁.sub a₀).mul_const τ⁻¹).integrable_mul v₁
  rw [integral_add i₀ i₁]
  apply congrArg (_ + ·)
  change _ = ∫ z, G z ∂((volume.restrict (Ico 0 T)).prod (domainMeasure U))
  rw [integral_prod_symm _ ig,← mt]
  apply integral_congr_ae
  filter_upwards with x
  let F := fun j => ((a (j+1) x-a j x)/τ) * v (j+1) x
  change _ = ∫ t in Ico (0:ℝ) ((m:ℝ)*τ), F ⌊t/τ⌋₊
  rw [euler_grid tp F m,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  rw [← mul_assoc,mul_div_cancel₀ _ tp.ne',mul_comm]

end SpatialRDAttractor.Entry
