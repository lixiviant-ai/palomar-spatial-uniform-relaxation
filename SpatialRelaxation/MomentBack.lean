module

public import SpatialRelaxation.BoundarySlice
public import SpatialRelaxation.MomentTests
public import SpatialRelaxation.MomentUncut

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {S E X : Type*} [Fintype S] [MeasurableSpace X]
    {N : Network S E} {μ : Measure X} [IsProbabilityMeasure μ]
    {q z : S → ℝ} {B e : ℝ}

/-- The earlier endpoint only needs an entropy bound. Variation of the
finite collection of test means transfers L¹ convergence back to it. -/
theorem moment_back {ζ : (S → ℝ) → ℝ} {u v : ℕ → X → S → ℝ}
    (sm : ContDiff ℝ ∞ ζ) (kg : HasCompactSupport ζ)
    (rng : ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → ζ x ∈ Icc (0:ℝ) 1)
    (one : ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ meanCeiling q B) → ζ x = 1)
    (hq : ∀ i, 0 < q i) (hz : BoundaryState N q B e z)
    (mu : ∀ j, Measurable (u j)) (iu : ∀ j i, Integrable (fun x => u j x i) μ)
    (l : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0))
    (mv : ∀ j, Measurable (v j)) (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ v j x i)
    (fin : ∀ j, Integrable (fun x => entropy q (v j x)) μ)
    (bound : ∀ j, (∫ x, entropy q (v j x) ∂μ) ≤ B)
    (diff : ∀ k, Tendsto (fun j => (∫ x, momentTest ζ k (u j x) ∂μ) -
      (∫ x, momentTest ζ k (v j x) ∂μ)) atTop (𝓝 0)) :
    ∀ i, Tendsto (fun j => ∫ x, |v j x i - z i| ∂μ) atTop (𝓝 0) := by
  have lim (k) : Tendsto (fun j => ∫ x, momentTest ζ k (v j x) ∂μ) atTop
      (𝓝 (momentTest ζ k z)) := by
    simpa only [sub_zero,sub_sub_cancel] using
      (moment_mean_limit sm kg mu iu l k).sub (diff k)
  have ez := one z hz.1 hz.2.1
  intro i
  have ir (j) := rel_coord_integrable hq (mv j) (nn j) (fin j) i
  have b (j) : (∫ x, rel (q i) (v j x i) ∂μ) ≤ B := by
    refine le_trans (integral_mono_ae (ir j) (fin j) ?_) (bound j)
    filter_upwards [nn j] with x hx
    exact Finset.single_le_sum (f := fun k => rel (q k) (v j x k))
      (fun k _ => rel_nonneg (hx k) (hq k)) (Finset.mem_univ i)
  refine uncut_limit (v := fun j x => v j x i) (c := fun j x => ζ (v j x))
    (hq i) (hz.1 i) (fun j => (measurable_pi_apply i).comp (mv j))
    (fun j => (nn j).mono fun _ hx => hx i)
    (fun j => entropy_integrable_coord hq (mv j).aemeasurable (nn j) (fin j) i)
    ir b (fun j => sm.continuous.measurable.comp (mv j))
    (fun j => (nn j).mono fun _ hx => rng _ hx) ?_ ?_ ?_ ?_
  · simpa only [momentTest,ez] using lim none
  · simpa only [momentTest,ez,one_mul] using lim (some (i,false))
  · simpa only [momentTest,ez,one_mul] using lim (some (i,true))
  intro j
  obtain ⟨hs,hk⟩ := moment_regular sm kg (some (i,true))
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hs.continuous
  exact (integrable_const M).mono' (hs.continuous.measurable.comp (mv j)).aestronglyMeasurable
    (ae_of_all _ fun x => hM (v j x))

end SpatialRDAttractor.Entry

