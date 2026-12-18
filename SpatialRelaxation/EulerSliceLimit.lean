module

public import SpatialRelaxation.EulerCylinder
public import SpatialRelaxation.SelectorPolicy

@[expose] public section
open MeasureTheory Filter Set Topology
namespace SpatialRDAttractor.Entry

theorem euler_slice_limit {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T : ℝ} {I : Type*} [Fintype I] (f : ℕ → I → Lp ℝ 2 (cylMeasure U T))
    (v : I → Lp ℝ 2 (cylMeasure U T))
    (lim : ∀ i, Tendsto (fun j => f j i) atTop (𝓝 (v i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), ∀ i,
      Tendsto (fun j => ∫ x, (f (σ j) i (t,x) - v i (t,x))^2 ∂domainMeasure U) atTop (𝓝 0) := by
  let G := fun (j : ℕ) (i : I) z => (f j i z - v i z)^2
  let g := fun (j : ℕ) (t : ℝ) (i : I) => ∫ x, G j i (t,x) ∂domainMeasure U
  let m := volume.restrict (Ico (0:ℝ) T)
  have h (j) (i) : Integrable (G j i) (m.prod (domainMeasure U)) :=
    ((Lp.memLp (f j i)).sub (Lp.memLp (v i))).integrable_sq
  have hi (j) (i) : Integrable (fun t => g j t i) m := (h j i).integral_prod_left
  have eq (j) (i) : (∫ t, |g j t i - (0 : I → ℝ) i| ∂m) = ‖f j i - v i‖^2 := by
    have nn (t) : 0 ≤ g j t i := integral_nonneg fun _ => sq_nonneg _
    simp only [Pi.zero_apply,sub_zero,abs_of_nonneg (nn _)]
    unfold g
    rw [← integral_prod (G j i) (h j i),← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (f j i) (v i)] with z hz
    simp only [Real.inner_apply,hz,Pi.sub_apply,sq,G]
  have near (i) : Tendsto (fun j => ∫ t, |g j t i - (0 : I → ℝ) i| ∂m) atTop (𝓝 0) := by
    simp only [eq]
    simpa using ((lim i).sub (tendsto_const_nhds (x := v i))).norm.pow 2
  obtain ⟨σ,ms,ae⟩ := SpatialBarrier.Network.vectorAlmostEverywhere g 0 hi near
  refine ⟨σ,ms,?_⟩
  filter_upwards [ae] with t ht
  exact tendsto_pi_nhds.mp ht

end SpatialRDAttractor.Entry
