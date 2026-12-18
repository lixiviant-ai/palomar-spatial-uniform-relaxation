module

public import SpatialRelaxation.NeumannFirst

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Remove exceptional spatial sets first, so separate continuity
suffices. On the half-line the boundary point belongs to the closure
of the interior, which includes the initial endpoint in the bound. -/
theorem moser_continuous {n : ℕ} {U : Set (Fin n → ℝ)}
    (op : IsOpen U) (bd : Bornology.IsBounded U)
    {g : ℝ → (Fin n → ℝ) → ℝ}
    (space : ∀ t : ℝ, 1 ≤ t → ContinuousOn (g t) U)
    (time : ∀ x ∈ U, ContinuousOn (fun t => g t x) (Ici (1:ℝ)))
    (bound : ∀ᵐ t : ℝ, 1 ≤ t → ∀ᵐ x ∂domainMeasure U, g t x ≤ 0) :
    ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, g t x ≤ 0 := by
  intro t ht x hx
  have q : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr bd.measure_lt_top.ne
  have cm : Continuous (fun r : ℝ => max r 0) := continuous_id.max continuous_const
  have h : (fun s => max (g s x) 0) =ᵐ[volume.restrict (Ici (1:ℝ))] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae bound,ae_restrict_mem measurableSet_Ici] with s hs hs'
    have e : (fun y => max (g s y) 0) =ᵐ[volume.restrict U] fun _ => 0 := by
      apply (Measure.ae_ennreal_smul_measure_iff q).mp
      exact (hs hs').mono fun _ hy => max_eq_right hy
    exact Measure.eqOn_open_of_ae_eq e op (cm.comp_continuousOn (space s hs'))
      continuousOn_const hx
  have cl : Ici (1:ℝ) ⊆ closure (interior (Ici (1:ℝ))) := by
    rw [interior_Ici,closure_Ioi]
  exact (le_max_left (g t x) 0).trans_eq
    (Measure.eqOn_of_ae_eq h (cm.comp_continuousOn (time x hx)) continuousOn_const cl ht)

end SpatialRDAttractor.Entry

