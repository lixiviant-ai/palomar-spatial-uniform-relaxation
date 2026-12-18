module

public import SpatialRelaxation.EulerGraph
public import SpatialRelaxation.EulerSliceLimit
public import SpatialRelaxation.EulerSobolevClosed

@[expose] public section
open MeasureTheory Filter Set Topology
namespace SpatialRDAttractor.Entry

theorem cylGraph_closed {n : ℕ} (U : Set (Fin n → ℝ)) (T : ℝ)
    [IsProbabilityMeasure (domainMeasure U)] : IsClosed (cylGraph U T) := by
  refine IsSeqClosed.isClosed fun f v hf hv => ?_
  have lim (i : Option (Fin n)) : Tendsto (fun j => f j i) atTop (𝓝 (v i)) :=
    ((show Continuous (fun y : CylJet U T => y i) by fun_prop).tendsto v).comp hv
  obtain ⟨σ,_,ae⟩ := euler_slice_limit (fun j i => f j i) (fun i => v i) lim
  have slices (i : Option (Fin n)) :
      ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), MemLp (fun x => v i (t,x)) 2 (domainMeasure U) := by
    have h := (Lp.memLp (v i)).integrable_sq
    unfold cylMeasure at h
    filter_upwards [h.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((Lp.stronglyMeasurable (v i)).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr ht
  simp only [cylGraph,mem_ofPred_eq] at hf ⊢
  filter_upwards [ae,ae_all_iff.mpr slices,ae_all_iff.mpr hf] with t ht hs hg
  exact euler_sobolev_closed (fun j => hg (σ j)) (hs none) (fun i => hs (some i))
    (ht none) (fun i => ht (some i))

end SpatialRDAttractor.Entry
