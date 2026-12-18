module

public import SpatialRelaxation.NeumannLinear

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi : ℝ}

private theorem join_errors {x r a y M P e : ℝ}
    (h : |x-(r-y)| ≤ M*e) (g : |r-a| ≤ P*e) : |x-(a-y)| ≤ (M+P)*e := by
  rw [add_mul]
  refine (abs_sub_le _ (r-y) _).trans (add_le_add h ?_)
  rwa [sub_sub_sub_cancel_right]

set_option maxHeartbeats 800000 in
/-- Modal equations before the constant block is projected onto the
compatibility space. The coefficients and errors are simultaneous over
species. The same cutoff works for every mode and solution. -/
theorem modal_system (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo) (lh : lo ≤ hi)
    (b : NeumannBasis U) :
    ∃ χ : (S → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (χ =ᶠ[𝓝 q] 1) ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
      ∀ j : b.ι, ∃ C : S → ℝ, (∀ i, 0 < C i) ∧
      ∀ (d : S → ℝ), (∀ k, d k ∈ Icc lo hi) →
      ∀ (B : ℝ), 0 ≤ B → ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      let y₀ := modeVector b j q χ f.initial
      ∃ V : S → ℝ → ℝ,
        (∀ i T, 0 < T → IntervalIntegrable (V i) volume 0 T) ∧
        (∀ i T, 0 < T → AbsolutelyContinuousOnInterval (primitive (y₀ i) (V i)) 0 T) ∧
        ∀ᵐ t : ℝ, 0 < t →
          let y := fun i => primitive (y₀ i) (V i) t
          modeVector b j q χ (f.u t) = y ∧
          ∀ i, |V i t - (N.reactionOp q y i - b.μ j*d i*y i)| ≤
            C i*(f.energy U q t + ∫ x, ‖f.p t x‖^2 ∂domainMeasure U) := by
  let _ := domainProbability op bd ne
  obtain ⟨χ,sc,kc,hc,bounds,evo⟩ := cut_evolution op bd ne lip hq hl lh b
  refine ⟨χ,sc,kc,hc,bounds,?_⟩
  intro j
  obtain ⟨L,lp,he⟩ := b.bounded op bd ne lip j
  choose M mp law using fun i => evo i j
  choose P pp work using fun i => projected_cost b j lp he hq sc kc hc i hi
  refine ⟨fun i => M i + P i,fun i => add_pos (mp i) (pp i),?_⟩
  intro d hd B hb f h zero diag y₀
  choose V iv ac eq using fun i => law i d hd B hb f h zero diag
  refine ⟨V,iv,ac,?_⟩
  have slices (i : S) := h.modal_slices op bd ne hq (hl.trans_le lh) hb zero
    (smooth_coordinate q sc kc i).1 (smooth_coordinate q sc kc i).2
  rw [diag] at slices
  filter_upwards [ae_all_iff.mpr eq,ae_all_iff.mpr slices] with t et st tp
  let y := fun i => primitive (y₀ i) (V i) t
  have ey : modeVector b j q χ (f.u t) = y := funext fun i => (et i tp).1
  refine ⟨ey,?_⟩
  intro i
  obtain ⟨nn,grad,ie,ip,ir,_⟩ := st i tp
  have r := work i _ (elliptic_diagonal n hl lh hd).norm_le (f.u t) (f.p t) nn grad ie ip ir
  rw [ey] at r
  exact join_errors (et i tp).2 r

end SpatialRDAttractor.Entry

