module

public import SpatialRelaxation.MoserEnvelope
public import SpatialRelaxation.MoserCoordinate
public import SpatialRelaxation.MoserContinuous

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo hi R C D ε ρ : ℝ}

/-- Supremum decay on the full tail. Separate continuity suffices
for the pointwise conclusion and the smoothing constant is uniform
over trajectories with the same range bound and envelope. -/
theorem bounded_sup_decay [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (rp : 0 < R)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i)
    (dp : 0 < D) (ep : 0 < ε) (ρp : 0 < ρ) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (B : ℝ), 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
    (∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂domainMeasure U, ‖f.u t x‖ ≤ R) →
    f.HasEnvelope U q ρ k C D ε →
    (∀ i t, 1 ≤ t → ContinuousOn (fun x => f.u t x i) U) →
    (∀ i x, x ∈ U → ContinuousOn (fun t => f.u t x i) (Ici (1:ℝ))) →
    ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, ∀ i,
      |f.u t x i-q i| ≤ M*(ε*((1+t)^k*exp (-ρ*t))) := by
  let _ := domainProbability op bd ne
  obtain ⟨M,mp,tail⟩ := moser_envelope (C := C) hn op bd ne lip hq rp hl hh hd dp ep ρp k
  refine ⟨M,mp,?_⟩
  intro B hb f h z a ub env space time t ht x hx i
  let F := fun r : ℝ => M*(ε*((1+r)^k*exp (-ρ*r)))
  let g := fun r y => |f.u r y i-q i| - F r
  have sp (r : ℝ) (hr : 1 ≤ r) : ContinuousOn (g r) U :=
    ((space i r hr).sub continuousOn_const).abs.sub continuousOn_const
  have cf : Continuous F := by unfold F; fun_prop
  have tm (y) (hy : y ∈ U) : ContinuousOn (fun r => g r y) (Ici (1:ℝ)) :=
    ((time i y hy).sub continuousOn_const).abs.sub cf.continuousOn
  apply sub_nonpos.mp
  refine moser_continuous op bd sp tm ?_ t ht x hx
  filter_upwards [tail B hb f h z a ub env,ub] with r e u hr
  have pr := zero_lt_one.trans_le hr
  have mu : Measurable (f.u r) := h.data.mu.comp (measurable_const.prodMk measurable_id)
  have fp : 0 ≤ F r := by unfold F; positivity
  filter_upwards [moser_coordinate mu (u pr) fp (e hr)] with y hy
  exact sub_nonpos.mpr (hy i)

end SpatialRDAttractor.Entry
