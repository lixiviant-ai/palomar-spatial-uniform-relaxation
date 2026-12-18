module

public import SpatialRelaxation.FlowStrip

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

variable {γ : ℝ}
namespace Failure
variable (h : Failure U N q lo hi B γ)
variable (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo)

include op bd conn lip hq hl


/-- A relative neighborhood in the nonnegative cone suffices even when
every component of the limiting constant vanishes. -/
theorem plateau (Z : Finset S) (r : ℝ) (P : Set (S → ℝ)) {η : ℝ} (he : 0 < η)
    (near : ∀ z ∈ h.limits, BoundaryState N q B h.ε z →
      (∑ i ∈ Z, z i) ≤ r → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ v : S → ℝ, (∀ i, 0 ≤ v i) → (∑ i, |v i - z i|) < ρ → v ∈ P) :
    ∃ M : ℕ, ∀ j ≥ M, ∀ t, h.valid j t → (M:ℝ) ≤ t →
      (∑ i ∈ Z, h.mean j t i) ≤ r →
      (domainMeasure U).real {x | (h.g j).u t x ∉ P} < η := by
  let _ := domainProbability op bd conn.nonempty
  let bad := fun j t => (domainMeasure U).real {x | (h.g j).u t x ∉ P}
  suffices gap : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ j ≥ M, ∀ t, h.valid j t → (M:ℝ) ≤ t →
      (∑ i ∈ Z, h.mean j t i) ∈ Icc 0 r → δ ≤ η - bad j t by
    obtain ⟨δ,dp,M,good⟩ := gap
    refine ⟨M,fun j jm t vt tm small => sub_pos.mp (dp.trans_le (good j jm t vt tm ⟨?_,small⟩))⟩
    exact Finset.sum_nonneg fun i _ => integral_nonneg_of_ae
      (((h.reg j).nn t vt.1).mono fun _ hx => hx i)
  apply h.strip_gap op bd conn lip hq hl Z 0 r (fun j t => η - bad j t)
  intro z mem state strip s a valid' lim
  obtain ⟨ρ,rp,inside⟩ := near z mem state strip.2
  refine ⟨η,he,?_⟩
  have total : Tendsto (fun j => ∑ i, ∫ x, |(h.g (s j)).u (a j) x i - z i| ∂domainMeasure U)
      atTop (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ (fun i _ => lim i)
  have lose : Tendsto (fun j => bad (s j) (a j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_)
      (show Tendsto (fun j => (∑ i, ∫ x, |(h.g (s j)).u (a j) x i - z i| ∂domainMeasure U) / ρ)
        atTop (𝓝 0) by simpa using total.div_const ρ)
    let u := (h.g (s j)).u (a j)
    have mu : Measurable u := (h.ad _).data.mu.comp (measurable_const.prodMk measurable_id)
    have nn := (h.reg _).nn _ (valid' j).1
    have int (i) : Integrable (fun x => |u x i - z i|) (domainMeasure U) :=
      ((entropy_integrable_coord hq.1 mu.aemeasurable nn
        ((h.reg _).fin _ (valid' j).1) i).sub (integrable_const _)).abs
    have sub : {x | u x ∉ P} ≤ᵐ[domainMeasure U] {x | ρ ≤ ∑ i, |u x i - z i|} := by
      filter_upwards [nn] with x hx
      exact fun no => le_of_not_gt fun lt => no (inside _ hx lt)
    rw [le_div_iff₀ rp,mul_comm]
    refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)) rp.le).trans ?_
    have b := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => abs_nonneg (u x i - z i))
      (integrable_finsetSum Finset.univ fun i _ => int i) ρ
    rw [integral_finsetSum _ fun i _ => int i] at b
    exact b
  simpa using (tendsto_const_nhds (x := η)).sub lose

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
