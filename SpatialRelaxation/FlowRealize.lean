module

public import SpatialRelaxation.FlowLimits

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

theorem nonempty_limits : h.limits.Nonempty := by
  let s := fun j : ℕ => j + 2
  have pick (j : ℕ) : ∃ t : ℝ, (j:ℝ) < t ∧ h.valid (s j) t := by
    obtain ⟨t,ht,mem⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_one (j:ℝ))).ne'
      (ae_restrict_of_ae (h.reg (s j)).full)
    refine ⟨t,ht.1,mem ((Nat.cast_nonneg j).trans_lt ht.1),?_⟩
    simp only [s,Nat.cast_add,Nat.cast_ofNat]
    linarith [ht.2]
  choose t gt valid using pick
  have ts : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun j => Nat.le_add_right j 2) tendsto_id
  have tt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun j => (gt j).le) tendsto_natCast_atTop_atTop
  obtain ⟨_,z,_,mem,_⟩ := h.extract op bd conn lip hq hl ts tt valid
  exact ⟨z,mem⟩

/-- Diagonal realization turns convergence of the means into convergence
of the profiles, using the compactness theorem on a further subsequence. -/
theorem realize {z : S → ℝ} (hz : z ∈ h.limits) :
    BoundaryState N q B h.ε z ∧
    ∃ (s : ℕ → ℕ) (a : ℕ → ℝ), Tendsto s atTop atTop ∧ Tendsto a atTop atTop ∧
      (∀ j, h.valid (s j) (a j)) ∧
      ∀ i, Tendsto (fun j => ∫ x, |(h.g (s j)).u (a j) x i - z i| ∂domainMeasure U)
        atTop (𝓝 0) := by
  have pick (m : ℕ) : ∃ j t, h.valid j t ∧ (m:ℝ) ≤ t ∧
      dist (h.mean j t) z < 1/((m:ℝ)+1) := by
    obtain ⟨y,⟨j,t,v,late,rfl⟩,e⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hz m)
      (1/((m:ℝ)+1)) (by positivity)
    exact ⟨j,t,v,late,by rwa [dist_comm]⟩
  choose s a hv late close using pick
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    change j ≤ s j
    exact Nat.cast_le (α := ℝ) |>.mp
      ((late j).trans ((le_add_of_nonneg_right zero_le_one).trans (hv j).2))
  have ha := tendsto_atTop_mono late tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun j => h.mean (s j) (a j)) atTop (𝓝 z) := by
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (close j).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨σ,y,mono,_,state,l⟩ := h.extract op bd conn lip hq hl hs ha hv
  have eq := tendsto_nhds_unique (lim.comp mono.tendsto_atTop)
    (h.mean_limit op bd conn hq (s := s ∘ σ) (a := a ∘ σ) (fun j => hv (σ j)) l)
  subst y
  exact ⟨state,s ∘ σ,a ∘ σ,hs.comp mono.tendsto_atTop,ha.comp mono.tendsto_atTop,
    fun j => hv (σ j),l⟩

theorem compact_limits : IsCompact h.limits := by
  have closed : IsClosed h.limits := isClosed_iInter fun _ => isClosed_closure
  have box : IsCompact {z : S → ℝ | ∀ i, z i ∈ Icc 0 (meanCeiling q B)} :=
    isCompact_pi_infinite (s := fun _ : S => Icc 0 (meanCeiling q B)) (fun _ => isCompact_Icc)
  apply box.of_isClosed_subset closed
  intro z hz
  have state := (h.realize op bd conn lip hq hl hz).1
  exact fun i => ⟨state.1 i,state.2.1 i⟩

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
