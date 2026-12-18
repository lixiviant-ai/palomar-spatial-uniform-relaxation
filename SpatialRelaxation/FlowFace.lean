module

public import SpatialRelaxation.FlowRealize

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

/-- The face and the resident floor are fixed before any local barrier
parameters. Only regular times are needed in this selection. -/
theorem face :
    ∃ z ∈ h.limits, ∃ Z : Finset S, Z.Nonempty ∧
      (∀ i ∈ Z, z i = 0) ∧ (∀ i ∉ Z, 0 < z i) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ y ∈ h.limits, (∑ i ∈ Z, y i) < δ → ∀ j ∉ Z, δ ≤ y j) ∧
        ∃ M : ℕ, ∀ j ≥ M, ∀ t, h.valid j t → (M:ℝ) ≤ t →
          (∑ i ∈ Z, h.mean j t i) ≤ δ → ∀ k ∉ Z, δ ≤ h.mean j t k := by
  have state (z) (hz : z ∈ h.limits) := (h.realize op bd conn lip hq hl hz).1
  obtain ⟨z,hz,Z,ne,zero,pos⟩ := selectMinimalFace (m := fun i y => y i)
    (h.nonempty_limits op bd conn lip hq hl)
    (fun y hy => (state y hy).1) (fun y hy => (state y hy).2.2.2.2.2)
  refine ⟨z,hz,Z,ne,zero,pos z hz (Finset.sum_eq_zero zero),?_⟩
  refine residentFloor (m := fun i y => y i) (u := h.mean) (Q := fun j => {t | h.valid j t})
    ?_ ?_ (fun i => continuous_apply i) ?_ pos
  · intro s a hs ha hv
    obtain ⟨σ,y,mono,mem,_,l⟩ := h.extract op bd conn lip hq hl hs ha hv
    exact ⟨y,mem,σ,mono,h.mean_limit op bd conn hq (s := s ∘ σ) (a := a ∘ σ)
      (fun j => hv (σ j)) l⟩
  · intro y hy
    obtain ⟨_,s,a,hs,ha,hv,l⟩ := h.realize op bd conn lip hq hl hy
    exact ⟨s,a,hs,ha,hv,h.mean_limit op bd conn hq hv l⟩
  · intro j t ht i
    exact integral_nonneg_of_ae (((h.reg j).nn t (show h.valid j t from ht).1).mono
      fun _ hx => hx i)

/-- A full-measure refinement chosen after the face has been fixed
preserves every limit. Shift endpoints to the left by less than one and
use the unit-interval estimate for the moments. -/
theorem realize_refined {z : S → ℝ} (hz : z ∈ h.limits)
    {Q : ℕ → Set ℝ} (full : ∀ j, ∀ᵐ t : ℝ, 0 < t → t ∈ Q j) :
    ∃ (s : ℕ → ℕ) (b : ℕ → ℝ), Tendsto s atTop atTop ∧ Tendsto b atTop atTop ∧
      (∀ j, h.valid (s j) (b j)) ∧ (∀ j, b j ∈ Q (s j)) ∧
      ∀ i, Tendsto (fun j => ∫ x, |(h.g (s j)).u (b j) x i - z i| ∂domainMeasure U)
        atTop (𝓝 0) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨state,s,a,hs,ha,hv,l⟩ := h.realize op bd conn lip hq hl hz
  have pick (j) : ∃ b, h.valid (s j) b ∧ b ∈ Q (s j) ∧ a j ∈ Ioc b (b+1) := by
    have hp := (h.reg _).positive _ (hv j).1
    have e := max_lt hp (sub_lt_self (a j) zero_lt_one)
    obtain ⟨b,⟨lb,ub⟩,d,q⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr e).ne'
      (ae_restrict_of_ae (((h.reg (s j)).full).and (full (s j))))
    have bp := lt_of_le_of_lt (le_max_left _ _) lb
    exact ⟨b,⟨d bp,(add_le_add_left ub.le 1).trans (hv j).2⟩,q bp,ub,
      (sub_le_iff_le_add.mp ((le_max_right _ _).trans lb.le))⟩
  choose b vb qb ab using pick
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [ha.eventually (eventually_ge_atTop (M+1))] with j hj
    exact le_of_add_le_add_right (hj.trans (ab j).2)
  obtain ⟨δ,hd,tiny,loss⟩ := h.tail.units (fun j => (h.reg j).toEnergyTimes) hs hb
    (fun j => (h.reg _).positive _ (vb j).1) (fun j => (vb j).2)
  have mv (j) (t : ℝ) : Measurable ((h.g (s j)).u t) :=
    (h.ad (s j)).data.mu.comp (measurable_const.prodMk measurable_id)
  refine ⟨s,b,hs,hb,vb,qb,?_⟩
  refine moment_back (u := fun j => (h.g (s j)).u (a j))
    (v := fun j => (h.g (s j)).u (b j)) h.sm h.kg h.rng h.one hq.1 state (fun j => mv j _)
    (fun j => entropy_integrable_coord hq.1 (mv j _).aemeasurable
      ((h.reg _).nn _ (hv j).1) ((h.reg _).fin _ (hv j).1)) l
    (fun j => mv j _) (fun j => (h.reg _).nn _ (vb j).1)
    (fun j => (h.reg _).fin _ (vb j).1) (fun j => (h.reg _).bound _ (vb j).1) ?_
  intro k
  obtain ⟨C,_,bound⟩ := moment_variation (U := U) hq hl hi B h.sm h.kg k
  have van : Tendsto (fun j => C * (δ j + √(δ j))) atTop (𝓝 0) := by
    simpa using (tiny.add tiny.sqrt).const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun j =>
    bound (h.ad _) (h.reg _) (vb j).1 (hv j).1 (ab j) (hd j) (loss j)) van

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
