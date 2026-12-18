module

public import SpatialRelaxation.FlowFailure
public import SpatialRelaxation.ReturnsFace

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

/-- Upper horizon j minus one reserves a unit interval for selection. -/
def valid (j : ℕ) (t : ℝ) : Prop := t ∈ h.D j ∧ t+1 ≤ (j:ℝ)

noncomputable def mean (j : ℕ) (t : ℝ) (i : S) :=
  ∫ x, (h.g j).u t x i ∂domainMeasure U

def limits : Set (S → ℝ) :=
  ⋂ m : ℕ, closure {z | ∃ j t, h.valid j t ∧ (m:ℝ) ≤ t ∧ h.mean j t = z}

variable (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo)

theorem mean_limit (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) {s : ℕ → ℕ} {a : ℕ → ℝ} {z : S → ℝ}
    (hv : ∀ j, h.valid (s j) (a j))
    (l : ∀ i, Tendsto (fun j => ∫ x, |(h.g (s j)).u (a j) x i - z i| ∂domainMeasure U)
      atTop (𝓝 0)) : Tendsto (fun j => h.mean (s j) (a j)) atTop (𝓝 z) := by
  let _ := domainProbability op bd conn.nonempty
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (l i)
  have m : Measurable ((h.g (s j)).u (a j)) :=
    (h.ad (s j)).data.mu.comp (measurable_const.prodMk measurable_id)
  have int := entropy_integrable_coord hq.1 m.aemeasurable
    ((h.reg _).nn _ (hv j).1) ((h.reg _).fin _ (hv j).1) i
  have b := abs_integral_le_integral_abs (μ := domainMeasure U)
    (f := fun x => (h.g (s j)).u (a j) x i - z i)
  rw [integral_sub int (integrable_const _),integral_const,probReal_univ,one_smul] at b
  rw [Real.dist_eq]
  exact b

include op bd conn lip hq hl in
theorem extract {s : ℕ → ℕ} {a : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (ha : Tendsto a atTop atTop) (hv : ∀ j, h.valid (s j) (a j)) :
    ∃ (σ : ℕ → ℕ) (z : S → ℝ), StrictMono σ ∧ z ∈ h.limits ∧ BoundaryState N q B h.ε z ∧
      ∀ i, Tendsto (fun j => ∫ x, |(h.g (s (σ j))).u (a (σ j)) x i - z i| ∂domainMeasure U)
        atTop (𝓝 0) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨δ,hd,tiny,loss⟩ := h.tail.units (fun j => (h.reg j).toEnergyTimes) hs ha
    (fun j => (h.reg _).positive _ (hv j).1) (fun j => (hv j).2)
  obtain ⟨σ,z,mono,hz,l⟩ := compact_unit (g := h.g ∘ s) (D := h.D ∘ s) (a := a)
    (T := h.T ∘ s) op bd conn lip hq hl h.pos h.sm h.kg h.rng h.one
    (fun j => h.ad (s j)) (fun j => h.reg (s j)) (fun j => (hv j).1)
    (fun j => h.endReg (s j)) (fun j => (hv j).2.trans (h.late _))
    (fun j => h.floorE (s j)) hd tiny loss
  refine ⟨σ,z,mono,?_,hz,l⟩
  have m := h.mean_limit op bd conn hq (s := s ∘ σ) (a := a ∘ σ) (fun j => hv (σ j)) l
  apply mem_iInter.mpr
  intro k
  apply isClosed_closure.mem_of_tendsto m
  filter_upwards [(ha.comp mono.tendsto_atTop).eventually (eventually_ge_atTop (k:ℝ))]
    with j hj
  exact subset_closure ⟨s (σ j),a (σ j),hv _,hj,rfl⟩

end Failure
end SpatialFlow
end SpatialRDAttractor.Entry
