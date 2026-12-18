module

public import SpatialRelaxation.FatouPair
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace SpatialRDAttractor.Entry
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- On the zero set of a species the production multiplier grows at least
linearly. Only the full rate plus error has to be integrable. -/
theorem presence_vanish {f : ℕ → Y → ℝ} {y P : Y → ℝ} {L : ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (conv : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 L))
    (low : ∀ᵐ x ∂μ, y x = 0 → 0 ≤ P x ∧ ∀ᶠ j : ℕ in atTop,
      P x ≤ (1 / ((j:ℝ)+1)) * f j x) :
    ∀ᵐ x ∂μ, y x = 0 → P x = 0 := by
  let g := fun (j : ℕ) (x : Y) => (1 / ((j:ℝ)+1)) * f j x
  have hg (j) : Integrable (g j) μ := (hf j).const_mul _
  have hgn (j) : ∀ᵐ x ∂μ, 0 ≤ g j x := (hn j).mono fun _ h => mul_nonneg (by positivity) h
  let F := fun x => liminf (fun j => ENNReal.ofReal (g j x)) atTop
  have hm : AEMeasurable F μ :=
    AEMeasurable.liminf (fun j => (hg j).aemeasurable.ennreal_ofReal)
  have ht : Tendsto (fun j => ∫ x, g j x ∂μ) atTop (𝓝 0) := by
    simp only [g,integral_const_mul]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul conv
  have hz : (∫⁻ x, F x ∂μ) = 0 := by
    have h := fatou_ofReal (F := F) (l := atTop) hg hgn (ae_of_all _ fun _ => le_rfl)
    rw [(ENNReal.tendsto_ofReal ht).liminf_eq, ENNReal.ofReal_zero] at h
    exact le_antisymm h bot_le
  filter_upwards [(lintegral_eq_zero_iff' hm).mp hz,low] with x hx hl hy
  obtain ⟨hp,h⟩ := hl hy
  have b : ENNReal.ofReal (P x) ≤ F x := by
    refine le_trans (Tendsto.liminf_eq (tendsto_const_nhds
      (x := ENNReal.ofReal (P x)) (f := (atTop : Filter ℕ)))).symm.le ?_
    exact liminf_le_liminf (h.mono fun _ hi => ENNReal.ofReal_le_ofReal hi)
  change F x = 0 at hx
  rw [hx] at b
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm b bot_le)) hp

end SpatialRDAttractor.Entry
