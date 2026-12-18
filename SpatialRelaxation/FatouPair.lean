module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace SpatialRDAttractor

variable {ι X Y : Type*} {l : Filter ι}

/-- Superadditivity of the lower limit, including infinite values. -/
theorem ennreal_liminf_add (u v : ι → ℝ≥0∞) (l : Filter ι) :
    liminf u l + liminf v l ≤ liminf (fun i => u i + v i) l := by
  let B (w : ι → ℝ≥0∞) : Set ℝ≥0∞ := {a | ∀ᶠ i in l, a ≤ w i}
  have ne (w : ι → ℝ≥0∞) : Nonempty (B w) :=
    ⟨⟨0, Eventually.of_forall fun _ => bot_le⟩⟩
  change sSup (B u) + sSup (B v) ≤ sSup (B (fun i => u i + v i))
  rw [sSup_eq_iSup' (B u), sSup_eq_iSup' (B v), ENNReal.iSup_add]
  refine iSup_le fun a => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun b => le_sSup ?_
  have ha : ∀ᶠ i in l, a.val ≤ u i := a.property
  have hb : ∀ᶠ i in l, b.val ≤ v i := b.property
  exact (ha.and hb).mono fun _ h => add_le_add h.1 h.2

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [l.IsCountablyGenerated]

/-- Fatou comparison with a real-valued sequence of nonnegative integrands. -/
theorem fatou_ofReal {f : ι → X → ℝ} {F : X → ℝ≥0∞}
    (hf : ∀ i, Integrable (f i) μ) (hn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x)
    (hl : ∀ᵐ x ∂μ, F x ≤ liminf (fun i => ENNReal.ofReal (f i x)) l) :
    (∫⁻ x, F x ∂μ) ≤ liminf (fun i => ENNReal.ofReal (∫ x, f i x ∂μ)) l := by
  have eq (i : ι) := ofReal_integral_eq_lintegral_ofReal (hf i) (hn i)
  simp_rw [eq]
  exact (lintegral_mono_ae hl).trans (lintegral_liminf_le'
    (f := fun i x => ENNReal.ofReal (f i x)) (fun i => (hf i).aemeasurable.ennreal_ofReal))

/-- Fatou for a sum of integrals over two different spaces. Only their
sum has to converge. The two target functions may take infinite values. -/
theorem fatouPair [l.NeBot] {f : ι → X → ℝ} {g : ι → Y → ℝ}
    {F : X → ℝ≥0∞} {G : Y → ℝ≥0∞} {L : ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) ν)
    (hfn : ∀ i, ∀ᵐ x ∂μ, 0 ≤ f i x) (hgn : ∀ i, ∀ᵐ y ∂ν, 0 ≤ g i y)
    (hF : ∀ᵐ x ∂μ, F x ≤ liminf (fun i => ENNReal.ofReal (f i x)) l)
    (hG : ∀ᵐ y ∂ν, G y ≤ liminf (fun i => ENNReal.ofReal (g i y)) l)
    (conv : Tendsto (fun i => (∫ x, f i x ∂μ) + (∫ y, g i y ∂ν)) l (𝓝 L)) :
    (∫⁻ x, F x ∂μ) + (∫⁻ y, G y ∂ν) ≤ ENNReal.ofReal L := by
  refine (add_le_add (fatou_ofReal hf hfn hF) (fatou_ofReal hg hgn hG)).trans
    ((ennreal_liminf_add _ _ _).trans ?_)
  apply le_of_eq
  apply Tendsto.liminf_eq
  refine (ENNReal.tendsto_ofReal conv).congr' (Eventually.of_forall fun i => ?_)
  exact ENNReal.ofReal_add (integral_nonneg_of_ae (hfn i)) (integral_nonneg_of_ae (hgn i))

end SpatialRDAttractor
