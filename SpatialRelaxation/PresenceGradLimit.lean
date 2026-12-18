module

public import SpatialRelaxation.PresenceFamily
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Passing from the presence gradient estimate to a summable subsequence
of integrated majorants. No measurability assumption on the gradient
expression itself is needed for this step. -/

@[expose] public section

open Real Filter Topology MeasureTheory

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E Y : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ} [MeasurableSpace Y] {ν : Measure Y}

theorem summable_majorant_subseq {g : ℕ → Y → ℝ}
    (hn : ∀ j, ∀ᵐ y ∂ν, 0 ≤ g j y)
    (ht : Tendsto (fun j => ∫ y, g j y ∂ν) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Summable (fun j => ∫ y, g (s j) y ∂ν) := by
  have he : ∀ j : ℕ, ∀ᶠ k in atTop, (∫ y, g k y ∂ν) < (1/2 : ℝ)^j :=
    fun j => ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, hs, hb⟩ := extraction_forall_of_eventually he
  refine ⟨s, hs, ?_⟩
  exact Summable.of_nonneg_of_le (fun j => integral_nonneg_of_ae (hn (s j)))
    (fun j => (hb j).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))

namespace PresenceFamily

variable (w : PresenceFamily N n hi i)

theorem level_top : Tendsto (fun j => logLevel (w.K j) (w.δ j)) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro j
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((le_mul_of_one_le_right (by positivity) (w.mpos j)).trans (w.cost j))

/-- Vanishing integrated majorants for the gradients of the spatial tests.
The rate functions may have either sign and need only converge in integral. -/
theorem gradient_majorants {z : Y → S → ℝ} {p : Y → Fin n → S → ℝ}
    {r : ℕ → Y → ℝ} {a : ℝ} (hlo : 0 < lo)
    (hp : Integrable (fun y => ‖p y‖^2) ν) (hr : ∀ j, Integrable (r j) ν)
    (ht : Tendsto (fun j => ∫ y, r j y ∂ν) atTop (𝓝 a))
    (hb : ∀ j, ∀ᵐ y ∂ν, shellFirst (w.f j) (z y) (gradient (z y) (p y)) ≤
      2 * (w.C * (log (w.H j) / w.H j) * ‖p y‖^2) +
      4 / (lo * logLevel (w.K j) (w.δ j)) * r j y) :
    ∃ g : ℕ → Y → ℝ, (∀ j, Integrable (g j) ν) ∧
      (∀ j, ∀ᵐ y ∂ν, 0 ≤ g j y) ∧
      (∀ j, ∀ᵐ y ∂ν, shellFirst (w.f j) (z y) (gradient (z y) (p y)) ≤ g j y) ∧
      Tendsto (fun j => ∫ y, g j y ∂ν) atTop (𝓝 0) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ Summable (fun j => ∫ y, g (s j) y ∂ν) := by
  let c := fun j => w.C * (log (w.H j) / w.H j)
  let d := fun j => 4 / (lo * logLevel (w.K j) (w.δ j))
  let g := fun j y => 2 * (c j * ‖p y‖^2) + d j * r j y
  have hg (j) : Integrable (g j) ν :=
    ((hp.const_mul (c j)).const_mul 2).add ((hr j).const_mul (d j))
  have hn (j) : ∀ᵐ y ∂ν, 0 ≤ g j y := by
    filter_upwards [hb j] with y hy
    exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hy
  have hc : Tendsto c atTop (𝓝 0) := by
    have hh : Tendsto (fun j => log (w.H j) / w.H j) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w.top
    simpa only [mul_zero] using hh.const_mul w.C
  have hd : Tendsto d atTop (𝓝 0) := (w.level_top.const_mul_atTop hlo).const_div_atTop 4
  have he (j) : (∫ y, g j y ∂ν) = 2 * (c j * ∫ y, ‖p y‖^2 ∂ν) + d j * ∫ y, r j y ∂ν := by
    unfold g
    rw [integral_add ((hp.const_mul (c j)).const_mul 2) ((hr j).const_mul (d j))]
    simp only [integral_const_mul]
  have lim : Tendsto (fun j => ∫ y, g j y ∂ν) atTop (𝓝 0) := by
    simp_rw [he]
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hc.mul_const (∫ y, ‖p y‖^2 ∂ν)).const_mul 2).add (hd.mul ht)
  exact ⟨g, hg, hn, hb, lim, summable_majorant_subseq hn lim⟩

end PresenceFamily
end SpatialRDAttractor.Entry

