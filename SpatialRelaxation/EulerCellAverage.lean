module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Average a space-time function over the time coordinates in one cell. -/
noncomputable def eulerCell {X : Type*} (s : Set ℝ) (u : ℝ × X → ℝ) (x : X) :=
  (volume.real s)⁻¹ * ∫ t in s, u (t,x)

/-- Squared norm contraction with the time-cell length restored.
Integrating the tangent inequality at the cell mean also handles a
signed test without choosing a pointwise representative of its average. -/
theorem euler_cell_average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {s : Set ℝ} {u : ℝ × X → ℝ} (ms : MeasurableSet s)
    (sp : 0 < volume.real s) (hu : MemLp u 2 ((volume.restrict s).prod μ)) :
    MemLp (eulerCell s u) 2 μ ∧
      volume.real s * (∫ x, (eulerCell s u x)^2 ∂μ) ≤ ∫ z, (u z)^2 ∂((volume.restrict s).prod μ) := by
  have sf : volume s ≠ ⊤ := by
    intro e
    simp [measureReal_def,e] at sp
  let _ : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply' ms,univ_inter]; exact lt_top_iff_ne_top.mpr sf⟩
  have iu := hu.integrable (by norm_num)
  have isq := hu.integrable_sq
  have im : Integrable (eulerCell s u) μ := iu.integral_prod_right.const_mul _
  let F := fun x => ∫ t in s, (u (t,x))^2
  have fi : Integrable F μ := isq.integral_prod_right
  have est : ∀ᵐ x ∂μ, volume.real s * (eulerCell s u x)^2 ≤ F x := by
    filter_upwards [iu.prod_left_ae,isq.prod_left_ae] with x hx hs
    let m := eulerCell s u x
    have e : volume.real s * m = ∫ t in s, u (t,x) := by
      unfold m eulerCell
      exact mul_inv_cancel_left₀ sp.ne' _
    have a : (∫ t in s, 2*m*u (t,x)) ≤ ∫ t in s, (u (t,x))^2 + m^2 := by
      apply integral_mono (hx.const_mul (2*m)) (hs.add (integrable_const (m^2)))
      intro t
      change 2*m*u (t,x) ≤ (u (t,x))^2 + m^2
      nlinarith only [sq_nonneg (u (t,x)-m)]
    rw [integral_const_mul,← e,integral_add hs (integrable_const (m^2)),setIntegral_const,
      smul_eq_mul] at a
    change volume.real s * m^2 ≤ ∫ t in s, (u (t,x))^2
    linarith only [a]
  have isc : Integrable (fun x => (eulerCell s u x)^2) μ := by
    refine (fi.const_mul (volume.real s)⁻¹).mono'
      (by simp only [sq]; exact im.aestronglyMeasurable.mul im.aestronglyMeasurable) ?_
    filter_upwards [est] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (le_inv_mul_iff₀ sp).mpr hx
  refine ⟨(memLp_two_iff_integrable_sq im.aestronglyMeasurable).mpr isc,?_⟩
  rw [← integral_const_mul,integral_prod_symm _ isq]
  exact integral_mono_ae (isc.const_mul _) fi est

end SpatialRDAttractor.Entry
