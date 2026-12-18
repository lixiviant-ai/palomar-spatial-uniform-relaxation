module

public import SpatialRelaxation.EulerCellSobolev
public import SpatialRelaxation.EulerCellSum

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

theorem euler_cell_vector {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {τ T K : ℝ}
    {u : ℝ × (Fin n → ℝ) → ℝ} {g : Fin n → ℝ × (Fin n → ℝ) → ℝ}
    (tp : 0 < τ) (j : ℕ) (jt : ((j:ℝ)+1)*τ ≤ T)
    (hu : MemLp u 2 (cylMeasure U T))
    (hg : ∀ k, MemLp (g k) 2 (cylMeasure U T))
    (h : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), SobolevGradient (domainMeasure U)
      (fun x => u (t,x)) (fun x k => g k (t,x)))
    (b : ∀ᵐ z ∂cylMeasure U T, |u z| ≤ K) :
    SobolevGradient (domainMeasure U) (eulerCell (gridCell τ j) u)
      (fun x k => eulerCell (gridCell τ j) (g k) x) ∧
    ∀ᵐ x ∂domainMeasure U, |eulerCell (gridCell τ j) u x| ≤ K := by
  let s := gridCell τ j
  have ms : MeasurableSet s := measurableSet_Ico
  have sub : s ⊆ Ico 0 T := Ico_subset_Ico (by positivity) jt
  have size : volume.real s = τ := by
    unfold s gridCell
    rw [Real.volume_real_Ico_of_le (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right tp.le)]
    ring
  have sp : 0 < volume.real s := size.symm ▸ tp
  have rt : volume.restrict s ≤ volume.restrict (Ico 0 T) := Measure.restrict_mono sub le_rfl
  have rc : (volume.restrict s).prod (domainMeasure U) ≤ cylMeasure U T :=
    Measure.prod_mono rt le_rfl
  refine ⟨euler_cell_sobolev (g := fun z k => g k z) ms sp (hu.mono_measure rc)
    (fun k => (hg k).mono_measure rc) (ae_mono rt h),?_⟩
  let _ : IsFiniteMeasure (volume.restrict s) := by unfold s gridCell; infer_instance
  have swap : ∀ᵐ z ∂(domainMeasure U).prod (volume.restrict s), |u z.swap| ≤ K :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ae_mono rc b)
  filter_upwards [Measure.ae_ae_of_ae_prod swap] with x hx
  change |(volume.real s)⁻¹ * ∫ t in s, u (t,x)| ≤ K
  rw [abs_mul,abs_of_pos (inv_pos.mpr sp),inv_mul_le_iff₀ sp]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) hx

end SpatialRDAttractor.Entry
