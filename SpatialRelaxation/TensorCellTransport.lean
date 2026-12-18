module

public import SpatialRelaxation.EulerCellSum

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Averaging the velocity over a full time cell preserves its cancellation
against any integrable spatial vector field. -/
theorem tensor_cell_transport {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {Z : ℝ}
    {b : ℝ × (Fin n → ℝ) → Fin n → ℝ} (mb : Measurable b)
    {τ : ℝ} (tp : 0 < τ) (j : ℕ)
    (hb : ∀ᵐ z ∂(volume.restrict (gridCell τ j)).prod (domainMeasure U), ∀ k, |b z k| ≤ Z)
    (v : Fin n → (Fin n → ℝ) → ℝ) (iv : ∀ k, Integrable (v k) (domainMeasure U))
    (zero : ∀ᵐ t ∂volume.restrict (gridCell τ j),
      (∑ k, ∫ x, b (t,x) k * v k x ∂domainMeasure U) = 0) :
    (∑ k, ∫ x, eulerCell (gridCell τ j) (fun z => b z k) x * v k x ∂domainMeasure U) = 0 := by
  let s := gridCell τ j
  let _ : IsFiniteMeasure (volume.restrict s) := by unfold s gridCell; infer_instance
  have width : volume.real s = τ := by
    unfold s gridCell
    rw [Real.volume_real_Ico_of_le (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right tp.le)]
    ring
  let G := fun k t => ∫ x, b (t,x) k * v k x ∂domainMeasure U
  have ip (k) : Integrable (fun z => b z k * v k z.2)
      ((volume.restrict s).prod (domainMeasure U)) :=
    ((iv k).comp_snd _).bdd_mul (c := Z)
      ((measurable_pi_apply k).comp mb).aestronglyMeasurable (hb.mono fun _ hz => hz k)
  have ig (k) (_ : k ∈ Finset.univ) : Integrable (G k) (volume.restrict s) :=
    (ip k).integral_prod_left
  have eq (k) : (∫ x, eulerCell s (fun z => b z k) x * v k x ∂domainMeasure U) =
      τ⁻¹ * ∫ t in s, G k t := by
    unfold G
    rw [← integral_prod _ (ip k),integral_prod_symm _ (ip k),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [eulerCell,width,integral_mul_const,mul_assoc]
  have z : (∫ t in s, ∑ k, G k t) = 0 :=
    (integral_congr_ae (show (fun t => ∑ k, G k t) =ᵐ[volume.restrict s] fun _ => 0
      from zero)).trans (integral_zero _ _)
  rw [Finset.sum_congr rfl (fun k _ => eq k),← Finset.mul_sum,← integral_finsetSum _ ig,z,mul_zero]

end SpatialRDAttractor.Entry
