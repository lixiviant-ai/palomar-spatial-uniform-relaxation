module

public import SpatialRelaxation.NeumannFormEnergy
public import SpatialRelaxation.SobolevZero

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

/-- The closure adds no nonzero vertical vectors. In particular the
energy is determined by the L² class of the function. -/
theorem form_injective {n : ℕ} {U : Set (Fin n → ℝ)} (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) : Function.Injective (formInclusion U) := by
  have ker (v : neumannForm U) (hv : formInclusion U v = 0) : v = 0 := by
    have a : v.val.fst =ᵐ[domainMeasure U] (fun _ => (0:ℝ)) := by
      rw [← formInclusion_apply,hv]
      exact Lp.coeFn_zero ℝ 2 (domainMeasure U)
    have h := (mem_neumannForm_iff (v := v.val) (a := fun x i => v.val.snd i x)
      a (fun _ => ae_eq_refl _)).mp v.property
    have b (i : Fin n) : ∀ᵐ x ∂domainMeasure U, v.val.snd i x = 0 :=
      (h.zeroSet op bd ne measurable_const i).mono fun _ hx => hx rfl
    have z : (∫ x, ∑ i, (v.val.snd i x)^2 ∂domainMeasure U) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_all_iff.mpr b] with x hx
      simp [hx]
    have eq := form_norm_sq v
    rw [hv,norm_zero,z,add_zero] at eq
    exact norm_eq_zero.mp (sq_eq_sq₀ (norm_nonneg _) le_rfl |>.mp eq)
  intro v w h
  exact sub_eq_zero.mp (ker (v-w) (by rw [map_sub,h,sub_self]))

end SpatialRDAttractor.Entry
