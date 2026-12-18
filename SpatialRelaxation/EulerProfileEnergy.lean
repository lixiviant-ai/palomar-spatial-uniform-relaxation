module

public import SpatialRelaxation.EulerPair
public import SpatialRelaxation.EulerGap

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ}

namespace EulerProfile
noncomputable def energy (v : EulerProfile U S) (q : S → ℝ) :=
  ∫ x, entropy q (v.val x) ∂domainMeasure U

theorem energy_nonneg (v : EulerProfile U S) (hq : ∀ i, 0 < q i) :
    0 ≤ v.energy q := by
  apply integral_nonneg_of_ae
  filter_upwards [v.box.choose_spec] with x hx
  exact Finset.sum_nonneg fun i _ => rel_nonneg (hx i).1 (hq i)

theorem parts [IsFiniteMeasure (domainMeasure U)] (v : EulerProfile U S)
    (hq : ∀ i, 0 < q i) :
    Integrable (fun x => entropy q (v.val x)) (domainMeasure U) ∧
    v.energy q = ∑ i, ∫ x, rel (q i) (v.val x i) ∂domainMeasure U := by
  have ir (i : S) : Integrable (fun x => rel (q i) (v.val x i)) (domainMeasure U) := by
    have m : Measurable (fun x => v.val x i) := (measurable_pi_apply i).comp v.meas
    simpa only [add_zero] using euler_rel_int m (v.box.choose_spec.mono fun _ h => h i) (hq i) 0
  exact ⟨integrable_finsetSum _ fun i _ => ir i,integral_finsetSum _ fun i _ => ir i⟩

theorem react [IsFiniteMeasure (domainMeasure U)] (v : EulerProfile U S)
    (hq : ∀ i, 0 < q i) {F : (S → ℝ) → S → ℝ} (ct : Continuous F)
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ F z i) ∧ entropy q (F z) ≤ entropy q z) :
    ∃ w : EulerProfile U S, w.val = F ∘ v.val ∧ w.energy q ≤ v.energy q := by
  obtain ⟨K,hK⟩ := v.box
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => K)).exists_bound_of_continuousOn
    ct.continuousOn
  have b : ∀ᵐ x ∂domainMeasure U, ∀ i, F (v.val x) i ∈ Icc (0:ℝ) L := by
    filter_upwards [hK] with x hx i
    exact ⟨(law _ (fun j => (hx j).1)).1 i,(le_abs_self _).trans
      ((norm_le_pi_norm (F (v.val x)) i).trans (hL _ ⟨fun j => (hx j).1,fun j => (hx j).2⟩))⟩
  let w : EulerProfile U S := ⟨F ∘ v.val,ct.measurable.comp v.meas,L,b⟩
  refine ⟨w,rfl,integral_mono_ae (w.parts hq).1 (v.parts hq).1 ?_⟩
  filter_upwards [hK] with x hx
  exact (law (v.val x) (fun j => (hx j).1)).2
end EulerProfile
end SpatialRDAttractor.Entry
