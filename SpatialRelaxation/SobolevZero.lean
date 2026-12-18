module

public import SpatialRelaxation.SobolevTest
public import SpatialRelaxation.SobolevApprox

/-! Locality at the zero level of a Sobolev function. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {w : (Fin n → ℝ) → Fin n → ℝ}

/-- The gradient of a Sobolev function vanishes almost everywhere on its zero set.
The scalar clips tend to zero while their derivatives detect that set. -/
theorem SobolevGradient.zeroSet (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (mv : Measurable v)
    (h : SobolevGradient (domainMeasure U) v w) (k : Fin n) :
    ∀ᵐ x ∂domainMeasure U, v x = 0 → w x k = 0 := by
  let _ := domainProbability op bd ne
  obtain ⟨f,sm,pt,dv,iv⟩ := h.approx
  let a := fun x => if v x = 0 then (1:ℝ) else 0
  let g := fun x => a x * w x k
  have iw := (h.2.1 k).integrable (by norm_num)
  have ig : Integrable g (domainMeasure U) := by
    have e : g = {x | v x = 0}.indicator (fun x => w x k) := by
      ext x
      by_cases z : v x = 0 <;> simp [g,a,Set.indicator,z]
    rw [e]
    exact iw.indicator (measurableSet_eq_fun mv measurable_const)
  have id (ψ : (Fin n → ℝ) → ℝ) (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
      (sub : tsupport ψ ⊆ U) : (∫ x, ψ x • g x ∂domainMeasure U) = 0 := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hs.continuous
    have l := boundedFactor (a := fun x => w x k)
      (b := fun m x => ψ x * deriv (zeroClip m) (v x))
      (c := fun x => ψ x * a x) (C := B) iw
      (fun m => (hs.continuous.measurable.mul
        (((zeroClip_smooth m).continuous_deriv le_rfl).measurable.comp mv)).aestronglyMeasurable)
      (fun m x => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (zeroClip_slope _ _)).trans
          ((Real.norm_eq_abs _).symm.le.trans (hB x)))
      (Eventually.of_forall fun x => (zeroClip_slope_limit (v x)).const_mul (ψ x))
    have r := boundedFactor (b := fun m x => zeroClip m (v x))
      (c := fun _ => 0) (C := 2) (coordInt (U := U) hs hk k)
      (fun m => ((zeroClip_smooth m).continuous.measurable.comp mv).aestronglyMeasurable)
      (fun m x => zeroClip_bound _ _) (Eventually.of_forall fun x => zeroClip_limit (v x))
    have eq := tendsto_nhds_unique l (r.neg.congr' (Eventually.of_forall fun m =>
      (clipParts op bd hs hk sub k iw sm pt (dv k) (fun j => iv j k) m).symm))
    simpa only [g,smul_eq_mul,mul_assoc,zero_mul,integral_zero,neg_zero] using eq
  have hz := op.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (ig.locallyIntegrable.locallyIntegrableOn U) id
  filter_upwards [domainSupport op,hz] with x hx he
  intro e
  simpa [g,a,e] using he hx

end SpatialRDAttractor.Entry
