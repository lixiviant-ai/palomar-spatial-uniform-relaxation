module

public import SpatialRelaxation.SobolevPass
public import SpatialRelaxation.SobolevClip
public import SpatialRelaxation.SobolevParts

/-! Interior testing after composition with a bounded C¹ scalar function. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {v ψ : (Fin n → ℝ) → ℝ} {w : (Fin n → ℝ) → Fin n → ℝ}

theorem coordInt [IsFiniteMeasure (domainMeasure U)]
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (k : Fin n) :
    Integrable (fun x => coordGradient ψ x k) (domainMeasure U) := by
  have c : Continuous (fun x => coordGradient ψ x k) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  exact c.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ (Pi.single k 1))

theorem clipParts [IsFiniteMeasure (domainMeasure U)]
    (op : IsOpen U) (bd : Bornology.IsBounded U)
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (sub : tsupport ψ ⊆ U)
    (k : Fin n) (iw : Integrable (fun x => w x k) (domainMeasure U))
    {f : ℕ → (Fin n → ℝ) → ℝ} (sm : ∀ j, ContDiff ℝ 1 (f j))
    (pt : ∀ᵐ x ∂domainMeasure U, Tendsto (fun j => f j x) atTop (𝓝 (v x)))
    (dv : Tendsto (fun j => ∫ x, |coordGradient (f j) x k - w x k| ∂domainMeasure U)
      atTop (𝓝 0))
    (iv : ∀ j, Integrable (fun x => coordGradient (f j) x k) (domainMeasure U))
    (m : ℕ) :
    (∫ x, ψ x * deriv (zeroClip m) (v x) * w x k ∂domainMeasure U) =
      -(∫ x, zeroClip m (v x) * coordGradient ψ x k ∂domainMeasure U) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hs.continuous
  have c := (zeroClip_smooth m).continuous_deriv le_rfl
  have lhs := varyingFactor (b := fun j x => ψ x * deriv (zeroClip m) (f j x))
    (c := fun x => ψ x * deriv (zeroClip m) (v x)) (C := B) iw iv dv
    (fun j => (hs.continuous.mul (c.comp (sm j).continuous)).aestronglyMeasurable)
    (fun j x => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (zeroClip_slope _ _)).trans
        ((Real.norm_eq_abs _).symm.le.trans (hB x)))
    (pt.mono fun x hx => (c.continuousAt.tendsto.comp hx).const_mul (ψ x))
  have rhs := boundedFactor (b := fun j x => zeroClip m (f j x))
    (c := fun x => zeroClip m (v x)) (C := 2) (coordInt (U := U) hs hk k)
    (fun j => ((zeroClip_smooth m).continuous.comp (sm j).continuous).aestronglyMeasurable)
    (fun j x => zeroClip_bound _ _)
    (pt.mono fun _ hx => (zeroClip_smooth m).continuous.continuousAt.tendsto.comp hx)
  apply tendsto_nhds_unique lhs
  refine rhs.neg.congr' (Eventually.of_forall fun j => ?_)
  have eq := smoothParts op bd ((zeroClip_smooth m).comp (sm j)) hs hk sub k
  have chain (x) : coordGradient (zeroClip m ∘ f j) x k =
      deriv (zeroClip m) (f j x) * coordGradient (f j) x k := by
    unfold coordGradient
    rw [(((zeroClip_smooth m).differentiable (by simp) (f j x)).hasDerivAt.comp_hasFDerivAt x
      ((sm j).differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  dsimp only
  simpa only [chain, Function.comp_apply, mul_assoc,
    mul_comm (coordGradient ψ _ k)] using eq.symm

end SpatialRDAttractor.Entry
