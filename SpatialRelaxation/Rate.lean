module

public import SpatialRelaxation.Weak
public import SpatialRelaxation.Equilibrium

/-! Quadratic control of the weak rate for a measurable tensor field.
The rescaling proof is adapted from Part02 of the conservative companion. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

private theorem quadraticGrowth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (scale : ∀ p : E, ∀ s : ℝ, v (s • p) = v 0 + s^2 * (v p - v 0))
    {C : ℝ} (hC : 0 ≤ C) (small : ∀ p, ‖p‖ ≤ 1 → |v p| ≤ C) (p : E) :
    |v p| ≤ 5 * C * (1 + ‖p‖^2) := by
  let s : ℝ := 1 + ‖p‖
  have hs : 0 < s := by unfold s; positivity
  let q := s⁻¹ • p
  have hq : ‖q‖ ≤ 1 := by
    rw [show q = s⁻¹ • p from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (inv_mul_le_iff₀ hs).mpr (by unfold s; linarith)
  have eq : s • q = p := smul_inv_smul₀ hs.ne' p
  have h0 := small 0 (by simp)
  have hsub : |v q - v 0| ≤ 2 * C := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (small q hq)).1, (abs_le.mp (small q hq)).2,
      (abs_le.mp h0).1, (abs_le.mp h0).2]
  have hsq : s^2 ≤ 2 * (1 + ‖p‖^2) := by unfold s; nlinarith [sq_nonneg (‖p‖ - 1)]
  have h := scale q s
  rw [eq] at h
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
  have hmul := mul_le_mul hsq hsub (abs_nonneg _) (by positivity)
  nlinarith only [h0, hmul, mul_nonneg hC (sq_nonneg ‖p‖)]

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    (N : Network S E) (φ : (S → ℝ) → ℝ)

theorem rate_scale (z : S → ℝ) (A : S → Fin n → Fin n → ℝ)
    (p : Fin n → S → ℝ) (s : ℝ) :
    rate N φ z (s • p) A = rate N φ z 0 A + s^2 * (rate N φ z p A - rate N φ z 0 A) := by
  have h (k : Fin n) : gradient z (s • p) k = s • gradient z p k := by
    funext i
    simp only [gradient, Pi.smul_apply, smul_eq_mul]
    ring
  have hd (k : Fin n) : diffusion A (gradient z (s • p)) k =
      s • diffusion A (gradient z p) k := by
    funext i
    simp only [diffusion, h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h0 : gradient z (0 : Fin n → S → ℝ) = 0 := by ext; simp [gradient]
  unfold rate
  rw [h0]
  simp only [hd]
  simp [h, map_smul, ← mul_assoc, ← Finset.mul_sum]
  ring

theorem continuous_rate (sm : ContDiff ℝ ∞ φ) :
    Continuous (fun x : (S → ℝ) × (Fin n → S → ℝ) × (S → Fin n → Fin n → ℝ) =>
      rate N φ x.1 x.2.1 x.2.2) := by
  have sm' : ContDiff ℝ 2 φ := sm.of_le (WithTop.coe_le_coe.mpr
    (show (2 : ENat) ≤ ⊤ from le_top))
  have c1 : ContDiff ℝ 1 (fderiv ℝ φ) := sm'.fderiv_right (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (c1.fderiv_right (m := 0) (by norm_num)).continuous
  unfold rate
  refine ((c1.continuous.comp continuous_fst).clm_apply
    (N.continuousField.comp continuous_fst)).sub ?_
  refine continuous_finsetSum _ fun k _ => ?_
  refine ((c2.comp continuous_fst).clm_apply ?_).clm_apply ?_
  · unfold gradient
    fun_prop
  · unfold diffusion gradient
    fun_prop

/-- Uniformity over matrices is essential when the coefficients vary across
space, time and members of the family. -/
theorem rate_bound (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : S → ℝ) (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ),
      ‖A‖ ≤ M → |rate N φ z p A| ≤ C * (1 + ‖p‖^2) := by
  have hl := IsCompact.prod kg ((isCompact_closedBall (0 : Fin n → S → ℝ) 1).prod
    (isCompact_closedBall (0 : S → Fin n → Fin n → ℝ) M))
  obtain ⟨B,hb⟩ := hl.exists_bound_of_continuousOn (continuous_rate N φ sm).continuousOn
  refine ⟨5 * |B|, by positivity, ?_⟩
  intro z p A ha
  refine quadraticGrowth (fun v => rate N φ z v A) (rate_scale N φ z A) (abs_nonneg B) ?_ p
  intro v hv
  by_cases hz : z ∈ tsupport (fderiv ℝ φ)
  · have b := hb (z,v,A) ⟨hz, by simpa [Metric.mem_closedBall] using hv,
      by simpa [Metric.mem_closedBall] using ha⟩
    exact (Real.norm_eq_abs _).symm.le.trans (b.trans (le_abs_self B))
  · have zero : fderiv ℝ φ z = 0 := notMem_tsupport_iff_eventuallyEq.mp hz |>.self_of_nhds
    simp [rate, fderiv_of_notMem_tsupport ℝ hz, zero]

end SpatialRDAttractor.Entry
