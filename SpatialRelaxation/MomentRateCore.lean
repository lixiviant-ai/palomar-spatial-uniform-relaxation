module

public import SpatialRelaxation.Average

/-! The root defect controls the field against a compactly supported
differential, uniformly even when the state approaches a boundary face. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry
open Network

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q z : S → ℝ}
    {φ : (S → ℝ) → ℝ}

/-- By complex balance, production is the sum of the flux mismatches
weighted by the destination complexes. -/
theorem fieldMismatch (hq : N.Balanced q) (z : S → ℝ) :
    N.field z = ∑ e, (N.flux q e * (monomial (z/q) (N.src e) - monomial (z/q) (N.dst e))) •
      (fun i => (N.dst e i : ℝ)) := by
  ext i
  simp only [Network.field, Finset.sum_apply, Pi.smul_apply,smul_eq_mul,mul_sub,sub_mul,
    Finset.sum_sub_distrib,N.fluxScale z q hq.1]
  have h := hq.2 (fun a => monomial (z/q) a * (a i : ℝ))
  simp only [← mul_assoc,N.fluxScale z q hq.1] at h
  rw [h]

theorem reaction_square_bound (hq : N.Balanced q)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
      (fderiv ℝ φ z (N.field z))^2 ≤ K * N.rootDefect q z := by
  let c := fun (z : S → ℝ) (e : E) => √(N.flux q e) *
    (√(monomial (z/q) (N.src e)) + √(monomial (z/q) (N.dst e))) *
      fderiv ℝ φ z (fun i => (N.dst e i : ℝ))
  have cc : Continuous (fun z => ∑ e, (c z e)^2) := by
    have dc := sm.continuous_fderiv (by simp)
    unfold c monomial
    simp only [Pi.div_apply]
    fun_prop
  obtain ⟨B,b⟩ := IsCompact.exists_bound_of_continuousOn kg cc.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro z hz
  have dp := N.defectNonneg hq.1 z
  by_cases h : z ∈ tsupport (fderiv ℝ φ)
  · let d := fun e => √(N.flux q e) *
      (√(monomial (z/q) (N.src e)) - √(monomial (z/q) (N.dst e)))
    have p (a : S → ℕ) : 0 ≤ monomial (z/q) a :=
      Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (hz i) (hq.1 i).le) _
    have eq : fderiv ℝ φ z (N.field z) = ∑ e, c z e * d e := by
      rw [fieldMismatch hq, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul,smul_eq_mul]
      unfold c d
      have hsq := sq_sqrt (N.fluxPos hq.1 e).le
      have hs := sq_sqrt (p (N.src e))
      have ht := sq_sqrt (p (N.dst e))
      conv_rhs => ring_nf
      simp only [hsq,hs,ht]
      ring
    have ds : ∑ e, d e ^ 2 = N.rootDefect q z := by
      unfold Network.rootDefect d
      exact Finset.sum_congr rfl fun e _ => by rw [mul_pow,sq_sqrt (N.fluxPos hq.1 e).le]
    rw [eq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ (c z) d).trans ?_
    rw [ds]
    refine mul_le_mul_of_nonneg_right ?_ dp
    have bound := b z h
    rw [Real.norm_eq_abs] at bound
    exact (le_abs_self _).trans (bound.trans (le_abs_self _))
  · have zero : fderiv ℝ φ z = 0 := notMem_tsupport_iff_eventuallyEq.mp h |>.self_of_nhds
    rw [zero,zero_apply, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (abs_nonneg _) dp

/-- The diffusion part is exactly quadratic in the square-root gradients. -/
theorem moment_diffusion_bound (n : ℕ) (N : Network S E)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) (hi : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : S → ℝ) (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ),
      ‖A‖ ≤ hi → |rate N φ z p A - rate N φ z 0 A| ≤ C * ‖p‖^2 := by
  obtain ⟨C,hc,b⟩ := rate_bound (n := n) N φ sm kg hi
  refine ⟨3*C,by positivity,?_⟩
  intro z p A ha
  by_cases h : p = 0
  · simp [h]
  let w := ‖p‖⁻¹ • p
  have w1 : ‖w‖ = 1 := norm_smul_inv_norm h
  have eq := rate_scale N φ z A w ‖p‖
  rw [show ‖p‖ • w = p from smul_inv_smul₀ (norm_ne_zero_iff.mpr h) p] at eq
  have bi := b z w A ha
  have bz := b z 0 A ha
  rw [w1] at bi
  rw [norm_zero] at bz
  rw [eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (3*C)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (sq_nonneg _)
  linarith only [bi,bz]

end SpatialRDAttractor.Entry
