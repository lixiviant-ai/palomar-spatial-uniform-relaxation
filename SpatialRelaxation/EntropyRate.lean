module

public import SpatialRelaxation.Curvature
public import SpatialRelaxation.TensorRateBounds

/-! Pointwise estimate before the integration and Fatou steps of Proposition 2.1. -/

@[expose] public section

open Real Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry
open EntropyCutoff

variable {S E : Type*} [Fintype S] [Fintype E] {q : S → ℝ} {N : Network S E}

/-- The dissipation terms have a common sign on the cone, even at zeros. -/
noncomputable def shiftedLoss {n : ℕ} (N : Network S E) (q : S → ℝ) (M ε : ℝ)
    (z : S → ℝ) (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) :=
  slope M (shiftedH q z ε) * (N.dissipation (fun i => z i + ε) q + shiftedGradient A z ε p)

theorem shiftedLoss_nonneg {n : ℕ} {lo hi M ε : ℝ} {z : S → ℝ}
    {A : S → Fin n → Fin n → ℝ} (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i)
    (he : 0 < ε) (ha : Elliptic lo hi A) (p : Fin n → S → ℝ) :
    0 ≤ shiftedLoss N q M ε z p A := by
  have hpos (i : S) : 0 < z i + ε := add_pos_of_nonneg_of_pos (hz i) he
  exact mul_nonneg (slope_range _ _).1 (add_nonneg
    ((N.defectNonneg hq _).trans (N.defectBound hq hpos)) (ha.shiftedGradient_nonneg hz he p))

/-- The shift can be fixed after M and the desired error, before choosing
the state or the tensor. Outside the derivative support the factor is zero. -/
theorem slope_reaction (hq : N.Balanced q) {M η : ℝ} (hm : 0 < M) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
      slope M (shiftedH q z ε) *
        (N.shiftedReaction q z ε + N.dissipation (fun i => z i + ε) q) ≤ η := by
  obtain ⟨B,_,hb⟩ := entropy_box hq.1 (exp (exp (1 + L M)))
  filter_upwards [N.shiftedReaction_uniform B hq hη, self_mem_nhdsWithin] with ε h he
  intro z hz
  rcases le_total (exp (exp (1 + L M))) (shiftedH q z ε) with hs|hs
  · rw [← phi_deriv hm, phi_deriv_zero hm hs, zero_mul]
    exact hη.le
  have a := hb (fun i => z i + ε) (fun i => add_nonneg (hz i) (le_of_lt he)) hs
  have v := h.2 z hz (fun i => (le_add_of_nonneg_right (le_of_lt he)).trans (a i))
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans v.le)
    (slope_range M (shiftedH q z ε)).1).trans
      (mul_le_of_le_one_left hη.le (slope_range _ _).2)

/-- The total adverse error consists of a freely prescribed reaction error
and a uniformly dominated term on an escaping entropy shell. -/
theorem entropy_rate_bound (hq : N.Balanced q) (n : ℕ) {lo hi : ℝ} (hh : 0 < hi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 < M → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (z : S → ℝ), (∀ i, 0 ≤ z i) →
        ∀ A : S → Fin n → Fin n → ℝ, Elliptic lo hi A →
        ∀ (p : Fin n → S → ℝ) (g : (S → ℝ) → ℝ), ContDiff ℝ ∞ g →
        ∀ c : ℝ, (g =ᶠ[𝓝 z] fun u => phi M (shiftedH q u ε) - c) →
        rate N g z p A + shiftedLoss N q M ε z p A ≤
          η + if M ≤ shiftedH q z ε then C * ‖p‖^2 else 0 := by
  obtain ⟨C,hc,hC⟩ := curvature_rank hq.1 n (lo := lo) hh
  refine ⟨C,hc,?_⟩
  intro M hm η hη
  filter_upwards [slope_reaction hq hm hη, self_mem_nhdsWithin] with ε h he
  intro z hz A ha p g sm c eq
  have d (s : ℝ) : HasDerivAt (phi M) (slope M s) s := by
    rw [← phi_deriv hm]
    exact ((phi_smooth hm).differentiable (by decide) s).hasDerivAt
  have dd (s : ℝ) : HasDerivAt (slope M) (deriv (slope M) s) s :=
    ((slope_smooth hm).differentiable (by decide) s).hasDerivAt
  rw [tensorRate N A p hq.1 hz he sm eq d dd]
  have b := hC M hm z hz ε he A ha p
  rw [phi_deriv hm] at b
  unfold shiftedLoss
  linarith only [h z hz, (abs_le.mp b).1]

end SpatialRDAttractor.Entry
