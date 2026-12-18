module

public import SpatialRelaxation.PresenceDebit

/-! From the positive terms in the weak equation for X²g to the spatial
gradient estimate needed for Poincaré applied to Xg. -/

@[expose] public section

open Filter Topology Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {z : S → ℝ} {X f φ : (S → ℝ) → ℝ} {i : S} {K δ lo hi B D H C : ℝ}
    {A : S → Fin n → Fin n → ℝ} {p : Fin n → S → ℝ} {N : Network S E}

/-- The gradient of Xg has one contribution from the cutoff shell and
one from the logarithm. Outside the box the cutoff vanishes locally. -/
theorem presence_gradient (p : Fin n → S → ℝ)
    (hK : 0 < K) (hd : 0 < δ) (hz : 0 ≤ z i)
    (hX : ContDiff ℝ ∞ X) (hf : ContDiff ℝ ∞ f)
    (heq : f =ᶠ[𝓝 z] fun u => X u * logPresence K δ (u i))
    (box : z i ≤ K ∨ X =ᶠ[𝓝 z] fun _ => 0) :
    shellFirst f z (gradient z p) ≤ 2 * shellFirst X z (gradient z p) +
      2 * X z ^ 2 * ∑ k, presenceGrad K δ z i p k ^ 2 := by
  unfold shellFirst
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hg := logPresence_smooth K hd (add_pos_of_nonneg_of_pos hz hd)
  rw [presence_fderiv hX hf heq hg]
  unfold presenceGrad
  rcases box with b | b
  · have h := logPresence_bounds hK hd hz b
    have h₁ := mul_le_mul_of_nonneg_left (show logPresence K δ (z i) ^ 2 ≤ 1 from pow_le_one₀ h.1 h.2)
      (sq_nonneg (fderiv ℝ X z (gradient z p k)))
    linarith only [h₁, sq_nonneg (fderiv ℝ X z (gradient z p k) * logPresence K δ (z i) -
      X z * (deriv (logPresence K δ) (z i) * gradient z p k i))]
  · rw [b.eq_of_nhds, b.fderiv_eq]
    simp

/-- Abstract comparison with any upper bound on the sum of production
and logarithmic curvature. Only nonnegative production is discarded. -/
theorem presence_gradient_of_debit {correctedRate production : ℝ}
    (hK : 0 < K) (hd : 0 < δ) (hz : 0 ≤ z i) (hlo : 0 < lo)
    (hX : ContDiff ℝ ∞ X) (hf : ContDiff ℝ ∞ f)
    (heq : f =ᶠ[𝓝 z] fun u => X u * logPresence K δ (u i))
    (box : z i ≤ K ∨ X =ᶠ[𝓝 z] fun _ => 0)
    (hb : shellFirst X z (gradient z p) ≤ B) (hp : 0 ≤ production)
    (hr : X z ^ 2 * production / (logLevel K δ * (z i + δ)) +
      lo * logLevel K δ / 2 * X z ^ 2 * (∑ k, presenceGrad K δ z i p k ^ 2) ≤ correctedRate) :
    shellFirst f z (gradient z p) ≤ 2 * B + (4 / (lo * logLevel K δ)) * correctedRate := by
  have hl := logLevel_pos hK hd
  have h₁ := (le_add_of_nonneg_left
    (show 0 ≤ X z ^ 2 * production / (logLevel K δ * (z i + δ)) by positivity)).trans hr
  apply (presence_gradient p hK hd hz hX hf heq box).trans
  apply add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 / (lo * logLevel K δ) by positivity))
  exact le_of_eq (by field_simp; ring)

/-- Pointwise bound by the actual local rate, shell estimate and
consumption allowance. -/
theorem presence_gradient_rate (hA : Elliptic lo hi A)
    (hK : 0 < K) (hd : 0 < δ) (hz : ∀ j, 0 ≤ z j)
    (hX : ContDiff ℝ ∞ X) (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (heq : f =ᶠ[𝓝 z] fun u => X u * logPresence K δ (u i))
    (heq' : φ =ᶠ[𝓝 z] fun u => X u ^ 2 * logPresence K δ (u i))
    (hx : X z ∈ Icc (0:ℝ) 1) (box : z i ≤ K ∨ X =ᶠ[𝓝 z] fun _ => 0)
    (hC : 0 ≤ C) (hc : X z ≠ 0 → N.consumption z i ≤ C * z i)
    (hD : 0 ≤ D/H) (hr : -D/H - B ≤ rate N X z p A)
    (hb : shellFirst X z (gradient z p) + shellFirst X z (diffusion A (gradient z p)) ≤ B) :
    shellFirst f z (gradient z p) ≤ 2 * B + (4 / (lo * logLevel K δ)) *
      (rate N φ z p A + C / logLevel K δ + 2 * (D/H) +
       (3 + 2 / (lo * logLevel K δ) * (2 * (1 + (n:ℝ)^2 * hi^2))) * B) := by
  have h₁ : shellFirst X z (gradient z p) ≤ B :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hb
  exact presence_gradient_of_debit hK hd (hz i) hA.positive hX hf heq box h₁
    (N.production_nonneg hz i) (presence_debit hA hK hd (hz i) hX hφ heq' hx box hC hc hD hr hb)

end SpatialRDAttractor.Entry

