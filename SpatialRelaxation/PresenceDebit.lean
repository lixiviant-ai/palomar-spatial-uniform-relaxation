module

public import SpatialRelaxation.PresenceRateShell

@[expose] public section

open Filter Topology Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- Pointwise form of the two positive terms in the presence estimate.
The right hand side only uses the weak rate, constants and shell energy. -/
theorem presence_debit {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {z : S → ℝ} {X φ : (S → ℝ) → ℝ} {i : S}
    {K δ lo hi B D H C : ℝ} {A : S → Fin n → Fin n → ℝ} {p : Fin n → S → ℝ}
    (hA : Elliptic lo hi A) (hK : 0 < K) (hd : 0 < δ) (hz : 0 ≤ z i)
    (hX : ContDiff ℝ ∞ X) (hφ : ContDiff ℝ ∞ φ)
    (heq : φ =ᶠ[𝓝 z] fun u => X u ^ 2 * logPresence K δ (u i))
    (hx : X z ∈ Icc (0:ℝ) 1)
    (box : z i ≤ K ∨ X =ᶠ[𝓝 z] fun _ => 0)
    (hC : 0 ≤ C) (hc : X z ≠ 0 → N.consumption z i ≤ C * z i)
    (hD : 0 ≤ D/H) (hr : -D/H - B ≤ rate N X z p A)
    (hb : shellFirst X z (gradient z p) + shellFirst X z (diffusion A (gradient z p)) ≤ B) :
    X z ^ 2 * N.production z i / (logLevel K δ * (z i + δ)) +
      lo * logLevel K δ / 2 * X z ^ 2 * (∑ k, presenceGrad K δ z i p k ^ 2) ≤
    rate N φ z p A + C / logLevel K δ + 2 * (D/H) +
      (3 + 2 / (lo * logLevel K δ) * (2 * (1 + (n:ℝ)^2 * hi^2))) * B := by
  have hl := logLevel_pos hK hd
  have bl : 0 ≤ B := by
    unfold shellFirst at hb
    exact le_trans (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hb
  have base : -2*(D/H) - 3*B ≤ logPresence K δ (z i) * rate N (fun u => X u ^ 2) z p A := by
    rcases box with b|b
    · have g := logPresence_bounds hK hd hz b
      have r := rate_square_lower hX hx.1 hx.2 hD hr hb
      exact le_trans (by nlinarith [g.2] :
        -2*(D/H) - 3*B ≤ logPresence K δ (z i) * (-2*(D/H) - 3*B))
        (mul_le_mul_of_nonneg_left r g.1)
    · rw [rate_square N A z p hX,b.eq_of_nhds,b.fderiv_eq]
      simp only [fderiv_const_apply,zero_apply,mul_zero,zero_mul,
        Finset.sum_const_zero,sub_zero]
      linarith
  have cost : X z ^ 2 * C / logLevel K δ ≤ C / logLevel K δ :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left hC (pow_le_one₀ hx.1 hx.2)) hl.le
  have flux := mul_le_mul_of_nonneg_left (crossFlux_square hA i hb)
    (show 0 ≤ 2 / (lo * logLevel K δ) from div_nonneg (by norm_num)
      (mul_pos hA.positive hl).le)
  have r := presence_rate_supported N p hA hK hd hz hX hφ heq hC hc
  linarith only [r, cost, flux, base]

end SpatialRDAttractor.Entry

