module

public import SpatialRelaxation.PresenceRateLower
public import SpatialRelaxation.ShellCutCore

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {z : S → ℝ} {X φ : (S → ℝ) → ℝ} {i : S} {K δ lo hi B D H : ℝ}
    {A : S → Fin n → Fin n → ℝ}
    {p : Fin n → S → ℝ} {N : Network S E}

theorem rate_square_lower (hX : ContDiff ℝ ∞ X) (hx : 0 ≤ X z) (hx' : X z ≤ 1)
    (hD : 0 ≤ D/H)
    (hr : -D/H - B ≤ rate N X z p A)
    (hb : shellFirst X z (gradient z p) + shellFirst X z (diffusion A (gradient z p)) ≤ B) :
    -2*(D/H) - 3*B ≤ rate N (fun u => X u ^ 2) z p A := by
  rw [rate_square N A z p hX]
  have nn : 0 ≤ B := by
    unfold shellFirst at hb
    exact (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hb
  have hs : 2 * (∑ k, fderiv ℝ X z (gradient z p k) *
      fderiv ℝ X z (diffusion A (gradient z p) k)) ≤ B := by
    unfold shellFirst at hb
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib] at hb
    apply le_trans _ hb
    apply Finset.sum_le_sum
    intro k _
    linarith only [sq_nonneg (fderiv ℝ X z (gradient z p k) -
      fderiv ℝ X z (diffusion A (gradient z p) k))]
  rw [neg_div] at hr
  linarith only [hs, mul_le_mul_of_nonneg_left hr hx,
    mul_le_mul_of_nonneg_right hx' (add_nonneg hD nn)]

omit [Fintype S] in
private theorem row_square (hA : Elliptic lo hi A) (i : S) (v : Fin n → ℝ) (k : Fin n) :
    (∑ l, A i k l * v l)^2 ≤ (n:ℝ) * hi^2 * ∑ l, v l ^ 2 := by
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ (A i k) v).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _l : Fin n, hi ^ 2 := by
      apply Finset.sum_le_sum
      intro l _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA.coeff_le i k l) _
    _ = _ := by simp

omit [Fintype S] in
theorem crossFlux_square (hA : Elliptic lo hi A) (i : S)
    (hb : shellFirst X z (gradient z p) + shellFirst X z (diffusion A (gradient z p)) ≤ B) :
    ∑ k, crossFlux A X z i p k ^ 2 ≤ 2 * (1 + (n:ℝ)^2 * hi^2) * B := by
  let v := fun k => fderiv ℝ X z (gradient z p k)
  let w := fun k => fderiv ℝ X z (diffusion A (gradient z p) k)
  have hv : 0 ≤ ∑ k, v k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 ≤ ∑ k, w k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ k, v k ^ 2) + (∑ k, w k ^ 2) ≤ B at hb
  calc
    _ ≤ ∑ k, (2 * ((n:ℝ) * hi^2 * ∑ l, v l ^ 2) + 2 * w k ^ 2) := by
      apply Finset.sum_le_sum
      intro k _
      change ((∑ l, A i k l * v l) + w k)^2 ≤ _
      linarith only [row_square hA i v k, sq_nonneg ((∑ l, A i k l * v l) - w k)]
    _ = 2 * ((n:ℝ)^2 * hi^2) * (∑ k, v k ^ 2) + 2 * (∑ k, w k ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have h₁ := (le_add_of_nonneg_right hw).trans hb
      have h₂ := (le_add_of_nonneg_left hv).trans hb
      linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (n:ℝ)^2 * hi^2 by positivity)]

/-- A bound on consumption is needed only on the cutoff support. -/
theorem presence_rate_supported (N : Network S E) (p : Fin n → S → ℝ)
    (hA : Elliptic lo hi A) (hK : 0 < K) (hd : 0 < δ) (hz : 0 ≤ z i)
    (hX : ContDiff ℝ ∞ X) (hφ : ContDiff ℝ ∞ φ)
    (heq : φ =ᶠ[𝓝 z] fun u => X u ^ 2 * logPresence K δ (u i))
    {C : ℝ} (hC : 0 ≤ C) (hc : X z ≠ 0 → N.consumption z i ≤ C * z i) :
    logPresence K δ (z i) * rate N (fun u => X u ^ 2) z p A +
    X z ^ 2 * N.production z i / (logLevel K δ * (z i + δ)) +
    lo * logLevel K δ / 2 * X z ^ 2 * (∑ k, presenceGrad K δ z i p k ^ 2) -
    X z ^ 2 * C / logLevel K δ -
    2 / (lo * logLevel K δ) * (∑ k, crossFlux A X z i p k ^ 2) ≤ rate N φ z p A := by
  by_cases hx : X z ≠ 0
  · exact presence_rate_lower N p hA hK hd hz hX hφ heq hC (hc hx)
  rw [presence_rate N p hA hK hd hz hX hφ heq, N.field_split]
  have hl := logLevel_pos hK hd
  have hlo := hA.positive
  simp only [not_not] at hx
  have hn : 0 ≤ 2 / (lo * logLevel K δ) * (∑ k, crossFlux A X z i p k ^ 2) := by positivity
  simpa [hx] using hn

end SpatialRDAttractor.Entry

