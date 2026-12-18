module

public import SpatialRelaxation.PresenceRate

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {z : S → ℝ} {X φ : (S → ℝ) → ℝ} {i : S} {K δ lo hi : ℝ}
    {A : S → Fin n → Fin n → ℝ}

private theorem mixed_young {d : ℝ} (hd : 0 < d) (x : ℝ) (G F : Fin n → ℝ) :
    2*x*(∑ k, G k * F k) ≤ d/2*x^2*(∑ k, G k ^ 2) + 2/d*(∑ k, F k ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  field_simp
  linarith only [sq_nonneg (d*x*G k - 2*F k)]

/-- Pointwise estimate before imposing any shell estimates on the cutoff.
It retains half of the beneficial curvature and all of the production. -/
theorem presence_rate_lower (N : Network S E) (p : Fin n → S → ℝ)
    (hA : Elliptic lo hi A) (hK : 0 < K) (hd : 0 < δ) (hz : 0 ≤ z i)
    (hX : ContDiff ℝ ∞ X) (hφ : ContDiff ℝ ∞ φ)
    (heq : φ =ᶠ[𝓝 z] fun u => X u ^ 2 * logPresence K δ (u i))
    {C : ℝ} (hC : 0 ≤ C) (hc : N.consumption z i ≤ C * z i) :
    logPresence K δ (z i) * rate N (fun u => X u ^ 2) z p A +
    X z ^ 2 * N.production z i / (logLevel K δ * (z i + δ)) +
    lo * logLevel K δ / 2 * X z ^ 2 * (∑ k, presenceGrad K δ z i p k ^ 2) -
    X z ^ 2 * C / logLevel K δ -
    2 / (lo * logLevel K δ) * (∑ k, crossFlux A X z i p k ^ 2) ≤ rate N φ z p A := by
  rw [presence_rate N p hA hK hd hz hX hφ heq, N.field_split]
  have hl := logLevel_pos hK hd
  have h₁ := mixed_young (mul_pos hA.positive hl) (X z)
    (presenceGrad K δ z i p) (crossFlux A X z i p)
  have h₂ := mul_le_mul_of_nonneg_left (hA.lower i (presenceGrad K δ z i p))
    (mul_nonneg (sq_nonneg (X z)) hl.le)
  have h₃ := mul_le_mul_of_nonneg_left (logPresence_reaction (P := N.production z i)
    hK hd hz hC hc) (sq_nonneg (X z))
  simp only [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁, h₂, h₃]

end SpatialRDAttractor.Entry

