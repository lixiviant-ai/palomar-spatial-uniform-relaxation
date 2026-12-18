module

public import SpatialRelaxation.TensorRateCore

@[expose] public section

open Real Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {q z : S → ℝ} {ε : ℝ} {φ : (S → ℝ) → ℝ} {Φ Φ' Φ'' : ℝ → ℝ}

/-- The diagonal term left by the shifted entropy Hessian. Here p denotes
the gradient of the square root, prior to reconstructing the full gradient. -/
noncomputable def shiftedGradient (A : S → Fin n → Fin n → ℝ) (z : S → ℝ)
    (ε : ℝ) (p : Fin n → S → ℝ) :=
  ∑ k, ∑ i, 4 * (z i / (z i + ε)) * p k i * diffusion A p k i

/-- The rank-one term couples species through their entropy gradients. -/
noncomputable def shiftedRank (A : S → Fin n → Fin n → ℝ) (q z : S → ℝ)
    (ε : ℝ) (p : Fin n → S → ℝ) :=
  ∑ k, logPair q z ε (gradient z p k) * logPair q z ε (diffusion A (gradient z p) k)

omit [Fintype S] in
theorem diffusion_gradient (A : S → Fin n → Fin n → ℝ) (p : Fin n → S → ℝ)
    (z : S → ℝ) (k : Fin n) (i : S) :
    diffusion A (gradient z p) k i = 2 * √(z i) * diffusion A p k i := by
  unfold diffusion gradient
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pointwise local rate, with arbitrary symmetric or nonsymmetric matrices.
The second derivative contribution splits into a diagonal weighted gradient
and a potentially indefinite rank-one term. A constant subtracted from the
test beyond its transition region has no effect. -/
theorem tensorRate (N : Network S E) (A : S → Fin n → Fin n → ℝ) (p : Fin n → S → ℝ)
    (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i) (he : 0 < ε)
    (smooth : ContDiff ℝ ∞ φ) {c : ℝ}
    (eq : φ =ᶠ[𝓝 z] fun u => Φ (shiftedH q u ε) - c)
    (dΦ : ∀ s, HasDerivAt Φ (Φ' s) s) (ddΦ : ∀ s, HasDerivAt Φ' (Φ'' s) s) :
    rate N φ z p A =
      Φ' (shiftedH q z ε) * (N.shiftedReaction q z ε - shiftedGradient A z ε p) -
      Φ'' (shiftedH q z ε) * shiftedRank A q z ε p := by
  have hp (i : S) := add_pos_of_nonneg_of_pos (hz i) he
  have d (s : ℝ) : HasDerivAt (fun y => Φ y - c) (Φ' s) s := (dΦ s).sub_const c
  unfold rate
  rw [shifted_fderiv hq hp smooth eq d]
  simp_rw [shifted_hessian hq hp smooth eq d ddΦ]
  have diag (k : Fin n) (i : S) :
      gradient z p k i * diffusion A (gradient z p) k i / (z i + ε) =
      4 * (z i / (z i + ε)) * p k i * diffusion A p k i := by
    rw [diffusion_gradient, gradient]
    calc
      _ = 4 * (√(z i) ^ 2 / (z i + ε)) * p k i * diffusion A p k i := by ring
      _ = _ := by rw [sq_sqrt (hz i)]
  simp_rw [diag]
  rw [Finset.sum_add_distrib]
  unfold shiftedGradient shiftedRank
  change Φ' (shiftedH q z ε) * N.shiftedReaction q z ε - _ = _
  rw [mul_sub]
  simp only [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

end SpatialRDAttractor.Entry
