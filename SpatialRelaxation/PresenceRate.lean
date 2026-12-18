module

public import SpatialRelaxation.PresenceRateCore
public import SpatialRelaxation.TensorBoundCore
public import SpatialRelaxation.PresenceProduction

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {z : S → ℝ} {X φ : (S → ℝ) → ℝ} {i : S} {K δ lo hi : ℝ}
    {A : S → Fin n → Fin n → ℝ}

noncomputable def presenceGrad (K δ : ℝ) (z : S → ℝ) (i : S) (p : Fin n → S → ℝ)
    (k : Fin n) := deriv (logPresence K δ) (z i) * gradient z p k i

noncomputable def crossFlux (A : S → Fin n → Fin n → ℝ) (X : (S → ℝ) → ℝ)
    (z : S → ℝ) (i : S) (p : Fin n → S → ℝ) (k : Fin n) :=
  (∑ l, A i k l * fderiv ℝ X z (gradient z p l)) +
    fderiv ℝ X z (diffusion A (gradient z p) k)

theorem rate_square (N : Network S E) (A : S → Fin n → Fin n → ℝ)
    (z : S → ℝ) (p : Fin n → S → ℝ) (hX : ContDiff ℝ ∞ X) :
    rate N (fun u => X u ^ 2) z p A = 2 * X z * rate N X z p A -
      2 * ∑ k, fderiv ℝ X z (gradient z p k) * fderiv ℝ X z (diffusion A (gradient z p) k) := by
  unfold rate
  simp_rw [square_fderiv hX, square_hessian hX]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [mul_assoc (2:ℝ) (fderiv ℝ X z _)]
  rw [← Finset.mul_sum]
  ring

omit [Fintype S] in
private theorem commute_mixed (hA : Elliptic lo hi A) (i : S) (v w : Fin n → ℝ) :
    (∑ k, v k * ∑ l, A i k l * w l) = ∑ k, w k * ∑ l, A i k l * v l := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hA.symm i l k]
  ring

omit [Fintype S] in
private theorem presence_flux (A : S → Fin n → Fin n → ℝ) (p : Fin n → S → ℝ)
    (K δ : ℝ) (z : S → ℝ) (i : S) (k : Fin n) :
    deriv (logPresence K δ) (z i) * diffusion A (gradient z p) k i =
      ∑ l, A i k l * presenceGrad K δ z i p l := by
  unfold diffusion presenceGrad
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


/-- The exact presence identity. Symmetry moves the species tensor
in the mixed term from the presence gradient to the cutoff gradient. -/
theorem presence_rate (N : Network S E) (p : Fin n → S → ℝ)
    (hA : Elliptic lo hi A) (hK : 0 < K) (hd : 0 < δ) (hz : 0 ≤ z i)
    (hX : ContDiff ℝ ∞ X) (hφ : ContDiff ℝ ∞ φ)
    (heq : φ =ᶠ[𝓝 z] fun u => X u ^ 2 * logPresence K δ (u i)) :
    rate N φ z p A =
      logPresence K δ (z i) * rate N (fun u => X u ^ 2) z p A +
      X z ^ 2 * (deriv (logPresence K δ) (z i) * N.field z i) +
      X z ^ 2 * logLevel K δ * (∑ k, presenceGrad K δ z i p k *
        (∑ l, A i k l * presenceGrad K δ z i p l)) -
      2 * X z * ∑ k, presenceGrad K δ z i p k * crossFlux A X z i p k := by
  let W := fun u => X u ^ 2
  let v := gradient z p
  let w := diffusion A v
  let b := fun k => fderiv ℝ X z (v k)
  let G := presenceGrad K δ z i p
  let g := logPresence K δ
  have hW : ContDiff ℝ ∞ W := hX.pow 2
  have hg : ∀ᶠ x in 𝓝 (z i), ContDiffAt ℝ ∞ g x := by
    filter_upwards [lt_mem_nhds (show -δ < z i by linarith)] with x hx
    exact logPresence_smooth K hd (by linarith)
  have H (k : Fin n) :
      fderiv ℝ (fderiv ℝ φ) z (v k) (w k) =
        g (z i) * fderiv ℝ (fderiv ℝ W) z (v k) (w k) +
        2 * X z * (G k * fderiv ℝ X z (w k)) +
        2 * X z * (b k * ∑ l, A i k l * G l) -
        X z ^ 2 * logLevel K δ * (G k * ∑ l, A i k l * G l) := by
    rw [presence_hessian hW hφ heq hg]
    change _ = _ + 2 * X z * (b k * ∑ l, A i k l * presenceGrad K δ z i p l) -
      _ * (G k * ∑ l, A i k l * presenceGrad K δ z i p l)
    rw [← presence_flux]
    have hcurv : deriv (deriv g) (z i) = -(logLevel K δ * (deriv g (z i))^2) :=
      neg_eq_iff_eq_neg.mp (logPresence_curvature hK hd hz)
    unfold W
    rw [square_fderiv hX, square_fderiv hX]
    change _ + _ + (_ + _ * (deriv (deriv g) (z i) * _ * _)) = _
    rw [hcurv]
    unfold b G presenceGrad g w v
    ring
  have hs : ∑ k, G k * crossFlux A X z i p k =
      (∑ k, b k * ∑ l, A i k l * G l) + (∑ k, G k * fderiv ℝ X z (w k)) := by
    rw [commute_mixed hA i b G]
    simp only [crossFlux, mul_add, Finset.sum_add_distrib, b, v, w]
  change fderiv ℝ φ z (N.field z) - (∑ k, fderiv ℝ (fderiv ℝ φ) z (v k) (w k)) =
    g (z i) * (fderiv ℝ W z (N.field z) - ∑ k, fderiv ℝ (fderiv ℝ W) z (v k) (w k)) +
    X z ^ 2 * (deriv g (z i) * N.field z i) +
    X z ^ 2 * logLevel K δ * (∑ k, G k * ∑ l, A i k l * G l) -
    2 * X z * ∑ k, G k * crossFlux A X z i p k
  rw [presence_fderiv hW hφ heq hg.self_of_nhds, hs]
  simp_rw [H]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change _ + X z ^ 2 * (deriv g (z i) * _) - _ = _
  ring

end SpatialRDAttractor.Entry

