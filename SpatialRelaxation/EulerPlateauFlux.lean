module

public import SpatialRelaxation.EulerCapPlateau
public import SpatialRelaxation.EulerCapFlux

@[expose] public section
open Real Filter Topology SpatialRDAttractor.EntropyCutoff
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {A R : ℝ} {ψ : S → (S → ℝ) → ℝ}

theorem euler_plateau_deriv (hr : max 0 (Real.log (1+(Fintype.card S:ℝ)*A)) < R)
    (hd : ∀ i y, (∀ j, 0 ≤ y j) → ∀ r, fderiv ℝ (ψ i) y r =
      r i * logCap R (1+∑ j,y j) + (y i-A) * deriv (logCap R) (1+∑ j,y j) * (∑ j,r j))
    {z : S → ℝ} (nn : ∀ j, 0 ≤ z j) (ub : ∀ j, z j ≤ A) (i : S) (r : S → ℝ) :
    fderiv ℝ (ψ i) z r = r i := by
  have sp : 0 < 1+∑ j, z j := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => nn j)
  have hsum : ∑ j, z j ≤ (Fintype.card S:ℝ)*A := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => ub j)
  have lt : Real.log (1+∑ j, z j) < R :=
    (Real.log_le_log sp (add_le_add_right hsum _)).trans_lt (max_lt_iff.mp hr).2
  have cap : logCap R =ᶠ[𝓝 (1+∑ j, z j)] fun _ => (1:ℝ) := by
    filter_upwards [(Real.continuousAt_log sp.ne').tendsto.eventually (gt_mem_nhds lt)] with x hx
    exact chi_one ((div_le_one (max_lt_iff.mp hr).1).mpr (le_of_lt hx))
  rw [hd i z nn r,cap.eq_of_nhds,cap.deriv_eq]
  simp

theorem euler_plateau_flux [DecidableEq S] {n : ℕ}
    (hr : max 0 (Real.log (1+(Fintype.card S:ℝ)*A)) < R)
    (hd : ∀ i y, (∀ j, 0 ≤ y j) → ∀ r, fderiv ℝ (ψ i) y r =
      r i * logCap R (1+∑ j,y j) + (y i-A) * deriv (logCap R) (1+∑ j,y j) * (∑ j,r j))
    (d : S → ℝ) (v : ℝ × (Fin n → ℝ) → S → ℝ) (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (k : Fin n) (z : ℝ × (Fin n → ℝ)) (nn : ∀ j, 0 ≤ v z j) (ub : ∀ j, v z j ≤ A)
    (i : S) :
    capFlux d (ψ i) v g k z = d i * gradient (v z) (fun l j => g j z l) k i := by
  unfold capFlux
  simp only [euler_plateau_deriv hr hd nn ub]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,gradient]
    ring
  · intro j _ h
    simp [h.symm]
  · simp

end SpatialRDAttractor.Entry
