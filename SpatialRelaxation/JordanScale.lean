module

public import SpatialRelaxation.SpectralBootstrap

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

noncomputable def scaledMajorant (ρ D : ℝ) (k : ℕ) (H : ℕ → ℝ) (m : ℕ) :=
  D * (1+m:ℝ)^k * (exp (-ρ*m) +
    ∑ i ∈ Finset.range (m+1), exp (-ρ*((m:ℝ)-i)) * H i)

theorem majorant_nonneg {ρ D : ℝ} {k : ℕ} {H : ℕ → ℝ} (dp : 0 ≤ D)
    (hp : ∀ i, 0 ≤ H i) (m : ℕ) : 0 ≤ scaledMajorant ρ D k H m :=
  mul_nonneg (by positivity) (add_nonneg (exp_pos _).le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (hp _)))

theorem scaled_blocks {ρ l D K ε : ℝ} {k : ℕ} {H : ℕ → ℝ}
    (gap : ρ < l) (dp : 0 ≤ D) (kd : K ≤ D) (ep : 0 < ε)
    (hp : ∀ m, 0 ≤ H m)
    (step : ∀ m, H (m+1) ≤ exp (-2*l)*H m +
      K*(ε*scaledMajorant ρ D k (fun i => H i/ε^2) m)^2) :
    Bootstrap.Blocks (fun i => H i/ε^2)
      (scaledMajorant ρ D k (fun i => H i/ε^2)) ρ l D k := by
  have np (m) := div_nonneg (hp m) (sq_nonneg ε)
  refine ⟨np,majorant_nonneg dp np,dp,gap,?_,fun _ => le_rfl⟩
  intro m
  let Y := scaledMajorant ρ D k (fun i => H i/ε^2) m
  change H (m+1)/ε^2 ≤ exp (-2*l)*(H m/ε^2) + D*Y^2
  rw [div_le_iff₀ (by positivity : 0 < ε^2),add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  refine (step m).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_right kd (sq_nonneg (ε*Y))).trans_eq (by ring)

end SpatialRDAttractor.Entry

