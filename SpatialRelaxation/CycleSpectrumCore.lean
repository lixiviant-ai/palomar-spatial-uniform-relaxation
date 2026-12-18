module

public import SpatialRelaxation.Cycle
public import SpatialRelaxation.SpectralMinimum
public import SpatialRelaxation.TimeLaw
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The actual linearization and dissipation form for the catalytic cycle. -/

@[expose] public section

namespace SpatialRDAttractor.Cycle

variable {k γ : ℝ} (hk : 0 < k) (hg : 0 < γ)

theorem mean_all (x : Fin 3 → ℝ) : (network hk hg).meanMode 1 x :=
  ((network hk hg).meanMode_iff_sameClass (balanced hk hg) x).mpr (full_class hk hg _ _)

theorem reaction (x : Fin 3 → ℝ) :
    (network hk hg).reactionOp 1 x = ![-k*x 0, k*x 0 - k*x 1, -γ*x 2] := by
  funext i
  fin_cases i <;>
    simp [Network.reactionOp, Network.complexPair, Network.scaledChange, Network.flux,
      Network.monomial, Fin.sum_univ_succ, network] <;> ring

/-- The three rows of the equilibrium Jacobian on arbitrary displacements. -/
theorem jacobian (x : Fin 3 → ℝ) :
    fderiv ℝ (network hk hg).field 1 x = ![-k*x 0, k*x 0 - k*x 1, -γ*x 2] := by
  have d : Differentiable ℝ (network hk hg).field := by
    rw [differentiable_pi]
    intro i
    fin_cases i <;> simp only [field] <;> simp <;> fun_prop
  rw [← reaction hk hg]
  apply (along 1 x (d 1)).unique
  rw [hasDerivAt_pi]
  intro i
  have eq (t : ℝ) : (1 : Fin 3 → ℝ) + t • x = fun j => 1 + t * x j := by
    funext j
    simp
  simp_rw [eq]
  simpa only [Pi.one_apply,Real.sqrt_one,one_mul,div_one] using (network hk hg).reactionOp_deriv (balanced hk hg) x i

theorem gram (x : Fin 3 → ℝ) :
    (network hk hg).gramOp 1 x =
      ![2*k*x 0 - k*x 1, 2*k*x 1 - k*x 0, 2*γ*x 2] := by
  funext i
  fin_cases i <;>
    simp [Network.gramOp, Network.jumpPair, Network.complexPair, Network.scaledChange,
      Network.flux, Network.monomial, Fin.sum_univ_succ, network] <;> ring

/-- The spectrum of the symmetric form, with explicit eigenvectors in the reverse direction. -/
theorem gram_spectrum (c : ℝ) :
    (∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (network hk hg).gramOp 1 x = c • x) ↔
      c = k ∨ c = 3*k ∨ c = 2*γ := by
  constructor
  · rintro ⟨x,hx,h⟩
    rw [gram] at h
    have h₀ : 2*k*x 0 - k*x 1 = c*x 0 := congrFun h 0
    have h₁ : 2*k*x 1 - k*x 0 = c*x 1 := congrFun h 1
    have h₂ : 2*γ*x 2 = c*x 2 := congrFun h 2
    by_contra! hn
    have e := (mul_eq_zero.mp (show (c-k)*(x 0+x 1) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hn.1)
    have f := (mul_eq_zero.mp (show (c-3*k)*(x 0-x 1) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hn.2.1)
    have g := (mul_eq_zero.mp (show (c-2*γ)*x 2 = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hn.2.2)
    apply hx
    funext i
    fin_cases i
    · change x 0 = 0
      linarith
    · change x 1 = 0
      linarith
    exact g
  rintro (rfl|rfl|rfl)
  · refine ⟨![1,1,0],fun h => one_ne_zero (congrFun h 0),?_⟩
    funext i
    fin_cases i <;> simp [gram] <;> ring
  · refine ⟨![1,-1,0],fun h => one_ne_zero (congrFun h 0),?_⟩
    funext i
    fin_cases i <;> simp [gram] <;> ring
  · refine ⟨![0,0,1],fun h => one_ne_zero (congrFun h 2),?_⟩
    funext i
    fin_cases i <;> simp [gram]

theorem triangular (d : Fin 3 → ℝ) (μ : ℝ) (x : Fin 3 → ℂ) :
    (network hk hg).complexBlock 1 d μ x =
      ![-((k + μ*d 0 : ℝ) : ℂ)*x 0,
        (k : ℂ)*x 0 - ((k + μ*d 1 : ℝ) : ℂ)*x 1,
        -((γ + μ*d 2 : ℝ) : ℂ)*x 2] := by
  funext i
  apply Complex.ext <;>
    simp only [Network.complexBlock_real,Network.complexBlock_imaginary,reaction] <;>
    fin_cases i <;> simp <;> ring

end SpatialRDAttractor.Cycle

