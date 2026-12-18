module

public import SpatialRelaxation.SelectorHessian
public import SpatialRelaxation.TensorSample

/- Adapted from Spatial.Part12, ConvolvedUpper (Apache-2.0). The
slot Hessian bound is used only at finitely many scalar corners. -/

@[expose] public section

open Real MeasureTheory Filter
open scoped ContDiff
open SpatialRDAttractor.Entry (Elliptic sampleRate sampleRate_upper)

namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M V : ℝ}
    {A U : Type*} [Fintype A] [DecidableEq A] [Fintype U] [Nonempty U]

theorem tensorConvolvedUpper {E : Type*} [Fintype E] {m : ℕ}
    (g : ValidPrice G L D H M) (I : Finset (Fin n)) (k : A → Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε : A → ℝ, (∀ i, 0 < ε i) ∧
      ∀ (ψ : A → (U → ℝ) → ℝ) (P : (A → U → ℝ) → Profile n ι)
      (N : SpatialRDAttractor.Network U E) (lo hi : ℝ)
      (B : A → U → Fin m → Fin m → ℝ) (x : A → U → ℝ)
      (p : A → Fin m → U → ℝ) (δ r : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ r →
      (∀ i, Elliptic lo hi (B i)) →
      (∀ j, ContDiff ℝ 2 (ψ j)) → (∀ j, HasCompactSupport (ψ j)) →
      (∀ j z, 0 ≤ ψ j z) → (∀ j, ∫ z, ψ j z = 1) →
      (∀ j z, r < ‖z‖ → ψ j z = 0) →
      Continuous (fun z => (P z).kernel S G I δ) →
      HasCompactSupport (fun z => (P z).kernel S G I δ) →
      (∀ i, ∀ d : U → ℝ, (∀ j, d j = lo/(2*(Fintype.card U:ℝ)) ∨ d j = hi) →
        ∀ v : U → ℝ, (∀ j, |v j| ≤ √(x i j)) →
        ∃ ρ > (0:ℝ), ∀ y : A → U → ℝ, ‖y‖ ≤ r →
          Chart S (k i) V T (ε i) ρ (fun a b => P (Function.update x i
            (x i+a • v+b • (fun j => d j*v j))-y))) →
      sampleRate N (slotConvolution ψ (fun z => (P z).kernel S G I δ)) x p B ≤
        kernelReaction (slotConvolution ψ (fun z => (P z).kernel S G I δ)) N.field x+
        K*(1+|log δ|)*(∑ i, ∑ l, ∑ j, (p i l j)^2) := by
  classical
  choose C pos m₀ using fun i => slotHessian (A := A) (U := U) S g I (k i) hp kp vp T
  choose ε ep h using m₀
  have cp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => pos i)
  refine ⟨4*(∑ i, C i)*Fintype.card U,by positivity,ε,ep,?_⟩
  intro ψ P N lo hi B x p δ r hd du rp ell sm sp np mass small cw kw chart
  rw [show 4*(∑ i, C i)*(Fintype.card U:ℝ)*(1+|log δ|) =
    4*((∑ i, C i)*(1+|log δ|))*(Fintype.card U:ℝ) by ring]
  refine sampleRate_upper N _ x p B ell _ ?_
  intro i d corner v b
  obtain ⟨ρ,pr,u⟩ := chart i d corner v b
  refine le_trans ?_ (h i ψ P x i v (fun j => d j*v j) δ ρ r hd du pr rp sm sp np mass small cw kw u)
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)) (by positivity))

end SpatialBarrier.Frame.Profile
