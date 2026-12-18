module

public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.TensorLift

/- Scaling argument adapted from Spatial.Part07 (Apache-2.0).
   Each sample may carry an independent tuple of diffusion tensors. -/

@[expose] public section

open Real
open SpatialBarrier (slice)
namespace SpatialRDAttractor.Entry

theorem energyMixed {U : Type*} [Fintype U] (f : (U → ℝ) → ℝ)
    (x d : U → ℝ) (L : ℝ)
    (lower : ∀ v : U → ℝ, (∀ i, |v i| ≤ √(x i)) →
      -L ≤ fderiv ℝ (fderiv ℝ f) x v (fun i => d i*v i))
    (p ξ : U → ℝ) (b : ∀ i, |ξ i| ≤ 2*√(x i)*|p i|) :
    -(4*L)*(∑ i, (p i)^2) ≤ fderiv ℝ (fderiv ℝ f) x ξ (fun i => d i*ξ i) := by
  let t := 2*√(∑ i, (p i)^2)
  have tp : 0 ≤ t := by unfold t; positivity
  obtain ⟨v,e,h⟩ := SpatialBarrier.Correction.divideDirection tp (SpatialBarrier.Correction.energySize p b)
  have u : (fun i => d i*ξ i) = t • (fun i => d i*v i) := by
    ext i
    rw [e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  rw [u,e,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← sq,show t^2 = 4*(∑ i, (p i)^2) by unfold t; rw [mul_pow,sq_sqrt (by positivity)];ring]
  linarith only [mul_le_mul_of_nonneg_left (lower v h)
    (show 0 ≤ ∑ i, (p i)^2 by positivity)]

variable {S E I : Type*} [Fintype S] [Fintype E] [Fintype I] [DecidableEq I]
    {n : ℕ} {lo hi : ℝ}

/-- The multipoint rate is the sum of the single-slot weak rates.
There is no mixed spatial differentiation across samples. -/
noncomputable def sampleRate (N : SpatialRDAttractor.Network S E) (f : (I → S → ℝ) → ℝ)
    (x : I → S → ℝ) (p : I → Fin n → S → ℝ)
    (A : I → S → Fin n → Fin n → ℝ) :=
  ∑ i, rate N (slice f x i) (x i) (p i) (A i)

theorem sampleRate_upper [Nonempty S] (N : SpatialRDAttractor.Network S E) (f : (I → S → ℝ) → ℝ)
    (x : I → S → ℝ) (p : I → Fin n → S → ℝ)
    (A : I → S → Fin n → Fin n → ℝ) (ell : ∀ i, Elliptic lo hi (A i)) (L : ℝ)
    (lower : ∀ i, ∀ d : S → ℝ,
      (∀ j, d j = lo / (2 * (Fintype.card S : ℝ)) ∨ d j = hi) →
      ∀ v : S → ℝ, (∀ j, |v j| ≤ √(x i j)) →
        -L ≤ fderiv ℝ (fderiv ℝ (slice f x i)) (x i) v (fun j => d j*v j)) :
    sampleRate N f x p A ≤
      (∑ i, fderiv ℝ (slice f x i) (x i) (N.field (x i))) +
        (4*L)*(Fintype.card S : ℝ)*(∑ i, ∑ j, ∑ a, (p i j a)^2) := by
  unfold sampleRate rate
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have estimate := (ell i).lift_corners (fderiv ℝ (fderiv ℝ (slice f x i)) (x i))
    (x i) (4*L) (fun d hd w => energyMixed _ _ d L (lower i d hd) w
      (fun a => 2*√(x i a)*w a) (fun a => by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*√(x i a))])) (p i)
  rw [neg_mul,neg_mul] at estimate
  linarith only [estimate]

end SpatialRDAttractor.Entry
