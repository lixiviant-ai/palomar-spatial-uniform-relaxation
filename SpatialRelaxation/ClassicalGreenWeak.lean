module

public import SpatialRelaxation.ClassicalGreenTime
public import SpatialRelaxation.ClassicalGreenSlice

@[expose] public section
open MeasureTheory Set Filter Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {d : S → ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

noncomputable def greenRoot (u : ℝ → (Fin n → ℝ) → S → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (k : Fin n) (i : S) := fderiv ℝ (u t) x (Pi.single k 1) i / (2*√(u t x i))

theorem ClassicalGreen.weak [IsProbabilityMeasure (domainMeasure U)]
    (h : ClassicalGreen U N d u V) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (pos : ∀ t ≥ (0:ℝ), ∀ x ∈ closure U, ∀ i, 0 < u t x i) :
    WeakIdentity (domainMeasure U) N (fun _ _ => spatialDiagonal n d) 0 (u 0) u (greenRoot u) := by
  classical
  intro φ sm _ T tp η se kg off
  simp only [Pi.zero_apply,show ((0:ℝ),(0:Fin n → ℝ)) = 0 from rfl,map_zero,add_zero]
  refine Eq.trans ?_ (h.time op sm tp se kg off)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le tp.le] at ht
  refine Eq.trans ?_ (h.slice op bd sm se t ht.1)
  apply integral_congr_ae
  filter_upwards [domainSupport op] with x hx
  have eq : gradient (u t x) (greenRoot u t x) =
      fun k : Fin n => fderiv ℝ (u t) x (Pi.single k 1) := by
    funext k i
    have p := sqrt_pos.mpr (pos t ht.1 x (subset_closure hx) i)
    exact mul_div_cancel₀ _ (by positivity : 2*√(u t x i) ≠ 0)
  have id := euler_scalar_algebra N φ (u t x) (greenRoot u t x) d (η (t,x))
    (fun k => fderiv ℝ η (t,x) (0,Pi.single k 1))
  dsimp only at id
  rw [← id,eq]

end SpatialRDAttractor.Entry
