module

public import SpatialRelaxation.EulerSpatial
public import SpatialRelaxation.EulerVariation

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {lo τ H : ℝ} {q d : S → ℝ}

theorem euler_spatial_budget (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ H : ℝ) (p : EulerPath U N q d τ H),
      ∃ a : ℕ → (Fin n → ℝ) → Fin n → ℝ,
        (∀ j, SobolevGradient (domainMeasure U) (fun x => φ ((p.w (j+1)).val x)) (a j)) ∧
        ∀ k : ℕ, τ * ∑ j ∈ Finset.range k, probeCost U (a j) ≤ C*H := by
  obtain ⟨C,cp,sp⟩ := euler_spatial (U := U) sm kg
  refine ⟨C/lo,div_pos cp lp,?_⟩
  intro τ H p
  have nn (j) : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ formInclusion U (p.g j i) x := by
    obtain ⟨_,b⟩ := (p.w (j+1)).box
    rw [(p.pair j).1] at b
    exact b.mono fun _ h i => (h i).1
  choose a grad est using fun j => sp (p.g j) (nn j)
  refine ⟨a,fun j => ?_,?_⟩
  · rw [(p.pair j).1]
    exact grad j
  intro k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.spent hq k) (div_pos cp lp).le)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (est j) p.tp.le).trans ?_
  have b : τ*lo*(∑ i, eulerCost (p.g j i) 1) ≤
      eulerLoss d τ 1 p.Φ (p.w j) (p.w (j+1)) (p.g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have gn := eulerCost_nonneg (p.g j i) zero_lt_one ((nn j).mono fun _ h => h i)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) p.tp.le) gn).trans
      (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (div_pos cp lp).le)
  exact le_of_eq (by field_simp)

end SpatialRDAttractor.Entry
