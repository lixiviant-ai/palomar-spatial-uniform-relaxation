module

public import SpatialRelaxation.EulerSpatialBudget
public import SpatialRelaxation.EulerTimeGradient
public import SpatialRelaxation.TensorPath
public import SpatialRelaxation.TensorPathProfile

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {lo hi R : ℝ} {q : S → ℝ}

/-- The lower ellipticity bound pays for the spatial derivatives of
the concentration test uniformly over the sequence of coefficient slabs. -/
theorem tensor_spatial_budget (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (hq : N.Balanced q) (lp : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ H : ℝ) (p : TensorPath U N q lo hi R τ H),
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
      eulerLoss (fun _ => lo) τ 1 p.Φ (p.w j) (p.w (j+1)) (p.g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left b (div_pos cp lp).le)
  exact le_of_eq (by field_simp)

/-- Extend the nodal gradients to the full time grid with the same
integrated energy estimate, including incomplete final cells. -/
theorem tensor_time_gradient (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (hq : N.Balanced q) (lp : 0 < lo) :
    ∃ C : ℝ, ∀ (τ H : ℝ) (p : TensorPath U N q lo hi R τ H),
      ∃ a : ℝ → (Fin n → ℝ) → Fin n → ℝ,
        (∀ t, SobolevGradient (domainMeasure U) (fun x => φ ((p.sliceAt t).val x)) (a t)) ∧
        ∀ T : ℝ, IntegrableOn (fun t => probeCost U (a t)) (Ico 0 T) ∧
          (∫ t in Ico 0 T, probeCost U (a t)) ≤ C*H := by
  obtain ⟨C,_,h⟩ := tensor_spatial_budget (U := U) (hi := hi) (R := R) sm kg hq lp
  refine ⟨C,?_⟩
  intro τ H p
  obtain ⟨a,grad,est⟩ := h τ H p
  refine ⟨fun t => a ⌊t/τ⌋₊,fun _ => grad _,?_⟩
  exact euler_grid_bound p.tp (fun j => probeCost U (a j))
    (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) est

end SpatialRDAttractor.Entry
