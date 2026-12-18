module

public import SpatialRelaxation.EulerDiffusionError
public import SpatialRelaxation.EulerReactionIncrement

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo τ H D M : ℝ} {q d : S → ℝ}

theorem euler_cap_balance (A : ℝ) (hq : N.Balanced q) (lp : 0 < lo)
    (hd : ∀ i, lo ≤ d i) (db : ∀ i, d i ≤ D) (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ H : ℝ) (p : EulerPath U N q d τ H)
        (η : ℕ → (Fin n → ℝ) → ℝ) (a : ℕ → (Fin n → ℝ) → Fin n → ℝ),
        (∀ j, Measurable (η j)) → (∀ j, SobolevGradient (domainMeasure U) (η j) (a j)) →
        (∀ j, ∀ᵐ x ∂domainMeasure U, |η j x| ≤ M) → ∀ m : ℕ,
      (∑ j ∈ Finset.range m,
        |eulerProbe φ (η j) (p.w (j+1)) - eulerProbe φ (η j) (p.w j) +
        τ*(∫ x, eulerFirst d φ (p.g j) (a j) x ∂domainMeasure U) -
        τ*(∫ x, η j x * fderiv ℝ φ ((p.w j).val x) (N.field ((p.w j).val x))
          ∂domainMeasure U)|) ≤ C/R*H + m*(B*τ^2) := by
  obtain ⟨C,cp,hc⟩ := euler_cap_defect (U := U) A hq lp hd db mp
  refine ⟨C,cp,?_⟩
  intro R hr i
  obtain ⟨φ,sm,kg,eq,eq1,bd⟩ := hc R hr i
  obtain ⟨K,kp,react⟩ := euler_reaction_increment (U := U) N sm kg
  refine ⟨φ,sm,kg,eq,eq1,M*K,mul_nonneg mp kp.le,?_⟩
  intro τ H p η a me hv vb m
  refine le_trans ?_ (add_le_add (bd τ H p η me vb m) le_rfl)
  have sum : (m : ℝ)*(M*K*τ^2) = ∑ _j ∈ Finset.range m, M*K*τ^2 := by simp
  rw [sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have key (u v w r t : ℝ) : |v-w+t-r| ≤ |u-v-t| + |u-w-r| := by
    rw [show v-w+t-r = (u-w-r)-(u-v-t) by ring,add_comm]
    exact abs_sub _ _
  exact (key _ _ _ _ _).trans (add_le_add
    (p.diffusion_error j sm kg (me j) (hv j) (vb j))
    (react p j (η j) (me j) mp (vb j)))

end SpatialRDAttractor.Entry
