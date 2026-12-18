module

public import SpatialRelaxation.TensorPathDefect
public import SpatialRelaxation.TensorHessianError
public import SpatialRelaxation.TensorDriftAlgebra
public import SpatialRelaxation.EulerCap

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo M : ℝ} {q : S → ℝ}

theorem tensor_cap_defect (hi Z : ℝ) (A : ℝ) (hq : N.Balanced q) (lp : 0 < lo)
    (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∀ (τ H : ℝ) (p : TensorPath U N q lo hi Z τ H)
        (η : ℕ → (Fin n → ℝ) → ℝ), (∀ j, Measurable (η j)) →
        (∀ j, ∀ᵐ x ∂domainMeasure U, |η j x| ≤ M) → ∀ m : ℕ,
      let y := fun j => (p.w (j+1)).val
      let f := fun j x => p.Φ ((p.w j).val x) τ
      (∑ j ∈ Finset.range m,
        (|∫ x, η j x * (φ (f j x)-φ (y j x)-fderiv ℝ φ (y j x) (f j x-y j x))
            ∂domainMeasure U| +
        τ * ∫ x, |η j x * tensorDiffPart (p.C j) φ (p.g j) x| ∂domainMeasure U)) ≤
        C/R*H := by
  obtain ⟨K,kp,hk⟩ := euler_cap S A
  refine ⟨M*(2*K)+M*(K*(1+(n:ℝ)^2*hi^2))/lo,by positivity,?_⟩
  intro R hr i
  have rp := zero_lt_one.trans_le hr
  obtain ⟨φ,sm,supp,eq,eq1,hb,tay⟩ := hk R hr i
  refine ⟨φ,sm,supp,eq,eq1,?_⟩
  intro τ H p η me eb m y f
  have e : (M*(2*K)+M*(K*(1+(n:ℝ)^2*hi^2))/lo)/R =
      M*(2*K/R)+M*(K/R*(1+(n:ℝ)^2*hi^2))/lo := by ring
  rw [e]
  refine p.defect hq lp (by positivity) (by positivity)
    (fun j => ∫ x, η j x * (φ (f j x)-φ (y j x)-fderiv ℝ φ (y j x) (f j x-y j x))
      ∂domainMeasure U) (fun j x => η j x * tensorDiffPart (p.C j) φ (p.g j) x) ?_ ?_ m
  · intro j
    exact (p.pair j).jump_error hq.1 (p.ct τ p.tp.le)
      (fun z hz => ⟨(p.flow z hz).2.2.1 τ p.tp.le,(p.flow z hz).2.2.2.2 τ p.tp.le⟩)
      (by positivity) sm (me j) mp (eb j) tay
  · intro j
    obtain ⟨_,b⟩ := (p.w (j+1)).box
    rw [(p.pair j).1] at b
    filter_upwards [b,eb j,(p.C j).ha] with x hx hη ha
    rw [abs_mul,mul_assoc M]
    refine mul_le_mul hη ?_ (abs_nonneg _) mp
    exact tensor_hessian_error (by positivity) hb ha
      (fun l => formInclusion U (p.g j l) x) (fun k l => (p.g j l).val.snd k x)
      (fun l => (hx l).1)

end SpatialRDAttractor.Entry
