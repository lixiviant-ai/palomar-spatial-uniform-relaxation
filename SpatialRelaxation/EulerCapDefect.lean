module

public import SpatialRelaxation.EulerDefect
public import SpatialRelaxation.EulerCap
public import SpatialRelaxation.EulerJumpError
public import SpatialRelaxation.EulerHessianError

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo τ H D M : ℝ} {q d : S → ℝ}

noncomputable def eulerQuadratic (d : S → ℝ) (φ : (S → ℝ) → ℝ)
    (g : S → neumannForm U) (x : Fin n → ℝ) :=
  let z := fun i => formInclusion U (g i) x
  let r := fun k i => (g i).val.snd k x
  ∑ k, ∑ i, d i * r k i * fderiv ℝ (fderiv ℝ φ) z (r k) (Pi.single i 1)

theorem euler_cap_defect (A : ℝ) (hq : N.Balanced q) (lp : 0 < lo)
    (hd : ∀ i, lo ≤ d i) (db : ∀ i, d i ≤ D) (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∀ (τ H : ℝ) (p : EulerPath U N q d τ H)
        (η : ℕ → (Fin n → ℝ) → ℝ), (∀ j, Measurable (η j)) →
        (∀ j, ∀ᵐ x ∂domainMeasure U, |η j x| ≤ M) → ∀ m : ℕ,
      let y := fun j => (p.w (j+1)).val
      let f := fun j x => p.Φ ((p.w j).val x) τ
      (∑ j ∈ Finset.range m,
        (|∫ x, η j x * (φ (f j x)-φ (y j x)-fderiv ℝ φ (y j x) (f j x-y j x))
            ∂domainMeasure U| +
        τ * ∫ x, |η j x * eulerQuadratic d φ (p.g j) x| ∂domainMeasure U)) ≤
        C/R*H := by
  obtain ⟨K,kp,hk⟩ := euler_cap S A
  refine ⟨M*(2*K)+M*(K*(1+D^2))/lo,by positivity,?_⟩
  intro R hr i
  have rp := zero_lt_one.trans_le hr
  obtain ⟨φ,sm,supp,eq,eq1,hb,tay⟩ := hk R hr i
  refine ⟨φ,sm,supp,eq,eq1,?_⟩
  intro τ H p η me eb m y f
  have e : (M*(2*K)+M*(K*(1+D^2))/lo)/R =
      M*(2*K/R)+M*(K/R*(1+D^2))/lo := by ring
  rw [e]
  refine p.defect hq lp hd (by positivity) (by positivity)
    (fun j => ∫ x, η j x * (φ (f j x)-φ (y j x)-fderiv ℝ φ (y j x) (f j x-y j x))
      ∂domainMeasure U) (fun j x => η j x * eulerQuadratic d φ (p.g j) x) ?_ ?_ m
  · intro j
    exact (p.pair j).jump_error hq.1 (p.ct τ p.tp.le)
      (fun z hz => ⟨(p.flow z hz).2.2.1 τ p.tp.le,(p.flow z hz).2.2.2.2 τ p.tp.le⟩)
      (by positivity) sm (me j) mp (eb j) tay
  · intro j
    obtain ⟨_,b⟩ := (p.w (j+1)).box
    rw [(p.pair j).1] at b
    filter_upwards [b,eb j] with x hx hη
    rw [abs_mul,mul_assoc M]
    refine mul_le_mul hη ?_ (abs_nonneg _) mp
    exact euler_hessian_error (by positivity) hb (fun l => lp.le.trans (hd l)) db
      (fun l => formInclusion U (p.g j l) x) (fun k l => (p.g j l).val.snd k x)
      (fun l => (hx l).1)

end SpatialRDAttractor.Entry
