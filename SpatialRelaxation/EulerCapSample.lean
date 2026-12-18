module

public import SpatialRelaxation.EulerCapBalance
public import SpatialRelaxation.EulerTelescope
public import SpatialRelaxation.EulerTestsAE

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo τ H D M : ℝ} {q d : S → ℝ}

noncomputable def eulerInitial (N : Network S E) (φ : (S → ℝ) → ℝ)
    (η : (Fin n → ℝ) → ℝ) (w : EulerProfile U S) :=
  ∫ x, η x * fderiv ℝ φ (w.val x) (N.field (w.val x)) ∂domainMeasure U

theorem euler_cap_sample (A : ℝ) (hq : N.Balanced q) (lp : 0 < lo)
    (hd : ∀ i, lo ≤ d i) (db : ∀ i, d i ≤ D) (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ H : ℝ) (p : EulerPath U N q d τ H)
        (η : ℝ → (Fin n → ℝ) → ℝ) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ) (T : ℝ),
        0 ≤ T → τ ≤ 1 →
        (∀ t ≥ 0, Measurable (η t)) →
        (∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t)) →
        (∀ t ≥ 0, ∀ᵐ x ∂domainMeasure U, |η t x| ≤ M) →
        (∀ t ≥ T-1, η t = 0 ∧ a t = 0) →
      |eulerProbe φ (η 0) (p.w 0) + τ*eulerInitial N φ (η 0) (p.w 0) +
        (∫ t in Ico (0:ℝ) T,
          (eulerProbe φ (η (((⌊t/τ⌋₊:ℝ)+1)*τ)) (p.w (⌊t/τ⌋₊+1)) -
           eulerProbe φ (η ((⌊t/τ⌋₊:ℝ)*τ)) (p.w (⌊t/τ⌋₊+1)))/τ) +
        (∫ t in Ico (0:ℝ) T, ∫ x, η (((⌊t/τ⌋₊:ℝ)+1)*τ) x *
          fderiv ℝ φ (p.profile (t,x)) (N.field (p.profile (t,x))) ∂domainMeasure U) -
        (∫ t in Ico (0:ℝ) T, ∫ x,
          eulerFirst d φ (p.g ⌊t/τ⌋₊) (a ((⌊t/τ⌋₊:ℝ)*τ)) x ∂domainMeasure U)| ≤
        C/R*H + T*B*τ := by
  obtain ⟨C,cp,hc⟩ := euler_cap_balance (U := U) A hq lp hd db mp
  refine ⟨C,cp,?_⟩
  intro R hr i
  obtain ⟨φ,sm,kg,eq,eq1,B,bp,bd⟩ := hc R hr i
  refine ⟨φ,sm,kg,eq,eq1,B,bp,?_⟩
  intro τ H p η a T ht up me hv vb stop
  let P := fun (j k : ℕ) => eulerProbe φ (η (j*τ)) (p.w k)
  let W := fun j : ℕ => eulerInitial N φ (η (j*τ)) (p.w j)
  let D := fun j : ℕ => ∫ x, eulerFirst d φ (p.g j) (a (j*τ)) x ∂domainMeasure U
  have hstop (j : ℕ) (h : T-τ ≤ j*τ) : (∀ k, P j k = 0) ∧ W j = 0 ∧ D j = 0 := by
    obtain ⟨e,f⟩ := stop (j*τ) (by linarith)
    simp [P,W,D,eulerInitial,eulerProbe,eulerFirst,e,f]
  have jp (j : ℕ) : 0 ≤ j*τ := mul_nonneg (Nat.cast_nonneg j) p.tp.le
  have h := euler_grid_balance p.tp ht bp P W D hstop
    (bd τ H p (fun j => η (j*τ)) (fun j => a (j*τ))
      (fun j => me _ (jp j)) (fun j => hv _ (jp j)) (fun j => vb _ (jp j)))
  simp only [P,W,D,Nat.cast_zero,zero_mul,Nat.cast_add,Nat.cast_one] at h
  exact h

end SpatialRDAttractor.Entry
