module

public import SpatialRelaxation.TensorDiffusionError
public import SpatialRelaxation.EulerCapSample
public import SpatialRelaxation.TensorPathProfile
public import SpatialRelaxation.EulerReactionTaylor

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- The reaction remainder is uniform over all the mesh points and
paths. The spatial multiplier need only be measurable and bounded. -/
theorem tensor_reaction_increment {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {S E : Type*} [Fintype S] [Fintype E]
    (N : Network S E) {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : S → ℝ} {lo hi Z : ℝ} {τ H : ℝ} (p : TensorPath U N q lo hi Z τ H) (j : ℕ)
      (η : (Fin n → ℝ) → ℝ) {M : ℝ}, Measurable η → 0 ≤ M →
      (∀ᵐ x ∂domainMeasure U, |η x| ≤ M) →
      |(∫ x, η x * φ (p.Φ ((p.w j).val x) τ) ∂domainMeasure U) - eulerProbe φ η (p.w j) -
        τ*(∫ x, η x * fderiv ℝ φ ((p.w j).val x) (N.field ((p.w j).val x)) ∂domainMeasure U)| ≤
          M*C*τ^2 := by
  obtain ⟨C,cp,rem⟩ := euler_reaction_taylor N sm kg
  refine ⟨C,cp,?_⟩
  intro q lo hi Z τ H p j η M mη mp bη
  let u := (p.w j).val
  obtain ⟨K,hK⟩ := (p.w j).box
  have wt (F : (S → ℝ) → ℝ) (ct : Continuous F) :
      Integrable (fun x => η x * F (u x)) (domainMeasure U) := by
    have b : ∀ᵐ x ∂domainMeasure U, ‖η x‖ ≤ M := by simpa only [Real.norm_eq_abs] using bη
    apply Integrable.bdd_mul _ mη.aestronglyMeasurable b
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => K)).exists_bound_of_continuousOn
      ct.continuousOn
    refine (integrable_const B).mono' (ct.measurable.comp (p.w j).meas).aestronglyMeasurable ?_
    filter_upwards [hK] with x hx
    exact hB (u x) ⟨fun i => (hx i).1,fun i => (hx i).2⟩
  have field : Continuous N.field := by
    apply continuous_pi
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  let F := fun z => fderiv ℝ φ z (N.field z)
  have ia := wt (fun z => φ (p.Φ z τ)) (sm.continuous.comp (p.ct τ p.tp.le))
  have ib := wt φ sm.continuous
  have ic := wt F ((sm.continuous_fderiv (by simp)).clm_apply field)
  have iab : Integrable (fun x => η x * φ (p.Φ (u x) τ) - η x * φ (u x)) (domainMeasure U) := ia.sub ib
  unfold eulerProbe
  rw [← integral_sub ia ib,← integral_const_mul,← integral_sub iab (ic.const_mul τ),
      ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M*C*τ^2) ?_).trans (by simp)
  filter_upwards [hK,bη] with x hx bx
  have law := p.flow (u x) (fun i => (hx i).1)
  have r := rem _ law.2.2.2.1 τ p.tp.le
  rw [law.1] at r
  rw [Real.norm_eq_abs,mul_left_comm τ,← mul_sub,← mul_sub,abs_mul,mul_assoc M]
  exact mul_le_mul bx r (abs_nonneg _) mp

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo τ H D M : ℝ} {q : S → ℝ}

theorem tensor_cap_balance (hi Z A : ℝ) (hq : N.Balanced q) (lp : 0 < lo)
    (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ H : ℝ) (p : TensorPath U N q lo hi Z τ H)
        (η : ℕ → (Fin n → ℝ) → ℝ) (a : ℕ → (Fin n → ℝ) → Fin n → ℝ),
        (∀ j, Measurable (η j)) → (∀ j, SobolevGradient (domainMeasure U) (η j) (a j)) →
        (∀ j, ∀ᵐ x ∂domainMeasure U, |η j x| ≤ M) → ∀ m : ℕ,
      (∑ j ∈ Finset.range m,
        |eulerProbe φ (η j) (p.w (j+1)) - eulerProbe φ (η j) (p.w j) +
        τ*(∫ x, tensorFirstPart (p.C j) φ (p.g j) (a j) x ∂domainMeasure U) -
        τ*(∫ x, η j x * fderiv ℝ φ ((p.w j).val x) (N.field ((p.w j).val x))
          ∂domainMeasure U)|) ≤ C/R*H + m*(B*τ^2) := by
  obtain ⟨C,cp,hc⟩ := tensor_cap_defect (U := U) hi Z A hq lp mp
  refine ⟨C,cp,?_⟩
  intro R hr i
  obtain ⟨φ,sm,kg,eq,eq1,bd⟩ := hc R hr i
  obtain ⟨K,kp,react⟩ := tensor_reaction_increment (U := U) N sm kg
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

theorem tensor_cap_sample (hi Z A : ℝ) (hq : N.Balanced q) (lp : 0 < lo)
    (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ H : ℝ) (p : TensorPath U N q lo hi Z τ H)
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
          tensorFirstPart (p.C ⌊t/τ⌋₊) φ (p.g ⌊t/τ⌋₊) (a ((⌊t/τ⌋₊:ℝ)*τ)) x ∂domainMeasure U)| ≤
        C/R*H + T*B*τ := by
  obtain ⟨C,cp,hc⟩ := tensor_cap_balance (U := U) hi Z A hq lp mp
  refine ⟨C,cp,?_⟩
  intro R hr i
  obtain ⟨φ,sm,kg,eq,eq1,B,bp,bd⟩ := hc R hr i
  refine ⟨φ,sm,kg,eq,eq1,B,bp,?_⟩
  intro τ H p η a T ht up me hv vb stop
  let P := fun (j k : ℕ) => eulerProbe φ (η (j*τ)) (p.w k)
  let W := fun j : ℕ => eulerInitial N φ (η (j*τ)) (p.w j)
  let D := fun j : ℕ => ∫ x, tensorFirstPart (p.C j) φ (p.g j) (a (j*τ)) x ∂domainMeasure U
  have hstop (j : ℕ) (h : T-τ ≤ j*τ) : (∀ k, P j k = 0) ∧ W j = 0 ∧ D j = 0 := by
    obtain ⟨e,f⟩ := stop (j*τ) (by linarith)
    simp [P,W,D,eulerInitial,eulerProbe,tensorFirstPart,e,f]
  have jp (j : ℕ) : 0 ≤ j*τ := mul_nonneg (Nat.cast_nonneg j) p.tp.le
  have h := euler_grid_balance p.tp ht bp P W D hstop
    (bd τ H p (fun j => η (j*τ)) (fun j => a (j*τ))
      (fun j => me _ (jp j)) (fun j => hv _ (jp j)) (fun j => vb _ (jp j)))
  simp only [P,W,D,Nat.cast_zero,zero_mul,Nat.cast_add,Nat.cast_one] at h
  exact h

end SpatialRDAttractor.Entry
