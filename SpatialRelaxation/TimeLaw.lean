module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Time testing and spatial cutoffs adapted from the Apache-2.0 conservative
companion, Parts 01, 02, 18 and 21. These facts use no kinetic assumptions. -/

@[expose] public section

/-! ### EntryTimePrimitive -/

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {F V ψ : ℝ → ℝ} {T b : ℝ}

/-- Time-distribution identity after testing by a concentration function.
The trace is prescribed only at zero. -/
def TimeLaw (F V : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ T > (0:ℝ), ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ t ≥ T, ψ t = 0) →
      (∫ s in (0:ℝ)..T, ψ s * V s) =
        -ψ 0*b - ∫ s in (0:ℝ)..T, deriv ψ s * F s

noncomputable def primitive (b : ℝ) (V : ℝ → ℝ) (t : ℝ) := b + ∫ s in (0:ℝ)..t, V s

theorem primitiveAC (b : ℝ) (iv : IntervalIntegrable V volume 0 T) :
    AbsolutelyContinuousOnInterval (primitive b V) 0 T := by
  have c : ContDiffOn ℝ 1 (fun _ : ℝ => b) (uIcc 0 T) := contDiffOn_const
  exact c.absolutelyContinuousOnInterval.add
    (iv.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))

theorem primitiveParts (b : ℝ) (iv : IntervalIntegrable V volume 0 T)
    (sm : ContDiff ℝ ∞ ψ) (off : ψ T = 0) :
    (∫ s in (0:ℝ)..T, ψ s * V s) =
      -ψ 0*b - ∫ s in (0:ℝ)..T, deriv ψ s * primitive b V s := by
  have c : ContDiffOn ℝ 1 ψ (uIcc 0 T) := (sm.of_le (by decide)).contDiffOn
  have e := c.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul (primitiveAC b iv)
  rw [off,zero_mul,zero_sub,← neg_mul,show primitive b V 0 = b by simp [primitive]] at e
  refine Eq.trans ?_ e
  apply intervalIntegral.integral_congr_ae
  filter_upwards [iv.ae_hasDerivAt_integral] with t h ht
  have j : t ∈ uIcc (0:ℝ) T := by grind [uIcc,uIoc]
  have r : HasDerivAt (primitive b V) (V t) t := (h j 0 (by simp)).const_add b
  rw [r.deriv]

theorem timeProbe {φ : ℝ → ℝ} (c : ContDiff ℝ ∞ φ) (sub : tsupport φ ⊆ Ioo 0 T) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ t ≥ T, ψ t = 0) ∧ ∀ t ≥ 0, deriv ψ t = -φ t := by
  let f := fun t => ∫ s in t..T, φ s
  have d (t) : HasDerivAt f (-φ t) t :=
    intervalIntegral.integral_hasDerivAt_left (c.continuous.intervalIntegrable _ _)
      (c.continuous.stronglyMeasurableAtFilter _ _) c.continuous.continuousAt
  have s : ContDiff ℝ ∞ f := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (d t).differentiableAt,?_⟩
    rw [show deriv f = -φ from funext fun t => (d t).deriv]
    exact c.neg
  let ψ := fun t => smoothTransition (t+2)*f t
  have off (t : ℝ) (ht : T ≤ t) : ψ t = 0 := by
    have e : f t = 0 := by
      unfold f
      rw [intervalIntegral.integral_of_ge ht,neg_eq_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z m
      exact Classical.byContradiction fun h => (sub (subset_tsupport φ h)).2.not_ge m.1.le
    exact mul_eq_zero_of_right _ e
  refine ⟨ψ,(smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => t+2)
    by fun_prop)).mul s,?_,off,?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (-2:ℝ)) (b := T))
      (isClosed_tsupport ψ) (closure_minimal ?_ isClosed_Icc)
    intro t ht
    constructor
    · by_contra! l
      exact ht (by unfold ψ; rw [smoothTransition.zero_of_nonpos (by linarith),zero_mul])
    · by_contra! l
      exact ht (off _ l.le)
  intro t ht
  have e : ψ =ᶠ[𝓝 t] f := by
    filter_upwards [lt_mem_nhds (by linarith : (-1:ℝ)<t)] with z hz
    unfold ψ
    rw [smoothTransition.one_of_one_le (by linarith),one_mul]
  exact e.deriv_eq.trans (d t).deriv

end SpatialRDAttractor.Entry

end

/-! ### EntryTimeEndpoint -/

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {F V ψ : ℝ → ℝ} {T b : ℝ}

theorem TimeLaw.onInterval (h : TimeLaw F V b) (tp : 0 < T)
    (fv : IntervalIntegrable F volume 0 T) (iv : IntervalIntegrable V volume 0 T) :
    ∀ᵐ t, t ∈ Ioo 0 T → F t = primitive b V t := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 T)
  have iw : IntervalIntegrable (primitive b V) volume 0 T :=
    (primitiveAC b iv).continuousOn.intervalIntegrable
  let f := fun t => F t - primitive b V t
  have fi : Integrable f m := by
    have a := intervalIntegrable_iff.mp (fv.sub iw)
    rw [uIoc_of_le tp.le] at a
    exact a
  have z : ∀ᵐ t ∂m, t ∈ Ioo 0 T → f t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (fi.locallyIntegrable.locallyIntegrableOn _)
    intro φ sm _ sub
    obtain ⟨ψ,c,k,off,d⟩ := timeProbe sm sub
    have a := h T tp ψ c k off
    have e := primitiveParts b iv c (off T le_rfl)
    have j (g : ℝ → ℝ) : (∫ s in (0:ℝ)..T, deriv ψ s * g s) =
        -(∫ s in (0:ℝ)..T, φ s * g s) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le tp.le] at ht
      change deriv ψ t * g t = -(φ t * g t)
      rw [d t ht.1,neg_mul]
    rw [j F] at a
    rw [j (primitive b V)] at e
    change (∫ t in Ioc 0 T, φ t * (F t - primitive b V t)) = 0
    simp only [mul_sub]
    rw [← intervalIntegral.integral_of_le tp.le, intervalIntegral.integral_sub
      (fv.continuousOn_mul sm.continuous.continuousOn)
      (iw.continuousOn_mul sm.continuous.continuousOn)]
    linarith only [a,e]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp z] with t a ht
  exact sub_eq_zero.mp (a ⟨ht.1,ht.2.le⟩ ht)

theorem TimeLaw.endpoint (h : TimeLaw F V b)
    (fv : ∀ T, 0 < T → IntervalIntegrable F volume 0 T)
    (iv : ∀ T, 0 < T → IntervalIntegrable V volume 0 T) :
    ∀ᵐ t, 0 ≤ t → F t = b + ∫ s in (0:ℝ)..t, V s := by
  have a (j : ℕ) : ∀ᵐ t, t ∈ Ioo 0 ((j:ℝ)+1) → F t = primitive b V t :=
    h.onInterval (by positivity) (fv _ (by positivity)) (iv _ (by positivity))
  have nz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_all_iff.mpr a,nz] with t l z tp
  obtain ⟨j,hj⟩ := exists_nat_gt t
  exact l j ⟨lt_of_le_of_ne tp (Ne.symm z),hj.trans (lt_add_one _)⟩

end SpatialRDAttractor.Entry

end

open scoped ContDiff
namespace SpatialRDAttractor
section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem along {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : X → B} (x v : X) (h : DifferentiableAt ℝ f x) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 := by
  have l : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) l (by simp)

end
namespace Correction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
theorem scalarSlope {P : ℝ → ℝ} (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ P (f x)) (v : E) :
    fderiv ℝ (fun y => P (f y)) x v = deriv P (f x)*fderiv ℝ f x v := by
  have t := along x v ((b.comp x a).differentiableAt (by decide))
  have j := along x v (a.differentiableAt (by decide))
  have h := (b.differentiableAt (by decide)).hasDerivAt.comp_of_eq (0:ℝ) j (by simp)
  exact t.unique h

end Correction
end SpatialRDAttractor

/-! ### EntryNeumannCut -/

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {T : ℝ}

theorem spatialProbe (bd : Bornology.IsBounded U) :
    ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ x ∈ U, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨R,b⟩ := bd.subset_ball 0
  let χ := fun x : Fin n → ℝ => ∏ i,
    smoothTransition (R+1-x i) * smoothTransition (R+1+x i)
  refine ⟨χ,?_,?_,?_⟩
  · refine contDiff_prod (f := fun i (x : Fin n → ℝ) =>
      smoothTransition (R+1-x i) * smoothTransition (R+1+x i)) fun i _ => ?_
    exact (smoothTransition.contDiff.comp
      (show ContDiff ℝ ∞ (fun x : Fin n → ℝ => R+1-x i) by fun_prop)).mul
      (smoothTransition.contDiff.comp
        (show ContDiff ℝ ∞ (fun x : Fin n → ℝ => R+1+x i) by fun_prop))
  · refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := fun _ : Fin n => -(R+1)) (b := fun _ => R+1))
      (isClosed_tsupport χ) (closure_minimal ?_ isClosed_Icc)
    intro x hx
    constructor
    · intro i
      change -(R+1) ≤ x i
      by_contra! l
      apply hx
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [smoothTransition.zero_of_nonpos (by linarith : R+1+x i ≤ 0),mul_zero])
    intro i
    change x i ≤ R+1
    by_contra! l
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [smoothTransition.zero_of_nonpos (by linarith : R+1-x i ≤ 0),zero_mul])
  intro x hx
  filter_upwards [Metric.isOpen_ball.mem_nhds (b hx)] with y hy
  rw [Metric.mem_ball,dist_zero_right] at hy
  refine Finset.prod_eq_one fun i _ => ?_
  have t : |y i| < R := (Real.norm_eq_abs _).symm.trans_lt ((norm_le_pi_norm y i).trans_lt hy)
  obtain ⟨l,u⟩ := abs_lt.mp t
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1-y i),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ R+1+y i),one_mul]

theorem spaceTimeProbe (bd : Bornology.IsBounded U)
    {ψ : ℝ → ℝ} (s : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ)
    (off : ∀ t ≥ T, ψ t = 0) :
    ∃ η : ℝ × (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ t ≥ T, ∀ x, η (t,x) = 0) ∧ ∀ t, ∀ x ∈ U,
        η (t,x) = ψ t ∧ fderiv ℝ η (t,x) (1,0) = deriv ψ t ∧
        ∀ v : Fin n → ℝ, fderiv ℝ η (t,x) (0,v) = 0 := by
  obtain ⟨χ,c,h,a⟩ := spatialProbe bd
  let η := fun z : ℝ × (Fin n → ℝ) => ψ z.1*χ z.2
  refine ⟨η,(s.comp contDiff_fst).mul (c.comp contDiff_snd),?_,?_,?_⟩
  · have m : IsCompact (tsupport ψ ×ˢ tsupport χ) := IsCompact.prod k h
    refine IsCompact.of_isClosed_subset m
      (isClosed_tsupport η) (closure_minimal ?_ m.isClosed)
    intro z nz
    have e := mul_ne_zero_iff.mp (show ψ z.1*χ z.2 ≠ 0 from nz)
    exact ⟨subset_tsupport _ e.1,subset_tsupport _ e.2⟩
  · intro t ht x
    simp only [η,off _ ht,zero_mul]
  intro t x hx
  have e : η =ᶠ[𝓝 (t,x)] fun z => ψ z.1 := by
    filter_upwards [continuousAt_snd.eventually (a x hx)] with y hy
    exact (congrArg (fun r => ψ y.1*r) hy).trans (mul_one _)
  have u : ContDiffAt ℝ ∞ (Prod.fst : ℝ × (Fin n → ℝ) → ℝ) (t,x) := contDiffAt_fst
  refine ⟨e.self_of_nhds,?_,?_⟩
  · rw [e.fderiv_eq,Correction.scalarSlope u s.contDiffAt,fderiv_fst]
    simp
  intro v
  rw [e.fderiv_eq,Correction.scalarSlope u s.contDiffAt,fderiv_fst]
  simp

end SpatialRDAttractor.Entry

end
