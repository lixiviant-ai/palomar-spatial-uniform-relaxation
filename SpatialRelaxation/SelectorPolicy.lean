module

/- Adapted from spatial-global-attractor, Spatial/Part08.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import SpatialRelaxation.SelectorTree
public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.SelectorCounts
public import SpatialRelaxation.SelectorDemand
public import SpatialRelaxation.SelectorHessian

@[expose] public section

/-! ### EntryIntegrable -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {d : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}

theorem sliceIntegrable (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (mu : Measurable (Function.uncurry u)) (mp : Measurable (Function.uncurry p))
    (energy : ∀ t, 0 ≤ t → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (Ioc 0 t)).prod μ))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ j, 0 ≤ u t x j)
    (m₀ : Measurable u₀) (pos : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u₀ x j)
    (i₀ : ∀ j, Integrable (fun x => u₀ x j) μ) (cons : N.Conservative) :
    ∀ᵐ t, 0 ≤ t → ∀ j, Integrable (fun x => u t x j) μ := by
  obtain ⟨w,wp,hw⟩ := cons
  obtain ⟨g,s,k,h⟩ := buildCut wp w
  have d₁ (n) := dilateJet (heightPos n) s k
  have tr (n) := sol.identity _ (d₁ n).1 (d₁ n).2.1
  filter_upwards [nn,ae_all_iff.mpr tr] with t a b tp
  have mt : Measurable (u t) := mu.comp (measurable_const.prodMk measurable_id)
  have r := limitRate s k h hw hw (productNonneg mu nn t) mu mp (energy t tp) d
  have z := (limitValue s k h hw hw pos m₀ i₀).add r
  refine finiteMass s k h hw wp mt (a tp) (z.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  have e := b n tp
  have iv := (velocityIntegrable _ N.field N.continuousField d _ _ mu mp
    (energy t tp) _ (d₁ n).1 (d₁ n).2.1).1
  rw [intervalIntegral.integral_of_le tp] at e
  exact (congrArg (fun y => (∫ x, dilate (height n) g (u₀ x) ∂μ) + y)
    (integral_prod _ iv)).trans e.symm

end SpatialBarrier.Entry

end

/-! ### EntryFisher -/

section

open MeasureTheory Set Real Filter
namespace SpatialBarrier.Entry

variable {S K Ω : Type*} [Fintype S] [Fintype K] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ → Ω → K → S → ℝ} {B : ℝ → ℝ}

theorem fisherNorm (v : K → S → ℝ) : ‖v‖^2 ≤ fisherSum v := by
  have fp : 0 ≤ fisherSum v := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : ‖v‖ ≤ √(fisherSum v) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs,← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    exact (Finset.single_le_sum (f := fun k => (v j k)^2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun k => ∑ l, (v k l)^2)
        (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans_eq (sq_sqrt fp)

theorem fisherIntegrable {τ : Measure ℝ} (mp : Measurable (Function.uncurry p)) (ib : Integrable B τ)
    (h : ∀ᵐ t ∂τ, Integrable (fun x => fisherSum (p t x)) μ ∧
      (∫ x, fisherSum (p t x) ∂μ) ≤ B t) :
    Integrable (fun z : ℝ × Ω => fisherSum (p z.1 z.2)) (τ.prod μ) := by
  let F := fun z : ℝ × Ω => fisherSum (p z.1 z.2)
  have cm : Continuous (fisherSum (K := K) (S := S)) := by unfold fisherSum; fun_prop
  have fm : Measurable F := cm.measurable.comp mp
  refine (integrable_prod_iff (f := F) fm.aestronglyMeasurable).mpr
    ⟨h.mono fun _ a => a.1,?_⟩
  refine Integrable.mono' ib (fm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable) ?_
  filter_upwards [h] with t a
  have e (x) : ‖F (t,x)‖ = fisherSum (p t x) := Real.norm_of_nonneg
    ((sq_nonneg _).trans (fisherNorm (p t x)))
  simp only [e]
  rw [Real.norm_of_nonneg (integral_nonneg fun x => (sq_nonneg _).trans (fisherNorm (p t x)))]
  exact a.2

theorem fisherLocal (mp : Measurable (Function.uncurry p)) (ib : IntegrableOn B (Ioi 0))
    (h : ∀ᵐ t ∂volume.restrict (Ioi 0), Integrable (fun x => fisherSum (p t x)) μ ∧
      (∫ x, fisherSum (p t x) ∂μ) ≤ B t) (a b : ℝ) (ap : 0 ≤ a) (bp : 0 ≤ b) :
    Integrable (fun z : ℝ × Ω => ‖p z.1 z.2‖^2) ((volume.restrict (uIoc a b)).prod μ) := by
  have s : uIoc a b ⊆ Ioi (0:ℝ) := fun _ v => (le_min ap bp).trans_lt v.1
  have im := fisherIntegrable mp (ib.mono_set s) (ae_restrict_of_ae_restrict_of_subset s h)
  refine im.mono' (mp.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact fisherNorm _

end SpatialBarrier.Entry

end

/-! ### EntryPositive -/

section

open MeasureTheory
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {X S Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype S]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {u u₀ : X → S → ℝ} {y : Y → S → ℝ}

theorem positiveSlice (m : Measurable u) (p : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u x j)
    (m₀ : Measurable u₀) (s : ∀ᵐ x ∂μ, ∀ j, 0 < u₀ x j)
    (m' : Measurable y) (q : ∀ᵐ x ∂ν, ∀ j, 0 ≤ y x j)
    (i : S) (w : S → ℝ) (B : ℝ)
    (b : ∀ n, ∃ C : ℝ, ∀ l,
      (∫ x, test (cutoff w (height n)) i (radius l) (u x) ∂μ) ≤
      (∫ x, test (cutoff w (height n)) i (radius l) (u₀ x) ∂μ) +
       C*(∫ z, charge (radius l) (y z i) ∂ν) + B/height n) :
    ∀ᵐ x ∂μ, 0 < u x i := by
  let f := fun n x => cutoff w (height n) (u x)*cutoff w (height n) (u x)*zeroSet (u x i)
  have h (n) : (∫ x, f n x ∂μ) ≤ B/height n := by
    obtain ⟨C,t⟩ := b n
    have l := testIntegral m₀ (s.mono fun _ a j => (a j).le) i w (height n)
    have z : (∫ x, cutoff w (height n) (u₀ x)*cutoff w (height n) (u₀ x)*
        zeroSet (u₀ x i) ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [s] with x e
      simp [zeroSet,(e i).ne']
    rw [z] at l
    have k := le_of_tendsto_of_tendsto (testIntegral m p i w (height n))
      ((l.add ((chargeIntegral m' q i).const_mul C)).add_const (B/height n))
      (Eventually.of_forall t)
    simpa only [zero_add,mul_zero] using! k
  have mz : Measurable (fun x => zeroSet (u x i)) := by
    unfold zeroSet
    exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp m)
      measurable_const) measurable_const measurable_const
  have zb (x) : ‖zeroSet (u x i)‖ ≤ 1 := by unfold zeroSet; split <;> simp
  have lim : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, zeroSet (u x i) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have c : Continuous (cutoff w (height n)) := continuous_iff_continuousAt.mpr
        fun v => (cutoffSmooth w v _).diff.continuousAt
      exact (((c.measurable.comp m).mul (c.measurable.comp m)).mul mz).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      have a := cutoffRange w (u x) (height n)
      unfold f
      rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg a.1]
      exact (mul_le_mul (mul_le_mul a.2 a.2 a.1 zero_le_one) (zb x) (norm_nonneg _)
        (by norm_num)).trans_eq (by norm_num)
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [heightTop.eventually (eventually_ge_atTop (mass w (u x)))] with n e
    simp [f,cutoffOne (heightPos n) e]
  have j : Tendsto (fun n => B / height n) atTop (𝓝 0) := by
    simpa only [radius,mul_one_div,mul_zero] using! radiusZero.const_mul B
  have e := le_of_tendsto_of_tendsto lim j (Eventually.of_forall h)
  have pos (x) : 0 ≤ zeroSet (u x i) := by unfold zeroSet; split <;> norm_num
  have z := (integral_eq_zero_iff_of_nonneg pos
    ((integrable_const (1:ℝ)).mono' mz.aestronglyMeasurable (Eventually.of_forall zb))).mp
      (le_antisymm e (integral_nonneg pos))
  filter_upwards [z,p] with x r a
  refine (a i).lt_of_ne fun eq => ?_
  simp [zeroSet,← eq] at r

end SpatialBarrier.Entry

end

/-! ### EntryPositivity -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {d : S → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}

theorem positive (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (mu : Measurable (Function.uncurry u)) (mp : Measurable (Function.uncurry p))
    (energy : ∀ t, 0 ≤ t → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (Ioc 0 t)).prod μ))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ j, 0 ≤ u t x j)
    (m₀ : Measurable u₀) (pos : ∀ᵐ x ∂μ, ∀ j, 0 < u₀ x j)
    (cons : N.Conservative) (dp : ∀ i, 0 < d i) :
    ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 < u t x i := by
  obtain ⟨w,wp,inv⟩ := cons
  obtain ⟨L,lp,bound⟩ := cutoffBound
  choose C _ h using fun i n => reaction wp inv i (heightPos n)
  have tr (i : S) (n l : ℕ) := initialTest sol mu mp energy nn pos wp (heightPos n)
    (radiusPos l) (dp i) lp bound (h i n _ (radiusPos l))
  filter_upwards [nn,ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ae_all_iff.mpr (tr i n)]
    with t e eq tp
  apply ae_all_iff.mpr
  intro i
  have mt : Measurable (u t) := mu.comp (measurable_const.prodMk measurable_id)
  exact positiveSlice mt (e tp) m₀ pos mu (productNonneg mu nn t) i w
    (budget w d i L * ∫ q, fisherSum (p q.1 q.2) ∂(volume.restrict (Ioc 0 t)).prod μ)
    (fun n => ⟨C i n,fun l => eq i n l tp⟩)

end SpatialBarrier.Entry

end

/-! ### RootVariance -/

section

open Real MeasureTheory Filter

namespace SpatialBarrier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def rootVariance (μ : Measure Ω) (u : Ω → ℝ) :=
  ∫ x, (√(u x) - (∫ y, √(u y) ∂μ))^2 ∂μ

private theorem rootPoint {u : ℝ} (hu : 0 ≤ u) (a z t : ℝ) (ht : 0 < t) :
    t * |u-z| ≤ (1+t)*(√u-a)^2 + (t^2*a^2 + t*|a^2-z|) := by
  have g : t * |u-a^2| ≤ (1+t)*(√u-a)^2 + t^2*a^2 := by
    rw [← sq_sqrt hu]
    rw [sqrt_sq (sqrt_nonneg _)]
    rcases le_total 0 (√u^2-a^2) with h|h
    · rw [abs_of_nonneg h]
      nlinarith only [sq_nonneg (√u-a-t*a)]
    · rw [abs_of_nonpos h]
      nlinarith only [sq_nonneg (√u-a+t*a),mul_nonneg ht.le (sq_nonneg (√u-a))]
  linarith only [g,mul_le_mul_of_nonneg_left (abs_sub_le u (a^2) z) ht.le]

theorem varianceIdentity (u : Ω → ℝ) (hu : Integrable u μ)
    (hr : Integrable (fun x => √(u x)) μ) (pos : ∀ᵐ x ∂μ, 0 ≤ u x) :
    Integrable (fun x => (√(u x) - (∫ y, √(u y) ∂μ))^2) μ ∧
    rootVariance μ u = (∫ x, u x ∂μ) - (∫ y, √(u y) ∂μ)^2 := by
  let a := ∫ y, √(u y) ∂μ
  have h : (fun x => (√(u x) - a)^2) =ᵐ[μ] (fun x => u x - 2*a*√(u x) + a^2) := by
    filter_upwards [pos] with x hx
    rw [sub_sq, sq_sqrt hx]
    ring
  have h1 := hr.const_mul (2*a)
  have h3 : Integrable (fun x => u x - 2*a*√(u x)) μ := hu.sub h1
  have h2 : Integrable (fun _ : Ω => a^2) μ := integrable_const _
  refine ⟨((hu.sub h1).add h2).congr h.symm,?_⟩
  unfold rootVariance
  rw [integral_congr_ae h, integral_add h3 h2, integral_sub hu h1,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  unfold a
  ring

theorem varianceLimit (u : ℕ → Ω → ℝ) (z : ℝ)
    (hu : ∀ n, Integrable (u n) μ) (hr : ∀ n, Integrable (fun x => √(u n x)) μ)
    (pos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x)
    (m : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (nhds z))
    (v : Tendsto (fun n => rootVariance μ (u n)) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, |u n x-z| ∂μ) atTop (nhds 0) := by
  let a := fun n => ∫ x, √(u n x) ∂μ
  have id (n : ℕ) := varianceIdentity (u n) (hu n) (hr n) (pos n)
  have sq : Tendsto (fun n => a n ^ 2) atTop (nhds z) := by
    have l := m.sub v
    simp only [(id _).2, sub_sub_cancel, sub_zero] at l
    exact l
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro e he
  let t := e / (|z|+1)
  have ht : 0 < t := by unfold t; positivity
  have b : t*z < e := by
    rw [show t*z = e*z/(|z|+1) from div_mul_eq_mul_div _ _ _, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self z]) he
  have l := (v.const_mul (1+t)).add ((sq.const_mul (t^2)).add
    (((sq.sub_const z).abs).const_mul t))
  have k : (1+t)*0 + (t^2*z + t*|z-z|) < t*e := by
    rw [sub_self, abs_zero]
    nlinarith only [mul_lt_mul_of_pos_left b ht]
  filter_upwards [l.eventually (gt_mem_nhds k)] with n hn
  have hi := (id n).1.const_mul (1+t)
  have hc : Integrable (fun _ : Ω => t^2*a n^2+t*|a n^2-z|) μ := integrable_const _
  have le := integral_mono_ae (((hu n).sub (integrable_const z)).abs.const_mul t)
    (hi.add hc) (by
      filter_upwards [pos n] with x hx
      exact rootPoint hx (a n) z t ht)
  simp only [Pi.add_apply, Pi.sub_apply, integral_add hi hc, integral_const_mul,
    integral_const, probReal_univ, one_smul] at le
  exact lt_of_mul_lt_mul_left (le.trans_lt hn) ht.le

end SpatialBarrier

end

/-! ### EntryVelocity -/

section

open MeasureTheory
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K : Type*} [Fintype S] [Fintype E] [Fintype K] {q : S → ℝ}
    {N : Network S E} {g : (S → ℝ) → ℝ}

theorem compactVelocity (hq : N.Balanced q) (d : S → ℝ)
    (sm : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : S → ℝ, (∀ i, 0 < x i) → ∀ p : K → S → ℝ,
      |localVelocity N.field d g x (rootGradient x p)| ≤
      C*(fisherSum p + √(N.dissipation x q)) := by
  have c : IsCompact (tsupport g) := kg
  obtain ⟨A,a,h⟩ := compactField hq c
  obtain ⟨B,b,k⟩ := compactCurvature d c sm
  obtain ⟨L,l⟩ := c.exists_bound_of_continuousOn (sm.continuous_fderiv (by decide)).continuousOn
  let C := B + |L| * A
  have cp : 0 ≤ C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro x xp p
  have fp : 0 ≤ fisherSum p := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases e : x ∈ tsupport g
  · have z : |fderiv ℝ g x (N.field x)| ≤ C*√(N.dissipation x q) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ g x).le_opNorm _).trans ?_
      refine (mul_le_mul ((l x e).trans (le_abs_self _)) (h x e xp)
        (norm_nonneg _) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left b) (sqrt_nonneg _)
    unfold localVelocity
    rw [add_comm (fisherSum p),mul_add]
    refine (abs_sub _ _).trans (add_le_add z ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold fisherSum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (k x e (p i)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have e' : x ∉ tsupport (fderiv ℝ g) := fun r => e (tsupport_fderiv_subset ℝ r)
  unfold localVelocity
  rw [fderiv_of_notMem_tsupport ℝ e,fderiv_of_notMem_tsupport ℝ e']
  simp only [zero_apply,Finset.sum_const_zero,sub_zero,abs_zero]
  exact mul_nonneg cp (add_nonneg fp (sqrt_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → ℝ}

theorem rootInt [IsFiniteMeasure μ] (hu : Integrable u μ) (p : ∀ᵐ x ∂μ, 0 ≤ u x) :
    Integrable (fun x => √(u x)) μ := by
  refine (hu.add (integrable_const (1:ℝ))).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  filter_upwards [p] with x a
  rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  change √(u x) ≤ u x + 1
  nlinarith only [sq_nonneg (√(u x)-1),sq_sqrt a,a]

theorem rootMean [IsProbabilityMeasure μ] (hu : Integrable u μ) (p : ∀ᵐ x ∂μ, 0 ≤ u x)
    {B : ℝ} (ub : (∫ x, u x ∂μ) ≤ B) :
    (∫ x, √(u x) ∂μ) ≤ √B := by
  have v := (varianceIdentity u hu (rootInt hu p) p).2
  have h : 0 ≤ rootVariance μ u := integral_nonneg fun x => sq_nonneg _
  have t := sqrt_le_sqrt ((sub_nonneg.mp (v ▸ h : 0 ≤ (∫ x, u x ∂μ) -
    (∫ x, √(u x) ∂μ)^2)).trans ub)
  rw [sqrt_sq_eq_abs] at t
  exact (le_abs_self _).trans t

end SpatialBarrier.Entry

end

/-! ### NetworkEntropy -/

section

open Real

namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

theorem logMonomial (u q : S → ℝ) (hu : ∀ i, 0 < u i) (hq : ∀ i, 0 < q i)
    (a : S → ℕ) : log (monomial (u/q) a) = ∑ i, log (u i / q i) * (a i : ℝ) := by
  unfold monomial
  simp only [Pi.div_apply]
  rw [log_prod (fun i _ => (pow_pos (div_pos (hu i) (hq i)) (a i)).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow, mul_comm]

omit [Fintype I] in
theorem logInvariant {u q : S → ℝ} (hu : ∀ i, 0 < u i) (hq : ∀ i, 0 < q i)
    (edge : N.EdgeEqual u q) : N.Invariant (fun i => log (u i / q i)) := by
  intro e
  have h := congrArg log (edge e)
  rw [logMonomial u q hu hq, logMonomial u q hu hq] at h
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h.symm

omit [Fintype I] in
/-- A positive limit with the edge equalities and the conserved
linear quantities must be the reference point. -/
theorem positiveUnique {u q : S → ℝ} (hu : ∀ i, 0 < u i) (hq : ∀ i, 0 < q i)
    (edge : N.EdgeEqual u q) (cls : N.SameClass u q) : u = q := by
  have h := cls _ (N.logInvariant hu hq edge)
  let f := fun i => log (u i/q i) * (u i-q i)
  have strict (i : S) (ne : u i ≠ q i) : 0 < f i := by
    unfold f
    rw [log_div (hu i).ne' (hq i).ne']
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (log_lt_log (hu i) lt)) (sub_neg.mpr lt)
    · exact mul_pos (sub_pos.mpr (log_lt_log (hq i) gt)) (sub_pos.mpr gt)
  have nn (i : S) : 0 ≤ f i := by
    by_cases e : u i = q i
    · simp [f,e]
    exact (strict i e).le
  ext i
  by_contra ne
  have up := Finset.single_le_sum (f := f) (fun j _ => nn j) (Finset.mem_univ i)
  exact (strict i ne).not_ge (up.trans_eq h)

theorem entropyProduction {u q : S → ℝ} (hu : ∀ i, 0 < u i) (hq : N.Balanced q) :
    ∑ i, log (u i/q i) * N.field u i = -N.dissipation u q := by
  let a := monomial (u/q)
  have pa (v : S → ℕ) : 0 < a v := monomialPos (fun i => div_pos (hu i) (hq.1 i)) v
  have h (e : I) : (∑ i, log (u i/q i) * (N.flux u e *
      ((N.dst e i : ℝ) - (N.src e i : ℝ)))) =
      -(N.flux q e * directedCost (a (N.src e)) (a (N.dst e))) -
        N.flux q e * a (N.src e) + N.flux q e * a (N.dst e) := by
    simp_rw [mul_left_comm (log _) (N.flux u e), ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib]
    rw [← logMonomial u q hu hq.1, ← logMonomial u q hu hq.1,
      ← N.fluxScale u q hq.1 e]
    unfold directedCost
    rw [log_div (pa _).ne' (pa _).ne']
    unfold a
    ring
  unfold field
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hq.2 a, sub_add_cancel]
  rfl

end SpatialBarrier.Network

end

/-! ### DualMinimum -/

section

open Real Set

namespace SpatialBarrier.Network

private noncomputable def offset (q m : ℝ) := |2*m*(1-log (2*m/q))|

/-- A supporting tangent at log(2m/q) controls large positive
coordinates. The affine term alone controls negative coordinates. -/
theorem dualBound (q m x : ℝ) (hq : 0 < q) (hm : 0 < m) :
    m * |x| ≤ q * exp x - m*x + |2*m*(1-log (2*m/q))| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    have a := add_one_le_exp (x - log (2*m/q))
    rw [exp_sub, exp_log (by positivity : 0 < 2*m/q), div_div_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < 2*m)] at a
    linarith only [a, neg_le_abs (2*m*(1-log (2*m/q)))]
  · rw [abs_of_nonpos h]
    linarith [mul_pos hq (exp_pos x), abs_nonneg (2*m*(1-log (2*m/q)))]

variable {S I : Type*} [Fintype S] [Fintype I]

noncomputable def dualEnergy (q m w : S → ℝ) := ∑ i, (q i * exp (w i) - m i * w i)

variable (N : Network S I)

omit [Fintype I] in
theorem dualMinimum (q m : S → ℝ) (hq : ∀ i, 0 < q i) (hm : ∀ i, 0 < m i) :
    ∃ w, N.Invariant w ∧ ∀ v, N.Invariant v → dualEnergy q m w ≤ dualEnergy q m v := by
  let K := dualEnergy q m 0 + ∑ i, offset (q i) (m i)
  let box := Icc (fun i => -(K / m i)) (fun i => K / m i)
  have sub (v : S → ℝ) (h : dualEnergy q m v ≤ dualEnergy q m 0) : v ∈ box := by
    have bd (i : S) : |v i| ≤ K / m i := by
      rw [le_div_iff₀ (hm i), mul_comm]
      have nn (j : S) (_ : j ∈ Finset.univ) := mul_nonneg (hm j).le (abs_nonneg (v j))
      have hi := Finset.single_le_sum nn (Finset.mem_univ i)
      have sum := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => dualBound (q j) (m j) (v j) (hq j) (hm j))
      rw [Finset.sum_add_distrib] at sum
      exact hi.trans (sum.trans (add_le_add h le_rfl))
    exact ⟨fun i => (abs_le.mp (bd i)).1, fun i => (abs_le.mp (bd i)).2⟩
  have closed : IsClosed {v | N.Invariant v} := by
    unfold Invariant
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have cmp : IsCompact (box ∩ {v | N.Invariant v}) := isCompact_Icc.inter_right closed
  have zero : N.Invariant 0 := by simp [Invariant]
  have hc : Continuous (dualEnergy q m) := by unfold dualEnergy; fun_prop
  obtain ⟨w,hw,low⟩ := cmp.exists_isMinOn ⟨0,sub 0 le_rfl,zero⟩ hc.continuousOn
  refine ⟨w,hw.2,?_⟩
  intro v hv
  rcases le_total (dualEnergy q m v) (dualEnergy q m 0) with l|l
  · exact low ⟨sub v l,hv⟩
  · exact (low ⟨sub 0 le_rfl,zero⟩).trans l

end SpatialBarrier.Network

end

/-! ### BalancedClass -/

section

open Real

namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

noncomputable def tilt (q w : S → ℝ) := fun i => q i * exp (w i)

omit [Fintype I] in
theorem dualClass (q m w : S → ℝ) (hw : N.Invariant w)
    (low : ∀ v, N.Invariant v → dualEnergy q m w ≤ dualEnergy q m v) :
    N.SameClass (tilt q w) m := by
  intro h hh
  let path := fun t : ℝ => fun i => w i + t * h i
  have inv (t : ℝ) : N.Invariant (path t) := by
    intro e
    simp only [path, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw e, hh e, mul_zero, add_zero]
  have min : IsLocalMin (fun t => dualEnergy q m (path t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have z : path 0 = w := by ext; simp [path]
    change dualEnergy q m (path 0) ≤ dualEnergy q m (path t)
    rw [z]
    exact low _ (inv t)
  have d (i : S) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => q i * exp (path t i) - m i * path t i)
        (h i * (tilt q w i - m i)) 0 := by
    have a : HasDerivAt (fun t => path t i) (h i) 0 := by
      simpa [path] using! (((hasDerivAt_id' (0:ℝ)).mul_const (h i)).const_add (w i))
    convert! (a.exp.const_mul (q i)).sub (a.const_mul (m i)) using 1
    simp only [tilt, path, zero_mul, add_zero]
    ring
  exact (HasDerivAt.fun_sum d).deriv.symm.trans min.deriv_eq_zero

theorem tiltBalanced {q w : S → ℝ} (hq : N.Balanced q) (hw : N.Invariant w) :
    N.Balanced (tilt q w) := by
  have p (i : S) : 0 < tilt q w i := mul_pos (hq.1 i) (exp_pos _)
  have edge : N.EdgeEqual (tilt q w) q := by
    intro e
    have h := hw e
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h
    have m (a : S → ℕ) : log (monomial (tilt q w / q) a) = ∑ i, w i * (a i : ℝ) := by
      rw [logMonomial _ _ p hq.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tilt, mul_div_cancel_left₀ _ (hq.1 i).ne', log_exp]
    have mp (a : S → ℕ) : 0 < monomial (tilt q w / q) a :=
      monomialPos (fun i => div_pos (p i) (hq.1 i)) a
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (mp _)) (Set.mem_Ioi.mpr (mp _))
    rw [m, m]
    exact (sub_eq_zero.mp h).symm
  refine ⟨p,?_⟩
  intro f
  have h := hq.2 (fun a => monomial (tilt q w / q) a * f a)
  simp only [← mul_assoc] at h
  unfold EdgeEqual at edge
  simp_rw [← edge, N.fluxScale (tilt q w) q hq.1] at h
  exact h

theorem existsBalanced {q : S → ℝ} (hq : N.Balanced q)
    (m : S → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ z, N.Balanced z ∧ N.SameClass z m := by
  obtain ⟨w,hw,low⟩ := N.dualMinimum q m hq.1 hm
  exact ⟨tilt q w, N.tiltBalanced hq hw, N.dualClass q m w hw low⟩

end SpatialBarrier.Network

end

/-! ### RootDefect -/

section

open Real

namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

noncomputable def rootDefect (q u : S → ℝ) :=
  ∑ e, N.flux q e * (√(monomial (u/q) (N.src e)) - √(monomial (u/q) (N.dst e)))^2

theorem continuousDefect (q : S → ℝ) : Continuous (N.rootDefect q) := by
  unfold rootDefect monomial
  simp only [Pi.div_apply]
  fun_prop

theorem defectNonneg {q : S → ℝ} (hq : ∀ i, 0 < q i) (u : S → ℝ) :
    0 ≤ N.rootDefect q u := Finset.sum_nonneg fun e _ =>
  mul_nonneg (N.fluxPos hq e).le (sq_nonneg _)

theorem defectBound {q u : S → ℝ} (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i) :
    N.rootDefect q u ≤ N.dissipation u q := by
  have p (a : S → ℕ) := monomialPos (u := u/q) (fun i => div_pos (hu i) (hq i)) a
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (rootEntropy (p _) (p _)) (N.fluxPos hq e).le

theorem defectEdge {q u : S → ℝ} (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 ≤ u i)
    (h : N.rootDefect q u ≤ 0) : N.EdgeEqual u q := by
  have p (a : S → ℕ) : 0 ≤ monomial (u/q) a :=
    Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (hu i) (hq i).le) _
  intro e
  unfold rootDefect at h
  have b := (Finset.single_le_sum (fun j _ => mul_nonneg (N.fluxPos hq j).le
    (sq_nonneg (√(monomial (u/q) (N.src j)) - √(monomial (u/q) (N.dst j)))))
    (Finset.mem_univ e)).trans h
  by_contra ne
  have k : √(monomial (u/q) (N.src e)) ≠ √(monomial (u/q) (N.dst e)) := by
    intro eq
    apply ne
    exact (sq_sqrt (p (N.src e))).symm.trans ((congrArg (fun r : ℝ => r^2) eq).trans
      (sq_sqrt (p (N.dst e))))
  exact (mul_pos (N.fluxPos hq e) (sq_pos_of_ne_zero (sub_ne_zero.mpr k))).not_ge b

omit [Fintype I] in
theorem classPair {u q m : S → ℝ} (hu : N.SameClass u m) (hq : N.SameClass q m) :
    N.SameClass u q := by
  intro w hw
  have h := congrArg₂ (fun a b : ℝ => a-b) (hu w hw) (hq w hw)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, sub_sub_sub_cancel_right, sub_self] at h
  exact h

theorem uniqueEquilibrium {q m u : S → ℝ} (hq : N.Balanced q) (cq : N.SameClass q m)
    (hu : ∀ i, 0 < u i) (cu : N.SameClass u m) (zero : N.field u = 0) : u = q := by
  have z := N.entropyProduction hu hq
  simp [zero] at z
  exact N.positiveUnique hu hq.1 (N.defectEdge hq.1 (fun i => (hu i).le)
    ((N.defectBound hq.1 hu).trans_eq z)) (N.classPair cu cq)

end SpatialBarrier.Network

end

/-! ### SampleEdge -/

section

open MeasureTheory Filter

namespace SpatialBarrier.Network

variable {S I Ω : Type*} [Fintype S] [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (N : Network S I)

/-- At each good time take one spatial sample outside the exceptional
null set. Its distance plus its reaction cost is at most the mean. -/
theorem sampleEdge (u : ℕ → Ω → S → ℝ) (q z : S → ℝ) (hq : ∀ i, 0 < q i)
    (pos : ∀ n, ∀ᵐ x ∂μ, ∀ i, 0 < u n x i)
    (cost : ∀ n, Integrable (fun x => N.dissipation (u n x) q) μ)
    (dist : ∀ n, Integrable (fun x => ∑ i, |u n x i - z i|) μ)
    (small : Tendsto (fun n => ∫ x, N.dissipation (u n x) q ∂μ) atTop (nhds 0))
    (near : Tendsto (fun n => ∫ x, ∑ i, |u n x i - z i| ∂μ) atTop (nhds 0)) :
    (∀ i, 0 ≤ z i) ∧ N.EdgeEqual z q := by
  let f := fun n x => N.dissipation (u n x) q + ∑ i, |u n x i - z i|
  have choose (n : ℕ) : ∃ x, (∀ i, 0 < u n x i) ∧ f n x ≤ ∫ y, f n y ∂μ := by
    have hf : Integrable (f n) μ := (cost n).add (dist n)
    obtain ⟨x,hx,le⟩ := exists_notMem_null_le_integral hf (ae_iff.mp (pos n))
    exact ⟨x,not_not.mp hx,le⟩
  choose x px bound using choose
  have lim : Tendsto (fun n => ∫ y, f n y ∂μ) atTop (nhds 0) := by
    simp only [f, integral_add (cost _) (dist _)]
    simpa only [add_zero] using! small.add near
  have a (n : ℕ) := N.defectBound hq (px n)
  have b (n : ℕ) := N.defectNonneg hq (u n (x n))
  have t : Tendsto (fun n => u n (x n)) atTop (nhds z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ lim
    intro n
    rw [Real.dist_eq]
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (u n (x n) j - z j))
      (Finset.mem_univ i)).trans ((le_add_of_nonneg_left ((b n).trans (a n))).trans (bound n))
  have hz : ∀ i, 0 ≤ z i := fun i => ge_of_tendsto (tendsto_pi_nhds.mp t i)
    (Eventually.of_forall fun n => (px n i).le)
  refine ⟨hz,N.defectEdge hq hz ?_⟩
  apply le_of_tendsto_of_tendsto' (((N.continuousDefect q).tendsto z).comp t) lim
  intro n
  exact (a n).trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    abs_nonneg (u n (x n) j - z j))).trans (bound n))

end SpatialBarrier.Network

end

/-! ### GoodCluster -/

section

open Real MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

omit [Fintype I] in
theorem compactMeans (cons : N.Conservative) (q : S → ℝ) (m : ℕ → S → ℝ)
    (nn : ∀ n i, 0 ≤ m n i) (cls : ∀ n, N.SameClass (m n) q) :
    ∃ z, N.SameClass z q ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (m ∘ φ) atTop (nhds z) := by
  obtain ⟨w,p,inv⟩ := cons
  let M := ∑ i, w i * q i
  have mem (n : ℕ) : m n ∈ Icc 0 (fun i => M / w i) := by
    refine ⟨nn n,fun i => ?_⟩
    have h := cls n w inv
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h
    apply (le_div_iff₀ (p i)).mpr
    rw [mul_comm]
    exact (Finset.single_le_sum (fun j _ => mul_nonneg (p j).le (nn n j))
      (Finset.mem_univ i)).trans_eq (sub_eq_zero.mp h)
  obtain ⟨z,_,φ,hφ,t⟩ := isCompact_Icc.tendsto_subseq mem
  refine ⟨z,?_,φ,hφ,t⟩
  intro v hv
  have c : Continuous (fun x : S → ℝ => ∑ i, v i * (x i - q i)) := by fun_prop
  exact tendsto_nhds_unique (c.continuousAt.tendsto.comp t)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (cls (φ n) v hv).symm))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem goodCluster (cons : N.Conservative) (q : S → ℝ) (hq : ∀ i, 0 < q i)
    (u : ℕ → Ω → S → ℝ) (pos : ∀ n, ∀ᵐ x ∂μ, ∀ i, 0 < u n x i)
    (hu : ∀ n i, Integrable (fun x => u n x i) μ)
    (hr : ∀ n i, Integrable (fun x => √(u n x i)) μ)
    (cls : ∀ n, N.SameClass (fun i => ∫ x, u n x i ∂μ) q)
    (cost : ∀ n, Integrable (fun x => N.dissipation (u n x) q) μ)
    (small : Tendsto (fun n => ∫ x, N.dissipation (u n x) q ∂μ) atTop (nhds 0))
    (var : ∀ i, Tendsto (fun n => rootVariance μ (fun x => u n x i)) atTop (nhds 0)) :
    ∃ z, N.SameClass z q ∧ (∀ i, 0 ≤ z i) ∧ N.EdgeEqual z q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
        Tendsto (fun n => ∫ x, |u (φ n) x i - z i| ∂μ) atTop (nhds 0) := by
  have nn (n : ℕ) (i : S) : ∀ᵐ x ∂μ, 0 ≤ u n x i := (pos n).mono fun _ hx => (hx i).le
  obtain ⟨z,cz,φ,hφ,t⟩ := N.compactMeans cons q (fun n i => ∫ x, u n x i ∂μ)
    (fun n i => integral_nonneg_of_ae (nn n i)) cls
  have l (i : S) := varianceLimit (μ := μ) (fun n x => u (φ n) x i) (z i)
    (fun n => hu (φ n) i) (fun n => hr (φ n) i) (fun n => nn (φ n) i)
    (tendsto_pi_nhds.mp t i) ((var i).comp hφ.tendsto_atTop)
  have d (n : ℕ) (i : S) (_ : i ∈ Finset.univ) :
      Integrable (fun x => |u (φ n) x i - z i|) μ :=
    ((hu (φ n) i).sub (integrable_const (z i))).abs
  have near : Tendsto (fun n => ∫ x, ∑ i, |u (φ n) x i - z i| ∂μ) atTop (nhds 0) := by
    simp only [integral_finsetSum Finset.univ (d _)]
    simpa only [Finset.sum_const_zero] using! tendsto_finsetSum Finset.univ (fun i _ => l i)
  obtain ⟨nz,edge⟩ := N.sampleEdge (u ∘ φ) q z hq (fun n => pos (φ n))
    (fun n => cost (φ n)) (fun n => integrable_finsetSum _ (d n))
    (small.comp hφ.tendsto_atTop) near
  exact ⟨z,cz,nz,edge,φ,hφ,l⟩

end SpatialBarrier.Network

end

/-! ### GoodWindows -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier

theorem goodWindows (B : ℝ → ℝ) (T : ℝ) (R : Set ℝ)
    (hB : IntegrableOn B (Ioi T)) (pos : ∀ t, 0 ≤ B t)
    (reg : ∀ᵐ t ∂volume.restrict (Ioi T), t ∈ R)
    (τ : ℕ → ℝ) (hτ : ∀ n, T ≤ τ n) (ht : Tendsto τ atTop atTop) :
    ∃ σ : ℕ → ℝ, (∀ n, σ n ∈ R ∩ Ioc (τ n) (τ n+1)) ∧
      Tendsto (B ∘ σ) atTop (nhds 0) := by
  have pick (a : ℝ) (ha : T ≤ a) :
      ∃ t ∈ R ∩ Ioc a (a+1), B t ≤ ∫ y in Ioi a, B y := by
    have sub : Ioc a (a+1) ⊆ Ioi a := fun _ h => h.1
    have sub' := sub.trans (Ioi_subset_Ioi ha)
    have : IsProbabilityMeasure (volume.restrict (Ioc a (a+1))) := by
      constructor
      simp [Real.volume_Ioc]
    have ar : ∀ᵐ t ∂volume.restrict (Ioc a (a+1)), t ∈ R ∩ Ioc a (a+1) :=
      (ae_restrict_of_ae_restrict_of_subset sub' reg).and (ae_restrict_mem measurableSet_Ioc)
    obtain ⟨t,mem,le⟩ := exists_notMem_null_le_integral (hB.mono_set sub') (ae_iff.mp ar)
    exact ⟨t,not_not.mp mem,le.trans (setIntegral_mono_set (hB.mono_set (Ioi_subset_Ioi ha))
      (Eventually.of_forall pos) (Eventually.of_forall fun _ hx => sub hx))⟩
  choose σ mem le using fun n => pick (τ n) (hτ n)
  exact ⟨σ,mem,squeeze_zero (fun n => pos (σ n)) le (tendsto_integral_Ioi_zero ht)⟩

end SpatialBarrier

end

/-! ### WindowSmall -/

section

open Real MeasureTheory Filter Set

namespace SpatialBarrier

theorem windowSmall (B : ℝ → ℝ) (T : ℝ) (hB : IntegrableOn B (Ioi T))
    (pos : ∀ t, 0 ≤ B t) (τ σ : ℕ → ℝ) (hτ : ∀ n, T ≤ τ n)
    (ht : Tendsto τ atTop atTop) (win : ∀ n, σ n ∈ Ioc (τ n) (τ n+1)) :
    Tendsto (fun n => ∫ y in Ioc (τ n) (σ n), B y + √(B y)) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n =>
    h.trans_le (integral_nonneg fun _ => add_nonneg (pos _) (sqrt_nonneg _)), ?_⟩
  intro e he
  have tail : Tendsto (fun n => ∫ y in Ioi (τ n), B y) atTop (nhds 0) :=
    tendsto_integral_Ioi_zero ht
  have l := (tail.const_mul (1+e)).add_const (e^2/4)
  have k : (1+e)*0 + e^2/4 < e*e := by nlinarith [mul_pos he he]
  filter_upwards [l.eventually (gt_mem_nhds k)] with n hn
  let s := Ioc (τ n) (σ n)
  have sub : s ⊆ Ioi (τ n) := fun _ h => h.1
  have hb := hB.mono_set (Ioi_subset_Ioi (hτ n))
  have hi : IntegrableOn B s := hb.mono_set sub
  have hc : IntegrableOn (fun _ => e^2/4) s := by
    unfold s
    exact integrableOn_const (by simp)
  have bound (x : ℝ) : e*(B x + √(B x)) ≤ (1+e)*B x + e^2/4 := by
    nlinarith only [sq_nonneg (√(B x) - e/2), sq_sqrt (pos x)]
  have hf : IntegrableOn (fun x => B x + √(B x)) s := by
    have u : IntegrableOn (fun _ => (1:ℝ)) s := by
      unfold s
      exact integrableOn_const (by simp)
    have d : Integrable (fun x => B x + 1 + B x) (volume.restrict s) := (hi.add u).add hi
    apply d.mono' (hi.aestronglyMeasurable.add
      (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable))
    refine Eventually.of_forall fun x => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (add_nonneg (pos x) (sqrt_nonneg _))]
    nlinarith [sq_nonneg (√(B x)-1), sq_sqrt (pos x), pos x]
  have g : Integrable (fun x => (1+e)*B x + e^2/4) (volume.restrict s) := (hi.const_mul (1+e)).add hc
  have le := integral_mono (hf.const_mul e) g bound
  rw [integral_const_mul, integral_add (hi.const_mul (1+e)) hc, integral_const_mul,
    setIntegral_const, smul_eq_mul] at le
  have length : volume.real s ≤ 1 := by
    unfold s
    rw [Real.volume_real_Ioc_of_le (win n).1.le]
    linarith [(win n).2]
  have mono := setIntegral_mono_set hb (Eventually.of_forall pos)
    (Eventually.of_forall fun _ hx => sub hx)
  apply lt_of_mul_lt_mul_left _ he.le
  exact le.trans_lt ((add_le_add (mul_le_mul_of_nonneg_left mono (by linarith : 0 ≤ 1+e))
    (mul_le_of_le_one_left (by positivity : 0 ≤ e^2/4) length)).trans_lt hn)

end SpatialBarrier

end

/-! ### SelectedCluster -/

section

open Real MeasureTheory Filter Set

namespace SpatialBarrier

def SlowTest (R : Set ℝ) (B g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ a ∈ R, ∀ b ∈ R, b ∈ Ioc a (a+1) →
    |g a - g b| ≤ C * ∫ y in Ioc a b, B y + √(B y)

namespace Network

variable {S I Ω : Type*} [Fintype S] [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (N : Network S I)

theorem selectedCluster (cons : N.Conservative) (q : S → ℝ) (hq : ∀ i, 0 < q i)
    (u : ℝ → Ω → S → ℝ) (B : ℝ → ℝ) (T : ℝ) (R : Set ℝ)
    (hB : IntegrableOn B (Ioi T)) (nn : ∀ t, 0 ≤ B t)
    (reg : ∀ᵐ t ∂volume.restrict (Ioi T), t ∈ R)
    (pos : ∀ t ∈ R, ∀ᵐ x ∂μ, ∀ i, 0 < u t x i)
    (hu : ∀ t ∈ R, ∀ i, Integrable (fun x => u t x i) μ)
    (hr : ∀ t ∈ R, ∀ i, Integrable (fun x => √(u t x i)) μ)
    (cls : ∀ t ∈ R, N.SameClass (fun i => ∫ x, u t x i ∂μ) q)
    (cost : ∀ t ∈ R, Integrable (fun x => N.dissipation (u t x) q) μ)
    (small : ∀ t ∈ R, (∫ x, N.dissipation (u t x) q ∂μ) ≤ B t)
    (P : ℝ) (var : ∀ t ∈ R, ∀ i, rootVariance μ (fun x => u t x i) ≤ P * B t)
    (τ : ℕ → ℝ) (hτ : ∀ n, T ≤ τ n) (rt : ∀ n, τ n ∈ R) (ht : Tendsto τ atTop atTop) :
    ∃ z, N.SameClass z q ∧ (∀ i, 0 ≤ z i) ∧ N.EdgeEqual z q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ s : ℕ → ℝ, (∀ n, s n ∈ R) ∧
        (∀ i, Tendsto (fun n => ∫ x, |u (s n) x i - z i| ∂μ) atTop (nhds 0)) ∧
        (∀ g, SlowTest R B g → ∀ a, Tendsto (g ∘ s) atTop (nhds a) →
          Tendsto (fun n => g (τ (φ n))) atTop (nhds a)) := by
  obtain ⟨σ,mem,l⟩ := goodWindows B T R hB nn reg τ hτ ht
  have r (n : ℕ) := (mem n).1
  have d : Tendsto (fun n => ∫ x, N.dissipation (u (σ n) x) q ∂μ) atTop (nhds 0) := by
    refine squeeze_zero (fun n => integral_nonneg_of_ae ?_) (fun n => small _ (r n)) l
    filter_upwards [pos _ (r n)] with x hx
    exact (N.defectNonneg hq _).trans (N.defectBound hq hx)
  have v (i : S) : Tendsto (fun n => rootVariance μ (fun x => u (σ n) x i)) atTop (nhds 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => var _ (r n) i) ?_
    simpa only [Function.comp_apply, mul_zero] using! l.const_mul P
  obtain ⟨z,cz,nz,edge,φ,hφ,near⟩ := N.goodCluster cons q hq (u ∘ σ)
    (fun n => pos _ (r n)) (fun n => hu _ (r n)) (fun n => hr _ (r n))
    (fun n => cls _ (r n)) (fun n => cost _ (r n)) d v
  refine ⟨z,cz,nz,edge,φ,hφ,σ ∘ φ,fun n => r (φ n),near,?_⟩
  rintro g ⟨C,hg⟩ a lim
  have w := windowSmall B T hB nn τ σ hτ ht (fun n => (mem n).2)
  have diff : Tendsto (fun n => g (τ n) - g (σ n)) atTop (nhds 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => hg _ (rt n) _ (r n) (mem n).2) ?_
    simpa only [mul_zero] using! w.const_mul C
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using!
    (diff.comp hφ.tendsto_atTop).add lim

end Network
end SpatialBarrier

end

/-! ### EntrySlow -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {g : (S → ℝ) → ℝ}

/-- These are the time-slice inputs after the entropy bound and positivity. -/
structure Energy (μ : Measure Ω) (N : Network S E) (q : S → ℝ)
    (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ) (B : ℝ → ℝ) : Prop where
  int : IntegrableOn B (Ioi 0)
  nonneg : ∀ t, 0 ≤ B t
  slice : ∀ᵐ t ∂volume.restrict (Ioi 0),
    (∀ᵐ x ∂μ, ∀ i, 0 < u t x i) ∧
    Integrable (fun x => N.dissipation (u t x) q) μ ∧
    (∫ x, N.dissipation (u t x) q ∂μ) ≤ B t ∧
    Integrable (fun x => fisherSum (p t x)) μ ∧
    (∫ x, fisherSum (p t x) ∂μ) ≤ B t

theorem slow (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (hq : N.Balanced q) (en : Energy μ N q u p B)
    (sm : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    ∃ T : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ T) ∧
      ∀ R ⊆ T, SlowTest R B (fun t => ∫ x, g (u t x) ∂μ) := by
  let V := fun t x => localVelocity N.field d g (u t x) (rootGradient (u t x) (p t x))
  let v := fun t => ∫ x, V t x ∂μ
  let T := {t : ℝ | 0 ≤ t ∧ (∫ x, g (u t x) ∂μ) = (∫ x, g (u₀ x) ∂μ) +
    ∫ r in (0:ℝ)..t, v r}
  obtain ⟨C,cp,h⟩ := compactVelocity (K := K) hq d sm kg
  have l : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖v t‖ ≤ C*(B t + √(B t)) := by
    filter_upwards [en.slice] with t a
    obtain ⟨xp,di,db,fi,fb⟩ := a
    have dp := xp.mono fun _ z => N.entropyPositive hq.1 z
    have dr := rootInt di dp
    have b := (fi.add dr).const_mul C
    refine (norm_integral_le_of_norm_le (f := V t) b ?_).trans ?_
    · filter_upwards [xp] with x z
      exact (Real.norm_eq_abs _).trans_le (h _ z _)
    simp only [Pi.add_apply,integral_const_mul,integral_add fi dr]
    exact mul_le_mul_of_nonneg_left (add_le_add fb (rootMean di dp db)) cp
  refine ⟨T,?_,fun R r => ⟨C,?_⟩⟩
  · filter_upwards [ae_restrict_of_ae (sol.identity g sm kg),
      ae_restrict_mem measurableSet_Ioi] with t e a
    exact ⟨le_of_lt a,e (le_of_lt a)⟩
  intro a ra b rb e
  obtain ⟨ap,ha⟩ := r ra
  obtain ⟨bp,hb⟩ := r rb
  have eq : (∫ x, g (u b x) ∂μ) = (∫ x, g (u a x) ∂μ) +
      ∫ s in a..b, v s := by
    rw [hb,ha,add_assoc,intervalIntegral.integral_add_adjacent_intervals
      (sol.localInt g sm kg 0 a le_rfl ap) (sol.localInt g sm kg a b ap bp)]
  have sub : Ioc a b ⊆ Ioi (0:ℝ) := fun _ z => ap.trans_lt z.1
  have bi := en.int.mono_set sub
  have br := rootInt bi (Eventually.of_forall en.nonneg)
  dsimp only
  rw [abs_sub_comm,eq,add_sub_cancel_left,intervalIntegral.integral_of_le e.1.le,
    ← Real.norm_eq_abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((Integrable.add bi br).const_mul C)
    (ae_restrict_of_ae_restrict_of_subset sub l)

end SpatialBarrier.Entry

end

/-! ### EntryMoments -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d w : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {H : ℝ}

noncomputable def squareCut (H y : ℝ) := smoothTransition (2-y/H)^2

theorem squareCutSpec (hp : 0 < H) :
    Continuous (squareCut H) ∧
    ∀ y : ℝ, 0 ≤ y → 0 ≤ squareCut H y ∧ squareCut H y ≤ 1 ∧
      (y ≤ H → squareCut H y = 1) ∧ (2*H ≤ y → squareCut H y = 0) := by
  refine ⟨(smoothTransition.continuous.comp
    (show Continuous (fun y => 2-y/H) by fun_prop)).pow 2,?_⟩
  intro y _
  unfold squareCut
  refine ⟨sq_nonneg _,pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _),?_,?_⟩
  · intro t
    rw [smoothTransition.one_of_one_le (by linarith only [(div_le_one hp).mpr t]),one_pow]
  intro t
  rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hp).mpr t))]
  norm_num

theorem squareExtension (wp : ∀ j, 0 < w j) (hp : 0 < H) :
    ∃ g : (S → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x : S → ℝ, (∀ j, 0 ≤ x j) → g x = squareCut H (density w x) := by
  rcases isEmpty_or_nonempty S with a|b
  · refine ⟨fun _ => 1,contDiff_const,Set.Subsingleton.isCompact
      (fun _ _ _ _ => Subsingleton.elim _ _),?_⟩
    intro x _
    have z : density w x = 0 := by simp [density]
    rw [z,((squareCutSpec hp).2 0 le_rfl).2.2.1 hp.le]
  obtain ⟨i⟩ := b
  obtain ⟨g,s,k,e⟩ := extension wp hp one_pos i
  let G := fun y => g y * shift i 1 y
  refine ⟨G,s.mul (by unfold shift; fun_prop),HasCompactSupport.mul_right k,?_⟩
  intro x xp
  have q : 0 < shift i 1 x := add_pos_of_pos_of_nonneg one_pos (xp i)
  unfold G
  rw [(e _ xp).self_of_nhds,test,frac,one_mul,mul_assoc,inv_mul_cancel₀ q.ne',mul_one]
  rw [squareCut,pow_two,cutoff,levelEq,massEq,density]

theorem moments (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (hq : N.Balanced q) (en : Energy μ N q u p B)
    (wp : ∀ j, 0 < w j) (hp : 0 < H)
    (A : (S → ℝ) → ℝ) (a : ContDiff ℝ ∞ A) :
    ∃ T : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ T) ∧ ∀ R ⊆ T,
      SlowTest R B (fun t => ∫ x, A (u t x)*squareCut H (density w (u t x)) ∂μ) ∧
      SlowTest R B (fun t => ∫ x, (A (u t x)*squareCut H (density w (u t x)))^2 ∂μ) := by
  obtain ⟨g,s,k,e⟩ := squareExtension wp hp
  let G := fun x => A x*g x
  have sg : ContDiff ℝ ∞ G := a.mul s
  have kg : HasCompactSupport G := HasCompactSupport.mul_left k
  obtain ⟨T,h,b⟩ := slow sol hq en sg kg
  obtain ⟨U,m,j⟩ := slow sol hq en (sg.mul sg) (HasCompactSupport.mul_right kg)
  let P := {t | ∀ᵐ x ∂μ, ∀ i, 0 < u t x i}
  refine ⟨T ∩ U ∩ P, (h.and m).and (en.slice.mono fun _ z => z.1),?_⟩
  intro R r
  obtain ⟨C,hC⟩ := b R (fun _ h => (r h).1.1)
  obtain ⟨D,hD⟩ := j R (fun _ h => (r h).1.2)
  have e₁ (t) (v : t ∈ R) : (∫ x, A (u t x)*squareCut H (density w (u t x)) ∂μ) =
      ∫ x, G (u t x) ∂μ := by
    have z : ∀ᵐ x ∂μ, ∀ j, 0 < u t x j := (r v).2
    refine integral_congr_ae (z.mono fun x xp => ?_)
    simp only [G,e _ (fun j => (xp j).le)]
  have e₂ (t) (v : t ∈ R) : (∫ x, (A (u t x)*squareCut H (density w (u t x)))^2 ∂μ) =
      ∫ x, G (u t x)*G (u t x) ∂μ := by
    have z : ∀ᵐ x ∂μ, ∀ j, 0 < u t x j := (r v).2
    refine integral_congr_ae (z.mono fun x xp => ?_)
    simp only [G,e _ (fun j => (xp j).le),pow_two]
  refine ⟨⟨C,?_⟩,⟨D,?_⟩⟩
  · intro l hl y hy t
    dsimp only
    rw [e₁ l hl,e₁ y hy]
    exact hC l hl y hy t
  intro l hl y hy t
  dsimp only
  rw [e₂ l hl,e₂ y hy]
  exact hD l hl y hy t

end SpatialBarrier.Entry

end

/-! ### RecoverCoordinate -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recoverCoordinate (R : Set ℝ) (B : ℝ → ℝ) (s τ : ℕ → ℝ)
    (rs : ∀ n, s n ∈ R) (rt : ∀ n, τ n ∈ R)
    (tr : ∀ g, SlowTest R B g → ∀ a, Tendsto (g ∘ s) atTop (nhds a) →
      Tendsto (g ∘ τ) atTop (nhds a))
    (b U : ℝ → Ω → ℝ) (c : ℝ → ℝ) (z M H : ℝ)
    (hz : 0 ≤ z) (zm : z ≤ M) (mh : 2*M ≤ H)
    (hb : ∀ t ∈ R, Integrable (b t) μ) (hu : ∀ t ∈ R, Integrable (U t) μ)
    (pos : ∀ t ∈ R, ∀ᵐ x ∂μ, 0 ≤ b t x ∧ b t x ≤ U t x)
    (mass : ∀ t ∈ R, (∫ x, U t x ∂μ) = M)
    (cut : ∀ y, 0 ≤ y → 0 ≤ c y ∧ c y ≤ 1 ∧ (y ≤ H → c y = 1) ∧ (2*H ≤ y → c y = 0))
    (cont : Continuous c)
    (near : Tendsto (fun n => ∫ x, |b (s n) x-z| ∂μ) atTop (nhds 0))
    (total : Tendsto (fun n => ∫ x, |U (s n) x-M| ∂μ) atTop (nhds 0))
    (v1 : SlowTest R B (fun t => ∫ x, b t x * c (U t x) ∂μ))
    (v2 : SlowTest R B (fun t => ∫ x, (b t x * c (U t x))^2 ∂μ))
    (w1 : SlowTest R B (fun t => ∫ x, U t x * c (U t x) ∂μ)) :
    Tendsto (fun n => ∫ x, |b (τ n) x-z| ∂μ) atTop (nhds 0) := by
  let v := fun t x => b t x * c (U t x)
  let V := fun t x => U t x * c (U t x)
  have bounds (y a : ℝ) (p : 0 ≤ a) (q : a ≤ y) :
      0 ≤ a*c y ∧ a*c y ≤ a ∧ a ≤ y ∧ a*c y ≤ 2*H ∧ (y ≤ H → a*c y = a) := by
    obtain ⟨l,r,one,zero⟩ := cut y (p.trans q)
    have e := mul_le_of_le_one_right p r
    refine ⟨mul_nonneg p l,e,q,?_,fun h => by rw [one h,mul_one]⟩
    rcases le_total y (2*H) with h|h
    · exact e.trans (q.trans h)
    rw [zero h,mul_zero]
    linarith
  have ints (t : ℝ) (r : t ∈ R) (f : Ω → ℝ) (hf : Integrable f μ)
      (p : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ U t x) :
      Integrable (fun x => f x*c (U t x)) μ ∧ Integrable (fun x => (f x*c (U t x))^2) μ := by
    have m := hf.aestronglyMeasurable.mul (cont.comp_aestronglyMeasurable (hu t r).aestronglyMeasurable)
    constructor
    · apply (integrable_const (μ := μ) (2*H)).mono' m
      filter_upwards [p] with x hx
      have h := bounds _ _ hx.1 hx.2
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg h.1]
      exact h.2.2.2.1
    · apply (integrable_const (μ := μ) ((2*H)^2)).mono' (m.pow 2)
      filter_upwards [p] with x hx
      have h := bounds _ _ hx.1 hx.2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h.1 h.2.2.2.1 _
  have i (t : ℝ) (r : t ∈ R) := ints t r _ (hb t r) (pos t r)
  have j (t : ℝ) (r : t ∈ R) := ints t r _ (hu t r)
    ((pos t r).mono fun _ h => ⟨h.1.trans h.2, le_rfl⟩)
  have a := cutoffMoments (μ := μ) (b ∘ s) (U ∘ s) (v ∘ s) z M H hz zm mh
    (fun n => hb _ (rs n)) (fun n => hu _ (rs n)) (fun n => (i _ (rs n)).1)
    (fun n => (i _ (rs n)).2)
    (fun n => (pos _ (rs n)).mono fun _ h => bounds _ _ h.1 h.2) near total
  have d := cutoffMoments (μ := μ) (U ∘ s) (U ∘ s) (V ∘ s) M M H (hz.trans zm) le_rfl mh
    (fun n => hu _ (rs n)) (fun n => hu _ (rs n)) (fun n => (j _ (rs n)).1)
    (fun n => (j _ (rs n)).2)
    (fun n => (pos _ (rs n)).mono fun _ h => bounds _ _ (h.1.trans h.2) le_rfl) total total
  refine cutoffTransfer (μ := μ) (b ∘ τ) (v ∘ τ) (U ∘ τ) (V ∘ τ) z M
    (fun n => hb _ (rt n)) (fun n => (i _ (rt n)).1) (fun n => (i _ (rt n)).2)
    (fun n => hu _ (rt n)) (fun n => (j _ (rt n)).1) ?_ (fun n => mass _ (rt n))
    (tr _ w1 _ d.1) (tr _ v1 _ a.1) (tr _ v2 _ a.2)
  intro n
  filter_upwards [pos _ (rt n)] with x h
  have e := (cut _ (h.1.trans h.2)).2.1
  simp only [Function.comp_apply, v, V, ← mul_one_sub]
  rw [abs_of_nonneg (mul_nonneg h.1 (sub_nonneg.mpr e))]
  exact mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr e)

end SpatialBarrier

end

/-! ### RegularCluster -/

section

open Real MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S I Ω : Type*} [Fintype S] [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (N : Network S I)

theorem regularCluster (w : S → ℝ) (p : ∀ i, 0 < w i) (hw : N.Invariant w) (q : S → ℝ) (hq : ∀ i, 0 < q i)
    (u : ℝ → Ω → S → ℝ) (B : ℝ → ℝ) (T : ℝ) (R : Set ℝ)
    (hB : IntegrableOn B (Ioi T)) (nn : ∀ t, 0 ≤ B t)
    (reg : ∀ᵐ t ∂volume.restrict (Ioi T), t ∈ R)
    (pos : ∀ t ∈ R, ∀ᵐ x ∂μ, ∀ i, 0 < u t x i)
    (hu : ∀ t ∈ R, ∀ i, Integrable (fun x => u t x i) μ)
    (hr : ∀ t ∈ R, ∀ i, Integrable (fun x => √(u t x i)) μ)
    (cls : ∀ t ∈ R, N.SameClass (fun i => ∫ x, u t x i ∂μ) q)
    (cost : ∀ t ∈ R, Integrable (fun x => N.dissipation (u t x) q) μ)
    (small : ∀ t ∈ R, (∫ x, N.dissipation (u t x) q ∂μ) ≤ B t)
    (P : ℝ) (var : ∀ t ∈ R, ∀ i, rootVariance μ (fun x => u t x i) ≤ P * B t)

    (c : ℝ → ℝ) (H : ℝ) (mh : 2*density w q ≤ H) (cont : Continuous c)
    (cut : ∀ y, 0 ≤ y → 0 ≤ c y ∧ c y ≤ 1 ∧ (y ≤ H → c y = 1) ∧ (2*H ≤ y → c y = 0))
    (v1 : ∀ i, SlowTest R B (fun t => ∫ x, w i * u t x i * c (density w (u t x)) ∂μ))
    (v2 : ∀ i, SlowTest R B (fun t => ∫ x, (w i * u t x i * c (density w (u t x)))^2 ∂μ))
    (w1 : SlowTest R B (fun t => ∫ x, density w (u t x) * c (density w (u t x)) ∂μ))
    (τ : ℕ → ℝ) (hτ : ∀ n, T ≤ τ n) (rt : ∀ n, τ n ∈ R) (ht : Tendsto τ atTop atTop) :
    ∃ z, N.SameClass z q ∧ (∀ i, 0 ≤ z i) ∧ N.EdgeEqual z q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
        Tendsto (fun n => ∫ x, |u (τ (φ n)) x i - z i| ∂μ) atTop (nhds 0) := by
  obtain ⟨z,cz,nz,edge,φ,hφ,s,rs,near,tr⟩ := N.selectedCluster ⟨w,p,hw⟩ q hq u B T R
    hB nn reg pos hu hr cls cost small P var τ hτ rt ht
  refine ⟨z,cz,nz,edge,φ,hφ,?_⟩
  intro i
  let U := fun t x => density w (u t x)
  have integral (t : ℝ) (r : t ∈ R) := densityIntegral (μ := μ) w (u t) (hu t r)
  have mass (t : ℝ) (r : t ∈ R) : (∫ x, U t x ∂μ) = density w z :=
    (integral t r).2.trans ((N.sameDensity hw (cls t r)).trans (N.sameDensity hw cz).symm)
  have sub (a : S → ℝ) (ha : ∀ j, 0 ≤ a j) : w i * a i ≤ density w a :=
    Finset.single_le_sum (fun j _ => mul_nonneg (p j).le (ha j)) (Finset.mem_univ i)
  apply (weightedLimit (μ := μ) (w i) (z i) (p i) (fun n x => u (τ (φ n)) x i)).mp
  refine recoverCoordinate (μ := μ) R B s (τ ∘ φ) rs (fun n => rt (φ n)) tr
    (fun t x => w i * u t x i) U c (w i * z i) (density w z) H
    (mul_nonneg (p i).le (nz i)) (sub z nz) (by rwa [N.sameDensity hw cz])
    (fun t r => (hu t r i).const_mul _) (fun t r => (integral t r).1) ?_
    mass cut cont ((weightedLimit (μ := μ) (w i) (z i) (p i) (fun n x => u (s n) x i)).mpr
      (near i)) (densityLimit (μ := μ) w p (u ∘ s) z (fun n => hu _ (rs n)) near) (v1 i) (v2 i) w1
  intro t r
  filter_upwards [pos t r] with x hx
  exact ⟨(mul_pos (p i) (hx i)).le,sub _ (fun j => (hx j).le)⟩

end SpatialBarrier.Network

end

/-! ### FailureBoundary -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S I Ω : Type*} [Fintype S] [MeasurableSpace Ω]

def EssentialLimit (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (q : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᵐ t ∂volume.restrict (Ioi A),
    (∑ i, ∫ x, |u t x i - q i| ∂μ) < ε

variable (N : Network S I)

def TailProfile (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (q : S → ℝ)
    (R : Set ℝ) (z : S → ℝ) : Prop :=
  N.SameClass z q ∧ (∀ i, 0 ≤ z i) ∧ N.EdgeEqual z q ∧
    ∃ τ : ℕ → ℝ, (∀ n, τ n ∈ R) ∧ Tendsto τ atTop atTop ∧
      ∀ i, Tendsto (fun n => ∫ x, |u (τ n) x i - z i| ∂μ) atTop (nhds 0)

def Clusters (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (q : S → ℝ) (T : ℝ) (R : Set ℝ) : Prop :=
  ∀ τ : ℕ → ℝ, (∀ n, T ≤ τ n) → (∀ n, τ n ∈ R) → Tendsto τ atTop atTop →
    ∃ z, N.SameClass z q ∧ (∀ i, 0 ≤ z i) ∧ N.EdgeEqual z q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
        Tendsto (fun n => ∫ x, |u (τ (φ n)) x i - z i| ∂μ) atTop (nhds 0)

theorem failureBoundary (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (q : S → ℝ)
    (hq : ∀ i, 0 < q i) (T : ℝ) (R : Set ℝ)
    (reg : ∀ᵐ t ∂volume.restrict (Ioi T), t ∈ R)
    (cluster : N.Clusters μ u q T R) (bad : ¬ EssentialLimit μ u q) :
    ∃ z, N.TailProfile μ u q R z ∧ ∃ i, z i = 0 := by
  unfold EssentialLimit at bad
  obtain ⟨ε,h⟩ := not_forall.mp bad
  obtain ⟨he,hbad⟩ := Classical.not_imp.mp h
  let err := fun t => ∑ i, ∫ x, |u t x i - q i| ∂μ
  have pick (n : ℕ) : ∃ t ∈ R, T ≤ t ∧ (n : ℝ) ≤ t ∧ ε ≤ err t := by
    by_contra! no
    apply hbad
    refine ⟨max T (n : ℝ),?_⟩
    have sub : Ioi (max T (n : ℝ)) ⊆ Ioi T := Ioi_subset_Ioi (le_max_left _ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub reg,
      ae_restrict_mem measurableSet_Ioi] with t rt ht
    exact no t rt (le_trans (le_max_left _ _) (le_of_lt ht)) (le_trans (le_max_right _ _) (le_of_lt ht))
  choose τ r hτ hn big using pick
  have ht : Tendsto τ atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  obtain ⟨z,c,p,e,φ,hφ,l⟩ := cluster τ hτ r ht
  refine ⟨z,⟨c,p,e,τ ∘ φ,fun n => r _,ht.comp hφ.tendsto_atTop,l⟩,?_⟩
  by_contra! ne
  have eq := N.positiveUnique (fun i => lt_of_le_of_ne (p i) (ne i).symm) hq e c
  subst z
  have t : Tendsto (fun n => err (τ (φ n))) atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using! tendsto_finsetSum Finset.univ (fun i _ => l i)
  exact he.not_ge (ge_of_tendsto t (Eventually.of_forall fun n => big (φ n)))

end SpatialBarrier.Network

end

/-! ### CriticalFace -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S I Ω : Type*} [Fintype S] [MeasurableSpace Ω]

def touches (A : Finset S) (a : S → ℕ) : Prop := ∃ i ∈ A, a i ≠ 0

theorem zeroActivity (q z : S → ℝ) (hq : ∀ i, 0 < q i) (A : Finset S)
    (zero : ∀ i, i ∈ A ↔ z i = 0) (a : S → ℕ) :
    monomial (z/q) a = 0 ↔ touches A a := by
  simp only [monomial, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Pi.div_apply,
    pow_eq_zero_iff', div_eq_zero_iff, (hq _).ne', or_false, touches, zero]

variable (N : Network S I)

def CriticalFace (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (q : S → ℝ)
    (R : Set ℝ) (A : Finset S) : Prop :=
  A.Nonempty ∧ (∃ z, N.TailProfile μ u q R z ∧ ∀ i ∈ A, z i = 0) ∧
  (∀ z, N.TailProfile μ u q R z → (∀ i ∈ A, z i = 0) → ∀ i ∉ A, 0 < z i) ∧
  ∀ e, touches A (N.src e) ↔ touches A (N.dst e)

theorem criticalFaceOfFailure (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (q : S → ℝ)
    (hq : ∀ i, 0 < q i) (T : ℝ) (R : Set ℝ)
    (reg : ∀ᵐ t ∂volume.restrict (Ioi T), t ∈ R)
    (cluster : N.Clusters μ u q T R) (bad : ¬ EssentialLimit μ u q) :
    ∃ A, N.CriticalFace μ u q R A := by
  classical
  obtain ⟨y,hy,j,hj⟩ := N.failureBoundary μ u q hq T R reg cluster bad
  let F := Finset.univ.filter (fun A : Finset S => A.Nonempty ∧
    ∃ z, N.TailProfile μ u q R z ∧ ∀ i ∈ A, z i = 0)
  have h : {j} ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.singleton_nonempty _,y,hy,by simpa using! hj⟩
  obtain ⟨A,ha,maxA⟩ := Finset.exists_max_image F Finset.card ⟨_,h⟩
  obtain ⟨ne,z,hz,van⟩ := (Finset.mem_filter.mp ha).2
  have res (x : S → ℝ) (hx : N.TailProfile μ u q R x)
      (v : ∀ i ∈ A, x i = 0) (i : S) (hi : i ∉ A) : 0 < x i := by
    apply lt_of_le_of_ne (hx.2.1 i)
    intro eq
    have mem : insert i A ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_nonempty _ _,x,hx,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact eq.symm
      exact v k hk
    have l := maxA _ mem
    rw [Finset.card_insert_of_notMem hi] at l
    exact Nat.not_succ_le_self _ l
  have zero (i : S) : i ∈ A ↔ z i = 0 :=
    ⟨van i,fun eq => Classical.byContradiction fun hi => (res z hz van i hi).ne' eq⟩
  refine ⟨A,ne,⟨z,hz,van⟩,res,fun e => ?_⟩
  rw [← zeroActivity q z hq A zero, ← zeroActivity q z hq A zero, hz.2.2.1 e]

end SpatialBarrier.Network

end

/-! ### NormalizedCap -/

section

open Real MeasureTheory Filter Topology

namespace SpatialBarrier

noncomputable def capValue (n : ℕ) (x : ℝ) :=
  -outer (exp (-(n : ℝ))) x / ((n : ℝ)+1)

theorem capLimit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => capValue n x) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have l := ((tendsto_const_nhds (x := √x)).add
    (((tendsto_const_nhds (x := x)).add h).sqrt)).log (by positivity)
  have a := ((l.const_mul 2).sub_const 1).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at a
  have b := a.const_add 1
  rw [add_zero] at b
  refine b.congr fun n => ?_
  simp only [capValue, outer, log_exp]
  field_simp
  ring

theorem capBound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    |capValue n x| ≤ 5 := by
  let d := exp (-(n : ℝ))
  have dp : 0 < d := exp_pos _
  have d1 : d ≤ 1 := exp_le_one_iff.mpr (by simp)
  have h : √d ≤ √x + √(x+d) :=
    (sqrt_le_sqrt (le_add_of_nonneg_left hx)).trans (le_add_of_nonneg_left (sqrt_nonneg x))
  have sdp : 0 < √d := by positivity
  have lo := log_le_log sdp h
  rw [log_sqrt dp.le, show log d = -(n : ℝ) from log_exp _] at lo
  have up := Real.log_le_sub_one_of_pos (sdp.trans_le h)
  have hu : √(x+d) ≤ 2 := by nlinarith [sq_sqrt (show 0 ≤ x+d by positivity)]
  have hx1 : √x ≤ 1 := by nlinarith [sq_sqrt hx]
  unfold capValue outer
  rw [log_exp, abs_div, abs_of_pos (show 0 < (n : ℝ)+1 by positivity),
    div_le_iff₀ (by positivity : 0 < (n : ℝ)+1), abs_le]
  change -_ ≤ -(-(n : ℝ) - 2 * log (√x + √(x+d))) ∧
    -(-(n : ℝ) - 2 * log (√x + √(x+d))) ≤ _
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

end SpatialBarrier

end

/-! ### BoundaryReturn -/

section

open Set Filter

namespace SpatialBarrier

/-- A continuous proxy need only be observed at dense regular times. -/
theorem lastRegularEntry (R : Set ℝ) (denseR : Dense R)
    (x : ℝ → ℝ) (hx : Continuous x) {a b l u : ℝ}
    (hlu : l < u) (hb : x b < u) (hit : ∃ t ∈ Icc a b, u ≤ x t) :
    ∃ c ∈ R, a ≤ c ∧ c < b ∧ l < x c ∧ ∀ t ∈ Icc c b, x t < u := by
  have hc : IsCompact (Icc a b ∩ {t | u ≤ x t}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hx)
  obtain ⟨t, ht, htx⟩ := hit
  obtain ⟨d, hd, hmax⟩ := hc.exists_isGreatest ⟨t, ht, htx⟩
  have hdb : d < b := lt_of_le_of_ne hd.1.2 (by
    intro he
    exact hb.not_ge (he ▸ (show u ≤ x d from hd.2)))
  have ho : IsOpen {s | l < x s} := isOpen_lt continuous_const hx
  obtain ⟨v, w, hvw, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (show d ∈ {s | l < x s} from hlu.trans_le hd.2))
  obtain ⟨c, cr, dc, cw⟩ := denseR.exists_between (lt_min hdb hvw.2)
  refine ⟨c, cr, hd.1.1.trans dc.le, (lt_min_iff.mp cw).1,
    hs ⟨hvw.1.trans dc, (lt_min_iff.mp cw).2⟩, ?_⟩
  intro s h
  exact lt_of_not_ge fun he =>
    (dc.trans_le h.1).not_ge (hmax ⟨⟨hd.1.1.trans (dc.le.trans h.1), h.2⟩, he⟩)

/-- G is the negative cost divided by its cap normalization. The cap at
the initial time may depend on that time. The entrance cap is fixed.
No convergence rate or uniformity across caps is needed at the face. -/
theorem excludeBoundaryReturn (R : Set ℝ) (denseR : Dense R)
    (x : ℝ → ℝ) (hx : Continuous x) (G : ℕ → ℝ → ℝ)
    (T l u ε : ℝ) (hlu : l < u) (hl : 0 < l) (he : 0 < ε)
    (entry : ∀ c ∈ R, T ≤ c → l < x c → x c < u → 2 * ε ≤ G 0 c)
    (start : ∀ a ∈ R, T ≤ a → x a < l → ∃ n, 2 * ε ≤ G n a)
    (budget : ∀ n a b, a ∈ R → b ∈ R → T ≤ a → a < b →
      (∀ t ∈ Icc a b, x t < u) → G n a ≤ G n b + ε)
    (τ : ℕ → ℝ) (hr : ∀ k, τ k ∈ R) (ht : Tendsto τ atTop atTop)
    (xf : Tendsto (fun k => x (τ k)) atTop (nhds 0))
    (gf : ∀ n, Tendsto (fun k => G n (τ k)) atTop (nhds 0)) : False := by
  have returns (A : ℝ) (n : ℕ) : ∃ b ∈ R, A < b ∧ x b < l ∧
      G 0 b < ε ∧ G n b < ε := by
    obtain ⟨k, hk, hxl, h0, hgn⟩ := ((ht.eventually (eventually_gt_atTop A)).and
      ((xf.eventually (gt_mem_nhds hl)).and (((gf 0).eventually (gt_mem_nhds he)).and
        ((gf n).eventually (gt_mem_nhds he))))).exists
    exact ⟨τ k, hr k, hk, hxl, h0, hgn⟩
  obtain ⟨a, ar, ha, xa, _⟩ := returns T 0
  obtain ⟨n, hn⟩ := start a ar ha.le xa
  obtain ⟨b, br, ab, xb, gb, gn⟩ := returns a n
  by_cases hit : ∃ t ∈ Icc a b, u ≤ x t
  · obtain ⟨c, cr, ac, cb, xc, stay⟩ :=
      lastRegularEntry R denseR x hx hlu (xb.trans hlu) hit
    have tc := ha.le.trans ac
    have lower := entry c cr tc xc (stay c ⟨le_rfl, cb.le⟩)
    have upper := budget 0 c b cr br tc cb stay
    linarith only [lower, upper, gb]
  · have stay : ∀ t ∈ Icc a b, x t < u :=
      fun t ht => lt_of_not_ge (fun h => hit ⟨t, ht, h⟩)
    have upper := budget n a b ar br ha.le ab stay
    linarith only [hn, upper, gn]

end SpatialBarrier

end

/-! ### BoundaryDissipation -/

section

open Filter MeasureTheory Set

namespace SpatialBarrier

/-- Exclude a zero-proxy cluster from a local integrated estimate.
B absorbs the uniform constant in the normalized cost inequality.
The start limit is pointwise in time, with no uniformity in the cap. -/
theorem excludeByDissipation (R : Set ℝ) (denseR : Dense R)
    (x : ℝ → ℝ) (hx : Continuous x) (G : ℕ → ℝ → ℝ)
    (B : ℝ → ℝ) (T l u κ : ℝ) (hl : 0 < l) (hlu : l < u) (hk : 0 < κ)
    (hB : IntegrableOn B (Ioi T)) (pos : ∀ t, 0 ≤ B t)
    (entry : ∀ c ∈ R, T ≤ c → l < x c → x c < u → κ ≤ G 0 c)
    (start : ∀ a ∈ R, T ≤ a → x a < l →
      ∃ z, κ < z ∧ Tendsto (fun n => G n a) atTop (nhds z))
    (bound : ∀ n a b, a ∈ R → b ∈ R → T ≤ a → a < b →
      (∀ t ∈ Icc a b, x t < u) → G n a ≤ G n b + ∫ t in Ioc a b, B t)
    (τ : ℕ → ℝ) (hr : ∀ k, τ k ∈ R) (ht : Tendsto τ atTop atTop)
    (xf : Tendsto (fun k => x (τ k)) atTop (nhds 0))
    (gf : ∀ n, Tendsto (fun k => G n (τ k)) atTop (nhds 0)) : False := by
  have tail : Tendsto (fun a : ℝ => ∫ t in Ioi a, B t) atTop (nhds 0) :=
    tendsto_integral_Ioi_zero (b := fun a : ℝ => a) tendsto_id
  have he : 0 < κ / 2 := half_pos hk
  obtain ⟨A, ha⟩ := eventually_atTop.1 (tail.eventually (gt_mem_nhds he))
  refine excludeBoundaryReturn R denseR x hx G (max T A) l u (κ/2) hlu hl he
    ?_ ?_ ?_ τ hr ht xf gf
  · intro c cr hc cl cu
    rw [show 2 * (κ/2) = κ by ring]
    exact entry c cr (max_le_iff.mp hc).1 cl cu
  · intro a ar h xa
    obtain ⟨z, hz, lim⟩ := start a ar (max_le_iff.mp h).1 xa
    obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hz)).exists
    exact ⟨n, by linarith only [show κ < G n a from hn]⟩
  · intro n a b ar br h ab stay
    obtain ⟨ta, aa⟩ := max_le_iff.mp h
    have mono : (∫ t in Ioc a b, B t) ≤ ∫ t in Ioi a, B t :=
      setIntegral_mono_set (hB.mono_set (Ioi_subset_Ioi ta))
        (Eventually.of_forall pos) (Eventually.of_forall fun _ ht' => ht'.1)
    exact (bound n a b ar br ta ab stay).trans (by linarith only [mono, show (∫ t in Ioi a, B t) < κ / 2 from ha a aa])

end SpatialBarrier

end

/-! ### CapEndpoints -/

section

open MeasureTheory Filter Topology Set Real

namespace SpatialBarrier

variable {X : Type*} [MeasurableSpace X]

noncomputable def normalizedCost (μ : Measure X) (H χ : X → ℝ) (U : ℝ) (n : ℕ) :=
  (∫ x, χ x * capValue n (H x) ∂μ) - U / ((n : ℝ)+1)

/-- The start limit for the actual outer function. The weight may
include the member probabilities as well as the product cutoff. -/
theorem startLimit (μ : Measure X) (H χ : X → ℝ) (U : ℝ)
    (mh : Measurable H) (ic : Integrable χ μ)
    (pos : ∀ᵐ x ∂μ, χ x ≠ 0 → 0 < H x ∧ H x ≤ 1) :
    Tendsto (normalizedCost μ H χ U) atTop (𝓝 (∫ x, χ x ∂μ)) := by
  have h : Tendsto (fun n => ∫ x, χ x * capValue n (H x) ∂μ) atTop
      (𝓝 (∫ x, χ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖χ x‖ * 5)
      ?_ (ic.norm.mul_const 5) ?_ ?_
    · intro n
      refine ic.aestronglyMeasurable.mul ?_
      have m : Measurable (fun x => capValue n (H x)) := by
        unfold capValue outer
        fun_prop
      exact m.aestronglyMeasurable
    · intro n
      filter_upwards [pos] with x hx
      by_cases hχ : χ x = 0
      · simp [hχ]
      rw [norm_mul, Real.norm_eq_abs (capValue _ _)]
      exact mul_le_mul_of_nonneg_left (capBound n (hx hχ).1.le (hx hχ).2) (norm_nonneg _)
    · filter_upwards [pos] with x hx
      by_cases hχ : χ x = 0
      · simp [hχ]
      simpa only [mul_one] using! (capLimit (hx hχ).1).const_mul (χ x)
  have u := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul U
  simpa only [normalizedCost, mul_zero, sub_zero, mul_one_div] using! h.sub u

/-- A single almost-everywhere face sequence suffices simultaneously
for all fixed caps. The cutoff need not converge. -/
theorem faceLimit (μ : Measure X) [IsFiniteMeasure μ] (H χ : ℕ → X → ℝ) (U : ℕ → ℝ)
    (mh : ∀ k, Measurable (H k)) (mc : ∀ k, Measurable (χ k))
    (bd : ∀ k, ∀ᵐ x ∂μ, |χ k x| ≤ 1 ∧ 0 ≤ H k x ∧ H k x ≤ 1)
    (face : ∀ᵐ x ∂μ, Tendsto (fun k => H k x) atTop (𝓝 0))
    (hu : Tendsto U atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun k => normalizedCost μ (H k) (χ k) (U k) n) atTop (𝓝 0) := by
  have h : Tendsto (fun k => ∫ x, χ k x * capValue n (H k x) ∂μ) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 5)
      ?_ (integrable_const _) ?_ ?_
    · intro k
      apply Measurable.aestronglyMeasurable
      unfold capValue outer
      fun_prop
    · intro k
      filter_upwards [bd k] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul hx.1 (capBound n hx.2.1 hx.2.2) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    · filter_upwards [face, ae_all_iff.mpr bd] with x hx bx
      have cont : ContinuousAt (capValue n) 0 := by
        unfold capValue outer
        fun_prop (disch := positivity)
      have c := cont.tendsto.comp hx
      rw [show capValue n 0 = 0 by simp [capValue, outerZero (exp_pos _)]] at c
      refine squeeze_zero_norm (fun k => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp c)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact (bx k).1)
  simpa only [normalizedCost, integral_zero, zero_div, sub_zero] using! h.sub (hu.div_const ((n:ℝ)+1))

end SpatialBarrier

end

/-! ### CapEntry -/

section

open MeasureTheory Set Filter Real Topology

namespace SpatialBarrier

theorem capContinuous (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : ContinuousAt (capValue n) x := by
  unfold capValue outer
  fun_prop (disch := positivity)

theorem capPositive (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < capValue n x := by
  let d := exp (-(n : ℝ))
  have dp : 0 < d := exp_pos _
  have h : √d < √x + √(x+d) :=
    (sqrt_le_sqrt (le_add_of_nonneg_left hx.le)).trans_lt
      (lt_add_of_pos_left _ (by positivity))
  have l := log_lt_log (by positivity : 0 < √d) h
  rw [log_sqrt dp.le] at l
  exact div_pos (neg_pos.mpr (show outer d x < 0 by unfold outer; linarith)) (by positivity)

variable {X : Type*} [MeasurableSpace X]

/-- At a constant entrance profile each terminal member choice has the
same positive numerator. The limiting weights have total mass one. -/
theorem entryLimit (μ : Measure X) [IsFiniteMeasure μ] (H χ : ℕ → X → ℝ) (U : ℕ → ℝ)
    (mh : ∀ k, Measurable (H k)) (mc : ∀ k, Measurable (χ k))
    (bd : ∀ k, ∀ᵐ x ∂μ, |χ k x| ≤ 1 ∧ 0 ≤ H k x ∧ H k x ≤ 1)
    (z : ℝ) (hz : 0 < z) (w : X → ℝ) (mass : (∫ x, w x ∂μ) = 1)
    (en : ∀ᵐ x ∂μ, Tendsto (fun k => H k x) atTop (𝓝 z))
    (we : ∀ᵐ x ∂μ, Tendsto (fun k => χ k x) atTop (𝓝 (w x)))
    (hu : Tendsto U atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun k => normalizedCost μ (H k) (χ k) (U k) n) atTop (𝓝 (capValue n z)) := by
  have h : Tendsto (fun k => ∫ x, χ k x * capValue n (H k x) ∂μ) atTop
      (𝓝 (∫ x, w x * capValue n z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 5)
      ?_ (integrable_const _) ?_ ?_
    · intro k
      apply Measurable.aestronglyMeasurable
      unfold capValue outer
      fun_prop
    · intro k
      filter_upwards [bd k] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul hx.1 (capBound n hx.2.1 hx.2.2) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    · filter_upwards [en, we] with x h1 h2
      exact h2.mul ((capContinuous n hz.le).tendsto.comp h1)
  rw [integral_mul_const, mass, one_mul] at h
  simpa only [normalizedCost, zero_div, sub_zero] using! h.sub (hu.div_const ((n:ℝ)+1))

end SpatialBarrier

end

/-! ### CappedExclusion -/

section

open MeasureTheory Filter Topology Set

namespace SpatialBarrier

/-- Sequential positivity gives a uniform gap on a late entrance slice,
even if the slice is eventually empty. -/
theorem lateGap (R : Set ℝ) (G : ℝ → ℝ)
    (cluster : ∀ τ : ℕ → ℝ, (∀ k, τ k ∈ R) → Tendsto τ atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z, 0 < z ∧ Tendsto (G ∘ τ ∘ φ) atTop (𝓝 z)) :
    ∃ T κ : ℝ, 0 < κ ∧ ∀ t ∈ R, T ≤ t → κ ≤ G t := by
  by_contra! bad
  have sel (k : ℕ) : ∃ t ∈ R, (k : ℝ) ≤ t ∧ G t < 1/((k : ℝ)+1) :=
    bad k _ (by positivity)
  choose τ hτ ht hg using sel
  have h : Tendsto τ atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ,z,hz,hlim⟩ := cluster τ hτ h
  have up := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  exact hz.not_ge (le_of_tendsto_of_tendsto hlim up (Eventually.of_forall fun k => (hg (φ k)).le))

variable {X : Type*} [MeasurableSpace X]

/-- Compactness information required only for sequences in the
entrance slice. The limiting value may depend on the subsequence. -/
def EntranceProfiles (μ : Measure X) (R : Set ℝ) (H χ : ℝ → X → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ τ : ℕ → ℝ, (∀ k, τ k ∈ R) → Tendsto τ atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℝ, 0 < z ∧ ∃ w : X → ℝ,
      (∫ x, w x ∂μ) = 1 ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => H (τ (φ k)) x) atTop (𝓝 z)) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => χ (τ (φ k)) x) atTop (𝓝 (w x))) ∧
      Tendsto (fun k => U (τ (φ k))) atTop (𝓝 0)

/-- The two cap limits and the uniform entrance gap are conclusions.
The outstanding analytic input is the local dissipation inequality,
together with the profile information from concentration. -/
theorem excludeCappedFace (μ : Measure X) [IsFiniteMeasure μ]
    (R : Set ℝ) (denseR : Dense R) (x : ℝ → ℝ) (hx : Continuous x)
    (H χ : ℝ → X → ℝ) (U B : ℝ → ℝ) (T l u : ℝ) (n₀ : ℕ)
    (hl : 0 < l) (hlu : l < u)
    (mh : ∀ t ∈ R, Measurable (H t)) (mc : ∀ t ∈ R, Measurable (χ t))
    (bd : ∀ t ∈ R, ∀ᵐ y ∂μ, |χ t y| ≤ 1 ∧ 0 ≤ H t y ∧ H t y ≤ 1)
    (hB : IntegrableOn B (Ioi T)) (pos : ∀ t, 0 ≤ B t)
    (profiles : EntranceProfiles μ {t | t ∈ R ∧ l < x t ∧ x t < u} H χ U)
    (interior : ∀ a ∈ R, T ≤ a → x a < l →
      1/2 < (∫ y, χ a y ∂μ) ∧ (∀ᵐ y ∂μ, χ a y ≠ 0 → 0 < H a y))
    (bound : ∀ n : ℕ, ∀ a b, a ∈ R → b ∈ R → T ≤ a → a < b →
      (∀ t ∈ Icc a b, x t < u) →
      normalizedCost μ (H a) (χ a) (U a) (n+n₀) ≤
        normalizedCost μ (H b) (χ b) (U b) (n+n₀) + ∫ t in Ioc a b, B t)
    (τ : ℕ → ℝ) (hr : ∀ k, τ k ∈ R) (ht : Tendsto τ atTop atTop)
    (xf : Tendsto (fun k => x (τ k)) atTop (𝓝 0))
    (face : ∀ᵐ y ∂μ, Tendsto (fun k => H (τ k) y) atTop (𝓝 0))
    (hu : Tendsto (U ∘ τ) atTop (𝓝 0)) : False := by
  let G := fun n t => normalizedCost μ (H t) (χ t) (U t) (n+n₀)
  let S := {t | t ∈ R ∧ l < x t ∧ x t < u}
  have cl (σ : ℕ → ℝ) (mem : ∀ k, σ k ∈ S) (hs : Tendsto σ atTop atTop) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z, 0 < z ∧ Tendsto (G 0 ∘ σ ∘ φ) atTop (𝓝 z) := by
    obtain ⟨φ,hφ,z,hz,w,mass,en,we,uu⟩ := profiles σ mem hs
    refine ⟨φ,hφ,_,capPositive (0+n₀) hz,?_⟩
    exact entryLimit μ (H ∘ σ ∘ φ) (χ ∘ σ ∘ φ) (U ∘ σ ∘ φ)
      (fun k => mh _ (mem (φ k)).1) (fun k => mc _ (mem (φ k)).1)
      (fun k => bd _ (mem (φ k)).1) z hz w mass en we uu _
  obtain ⟨A,κ,hκ,gap⟩ := lateGap S (G 0) cl
  refine excludeByDissipation R denseR x hx G B (max T A) l u (min κ (1/4))
    hl hlu (lt_min hκ (by norm_num)) (hB.mono_set (Ioi_subset_Ioi (le_max_left _ _)))
    pos ?_ ?_ ?_ τ hr ht xf ?_
  · intro t tr t0 tl tu
    exact (min_le_left _ _).trans (gap t ⟨tr,tl,tu⟩ (max_le_iff.mp t0).2)
  · intro a ar a0 al
    obtain ⟨mass,hp⟩ := interior a ar (max_le_iff.mp a0).1 al
    have ic : Integrable (χ a) μ :=
      (integrable_const (1 : ℝ)).mono' (mc a ar).aestronglyMeasurable
        ((bd a ar).mono fun y hy => (Real.norm_eq_abs _).le.trans hy.1)
    have h := startLimit μ (H a) (χ a) (U a) (mh a ar) ic
      ((hp.and (bd a ar)).mono fun y hy hc => ⟨hy.1 hc, hy.2.2.2⟩)
    exact ⟨_,(min_le_right _ _).trans_lt (by linarith : (1:ℝ)/4 < ∫ y, χ a y ∂μ),
      h.comp (tendsto_add_atTop_nat n₀)⟩
  · intro n a b ar br ta
    exact bound n a b ar br (max_le_iff.mp ta).1
  · intro n
    exact faceLimit μ (H ∘ τ) (χ ∘ τ) (U ∘ τ) (fun k => mh _ (hr k))
      (fun k => mc _ (hr k)) (fun k => bd _ (hr k)) face hu (n+n₀)

end SpatialBarrier

end

/-! ### ResidentGap -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S I Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem meanLimit (u : ℕ → Ω → ℝ) (z : ℝ)
    (h : ∀ n, Integrable (u n) μ)
    (l : Tendsto (fun n => ∫ x, |u n x-z| ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (nhds z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ l
  intro n
  have k := abs_integral_le_integral_abs (μ := μ) (f := fun x => u n x-z)
  rw [integral_sub (h n) (integrable_const z), integral_const, probReal_univ, one_smul] at k
  rw [Real.dist_eq]
  exact k

noncomputable def mean (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (t : ℝ) (i : S) :=
  ∫ x, u t x i ∂μ

noncomputable def missing (A : Finset S) (z : S → ℝ) := ∑ i ∈ A, z i

omit [Fintype S] in
theorem missingZero (A : Finset S) (z : S → ℝ) (p : ∀ i, 0 ≤ z i) :
    missing A z = 0 ↔ ∀ i ∈ A, z i = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p i)

variable (N : Network S I)

theorem residentGap (u : ℝ → Ω → S → ℝ) (q : S → ℝ) (T : ℝ) (R : Set ℝ)
    (hu : ∀ t ∈ R, ∀ i, Integrable (fun x => u t x i) μ)
    (cl : N.Clusters μ u q T R) (A : Finset S) (face : N.CriticalFace μ u q R A)
    (i : S) (hi : i ∉ A) :
    ∃ D κ : ℝ, 0 < κ ∧ ∀ t ∈ R, D ≤ t → missing A (mean μ u t) < κ → κ ≤ mean μ u t i := by
  let G := fun t => max (missing A (mean μ u t)) (mean μ u t i)
  have gap : ∃ D κ : ℝ, 0 < κ ∧ ∀ t ∈ R ∩ Ici T, D ≤ t → κ ≤ G t := by
    apply lateGap
    intro τ mem ht
    obtain ⟨z,cz,p,edge,φ,hφ,l⟩ := cl τ (fun n => (mem n).2) (fun n => (mem n).1) ht
    have profile : N.TailProfile μ u q R z :=
      ⟨cz,p,edge,τ ∘ φ,fun n => (mem (φ n)).1,ht.comp hφ.tendsto_atTop,l⟩
    have pos : 0 < max (missing A z) (z i) := by
      rcases (Finset.sum_nonneg (s := A) (fun j _ => p j)).eq_or_lt with eq|lt
      · have h := face.2.2.1 z profile ((missingZero A z p).mp eq.symm) i hi
        exact h.trans_le (le_max_right _ _)
      exact lt.trans_le (le_max_left _ _)
    have lim (j : S) : Tendsto (fun n => mean μ u (τ (φ n)) j) atTop (nhds (z j)) :=
      meanLimit (μ := μ) (fun n x => u (τ (φ n)) x j) (z j)
        (fun n => hu _ (mem (φ n)).1 j) (l j)
    exact ⟨φ,hφ,_,pos,(tendsto_finsetSum A (fun j _ => lim j)).max (lim i)⟩
  obtain ⟨D,κ,hκ,b⟩ := gap
  refine ⟨max D T,κ,hκ,?_⟩
  intro t rt h lt
  obtain ⟨d,t0⟩ := max_le_iff.mp h
  exact (le_max_iff.mp (b t ⟨rt,t0⟩ d)).resolve_left lt.not_ge

end SpatialBarrier.Network

end

/-! ### SpatialSamples -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S Ω X : Type*} [Fintype S] [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X}

theorem vectorAlmostEverywhere (u : ℕ → Ω → S → ℝ) (z : S → ℝ)
    (hi : ∀ n i, Integrable (fun x => u n x i) μ) [IsFiniteMeasure μ]
    (near : ∀ i, Tendsto (fun n => ∫ x, |u n x i-z i| ∂μ) atTop (nhds 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun n => u (φ n) x) atTop (nhds z) := by
  let f := fun n x => ∑ i, |u n x i - z i|
  have d (n : ℕ) (i : S) (_ : i ∈ Finset.univ) :
      Integrable (fun x => |u n x i - z i|) μ :=
    ((hi n i).sub (integrable_const (z i))).abs
  have fi (n : ℕ) : Integrable (f n) μ := integrable_finsetSum _ (d n)
  have ft : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (nhds 0) := by
    simp only [f, integral_finsetSum Finset.univ (d _)]
    simpa only [Finset.sum_const_zero] using! tendsto_finsetSum Finset.univ (fun i _ => near i)
  have m : TendstoInMeasure μ f atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have eq (n : ℕ) : eLpNorm (f n) 1 μ = ENNReal.ofReal (∫ x, f n x ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_enorm (fi n).aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm (fi n)]
      have nn (x : Ω) : 0 ≤ f n x := Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [Real.norm_eq_abs, abs_of_nonneg (nn _)]
    simp only [sub_zero, eq]
    simpa using! (ENNReal.continuous_ofReal.tendsto _).comp ft
  obtain ⟨φ,hφ,h⟩ := m.exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [h] with x hx
  apply tendsto_pi_nhds.mpr
  intro i
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    Finset.single_le_sum (fun j _ => abs_nonneg (u (φ n) x j-z j)) (Finset.mem_univ i)) hx

omit [Fintype S] in
theorem sampleProfile {G : Type*} [Fintype G] (sample : G → X → Ω)
    (mp : ∀ g, MeasurePreserving (sample g) ν μ) (u : ℕ → Ω → S → ℝ) (z : S → ℝ)
    (point : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (nhds z)) :
    ∀ᵐ y ∂ν, Tendsto (fun n g => u n (sample g y)) atTop (nhds (fun _ => z)) := by
  have joint : ∀ᵐ y ∂ν, ∀ g, Tendsto (fun n => u n (sample g y)) atTop (nhds z) :=
    eventually_all.mpr fun g => (mp g).quasiMeasurePreserving.ae point
  exact joint.mono fun _ h => tendsto_pi_nhds.mpr h

end SpatialBarrier.Network

end

/-! ### ProxyLimit -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

omit [Fintype S] in
/-- Convergence of any bounded continuous-on-the-orthant scalar test
on the same almost everywhere convergent subsequence. -/
theorem averageTest (u : ℕ → Ω → S → ℝ) (z : S → ℝ)
    (point : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (nhds z))
    (nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x)
    (g : (S → ℝ) → ℝ) (C : ℝ) (bd : ∀ y, 0 ≤ y → |g y| ≤ C)
    (cont : ContinuousWithinAt g (Ici 0) z)
    (meas : ∀ n, AEStronglyMeasurable (fun x => g (u n x)) μ) :
    Tendsto (fun n => ∫ x, g (u n x) ∂μ) atTop (nhds (g z)) := by
  have l : Tendsto (fun n => ∫ x, g (u n x) ∂μ) atTop (nhds (∫ _ : Ω, g z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C) meas (integrable_const _)
    · intro n
      filter_upwards [nn n] with x hx
      simpa only [Real.norm_eq_abs] using! bd _ hx
    filter_upwards [point,ae_all_iff.mpr nn] with x hx h
    exact cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx,Eventually.of_forall h⟩)
  simpa only [integral_const, probReal_univ, one_smul] using! l

theorem proxyLimit {I : Type*} (N : Network S I) (u : ℕ → Ω → S → ℝ) (q z w : S → ℝ)
    (hw : N.Invariant w) (p : ∀ i, 0 < w i) (cz : N.SameClass z q)
    (point : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (nhds z))
    (nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x)
    (hi : ∀ n i, Integrable (fun x => u n x i) μ)
    (c : ℝ → ℝ) (H : ℝ) (hp : 0 ≤ H) (mh : density w q ≤ H) (cont : Continuous c)
    (cut : ∀ y, 0 ≤ y → 0 ≤ c y ∧ c y ≤ 1 ∧ (y ≤ H → c y = 1) ∧ (2*H ≤ y → c y = 0))
    (nz : ∀ i, 0 ≤ z i) (A : Finset S) :
    Tendsto (fun n => ∑ i ∈ A, ∫ x, u n x i * c (density w (u n x)) ∂μ)
      atTop (nhds (missing A z)) := by
  apply tendsto_finsetSum A
  intro i _
  let g := fun y : S → ℝ => y i * c (density w y)
  have b (y : S → ℝ) (hy : 0 ≤ y) : |g y| ≤ 2*H / w i := by
    have h (j : S) (_ : j ∈ Finset.univ) := mul_nonneg (p j).le (hy j)
    obtain ⟨pc,lc,_,zero⟩ := cut (density w y) (Finset.sum_nonneg h)
    unfold g
    rw [abs_of_nonneg (mul_nonneg (hy i) pc), le_div_iff₀ (p i), mul_comm, ← mul_assoc]
    rcases le_total (density w y) (2*H) with l|l
    · exact (mul_le_of_le_one_right (h i (Finset.mem_univ _)) lc).trans
        ((Finset.single_le_sum h (Finset.mem_univ i)).trans l)
    rw [zero l,mul_zero]
    positivity
  have m (n : ℕ) : AEStronglyMeasurable (fun x => g (u n x)) μ :=
    (hi n i).aestronglyMeasurable.mul
      (cont.comp_aestronglyMeasurable (densityIntegral w _ (hi n)).1.aestronglyMeasurable)
  have cg : Continuous g := by unfold g density; fun_prop
  have lim := averageTest u z point nn g _ b cg.continuousWithinAt m
  have h : 0 ≤ density w z := Finset.sum_nonneg fun j _ => mul_nonneg (p j).le (nz j)
  have one := (cut _ h).2.2.1 ((N.sameDensity hw cz).trans_le mh)
  simpa only [g,one,mul_one] using! lim

end SpatialBarrier.Network

end

/-! ### SampleTail -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier.Network

variable {S I Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : Network S I)

def Tracks (μ : Measure Ω) (u : ℝ → Ω → S → ℝ) (q : S → ℝ)
    (R : Set ℝ) (A : Finset S) (x : ℝ → ℝ) : Prop :=
  ∀ z, N.TailProfile μ u q R z → ∀ τ : ℕ → ℝ, (∀ n, τ n ∈ R) →
    (∀ᵐ y ∂μ, Tendsto (fun n => u (τ n) y) atTop (nhds z)) →
    Tendsto (x ∘ τ) atTop (nhds (missing A z))

theorem tracksCutoff (u : ℝ → Ω → S → ℝ) (q w : S → ℝ)
    (hw : N.Invariant w) (p : ∀ i, 0 < w i) (R : Set ℝ)
    (nn : ∀ t ∈ R, ∀ᵐ y ∂μ, 0 ≤ u t y)
    (hi : ∀ t ∈ R, ∀ i, Integrable (fun y => u t y i) μ)
    (c : ℝ → ℝ) (H : ℝ) (hp : 0 ≤ H) (mh : density w q ≤ H) (cont : Continuous c)
    (cut : ∀ y, 0 ≤ y → 0 ≤ c y ∧ c y ≤ 1 ∧ (y ≤ H → c y = 1) ∧ (2*H ≤ y → c y = 0))
    (A : Finset S) (x : ℝ → ℝ)
    (rep : ∀ t ∈ R, x t = ∑ i ∈ A, ∫ y, u t y i * c (density w (u t y)) ∂μ) :
    N.Tracks μ u q R A x := by
  intro z hz τ r point
  exact (N.proxyLimit (μ := μ) (u ∘ τ) q z w hw p hz.1 point (fun n => nn _ (r n))
    (fun n => hi _ (r n)) c H hp mh cont cut hz.2.1 A).congr'
      (Eventually.of_forall fun n => (rep _ (r n)).symm)

theorem sampleTail (u : ℝ → Ω → S → ℝ) (q : S → ℝ) (R : Set ℝ) (T : ℝ)
    (hi : ∀ t ∈ R, ∀ i, Integrable (fun y => u t y i) μ)
    (cl : N.Clusters μ u q T R)
    (τ : ℕ → ℝ) (r : ∀ n, τ n ∈ R) (ht : Tendsto τ atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z, N.TailProfile μ u q R z ∧
      ∀ᵐ y ∂μ, Tendsto (fun n => u (τ (φ n)) y) atTop (nhds z) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop T))
  let d := fun n : ℕ => n+k
  have hd : StrictMono d := fun _ _ h => Nat.add_lt_add_right h k
  obtain ⟨z,cz,nz,edge,ψ,hψ,l⟩ := cl (τ ∘ d) (fun n => hk _ (Nat.le_add_left k n))
    (fun _ => r _) (ht.comp hd.tendsto_atTop)
  have tp : N.TailProfile μ u q R z :=
    ⟨cz,nz,edge,τ ∘ d ∘ ψ,fun _ => r _,ht.comp (hd.comp hψ).tendsto_atTop,l⟩
  obtain ⟨β,hβ,point⟩ := vectorAlmostEverywhere (μ := μ) (u ∘ τ ∘ d ∘ ψ) z
    (fun _ => hi _ (r _)) l
  exact ⟨d ∘ ψ ∘ β,hd.comp (hψ.comp hβ),z,tp,point⟩

end SpatialBarrier.Network

end

/-! ### EntryProxy -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d w : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {H : ℝ}

theorem timeExt (F : ℝ → ℝ) (h : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable F volume 0 b) :
    Continuous (fun t => ∫ r in (0:ℝ)..|t|, F r) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have q := intervalIntegral.continuousOn_primitive_interval'
    (h (|t|+1) (by positivity)) left_mem_uIcc
  rw [uIcc_of_le (by positivity : (0:ℝ) ≤ |t|+1)] at q
  have s : Tendsto (fun t : ℝ => |t|) (𝓝 t) (𝓝[Set.Icc 0 (|t|+1)] |t|) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_abs.continuousAt,
      (continuous_abs.continuousAt.eventually (gt_mem_nhds
        (by linarith : |t| < |t|+1))).mono fun x z => ⟨abs_nonneg x,(le_of_lt z)⟩⟩
  exact (q |t| ⟨abs_nonneg _,by linarith⟩).tendsto.comp s

omit [IsProbabilityMeasure μ] in
theorem proxy (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (en : Energy μ N q u p B) (wp : ∀ j, 0 < w j) (hp : 0 < H) (i : S) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ᵐ t ∂volume.restrict (Ioi 0),
      r t = ∫ x, u t x i * squareCut H (density w (u t x)) ∂μ := by
  obtain ⟨g,s,k,e⟩ := squareExtension wp hp
  let G := fun y : S → ℝ => y i * g y
  have sg : ContDiff ℝ ∞ G := (by fun_prop : ContDiff ℝ ∞ (fun y : S → ℝ => y i)).mul s
  have kg : HasCompactSupport G := HasCompactSupport.mul_left k
  let F := fun t => ∫ x, localVelocity N.field d G (u t x)
    (rootGradient (u t x) (p t x)) ∂μ
  refine ⟨fun t => (∫ x, G (u₀ x) ∂μ) + ∫ r in (0:ℝ)..|t|, F r,
    continuous_const.add (timeExt F (fun t h => sol.localInt G sg kg 0 t le_rfl h)),?_⟩
  filter_upwards [ae_restrict_of_ae (sol.identity G sg kg),en.slice,
    ae_restrict_mem measurableSet_Ioi] with t h a b
  have tp : 0 ≤ t := le_of_lt b
  rw [abs_of_nonneg tp]
  refine (h tp).symm.trans (integral_congr_ae ?_)
  filter_upwards [a.1] with x y
  exact congrArg (fun c => u t x i*c) (e _ fun j => (y j).le)

theorem reflectedDense {R : Set ℝ} (h : ∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ R) :
    Dense {t | |t| ∈ R} := by
  have a := (ae_restrict_iff' measurableSet_Ioi).mp h
  have nz : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  apply Measure.dense_of_ae (μ := volume)
  filter_upwards [a,(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae a,
    nz] with t u v n
  rcases lt_or_gt_of_ne n with b|b
  · rw [abs_of_neg b]
    exact v (neg_pos.mpr b)
  rw [abs_of_pos b]
  exact u b

end SpatialBarrier.Entry

end

/-! ### EntryClusters -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d w : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {H : ℝ}

theorem clusters (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (hq : N.Balanced q) (en : Energy μ N q u p B)
    (wp : ∀ j, 0 < w j) (hw : N.Invariant w) (hp : 0 < H) (mh : 2*density w q ≤ H)
    (P : ℝ) (slices : ∀ᵐ t ∂volume.restrict (Ioi 0),
      (∀ i, Integrable (fun x => u t x i) μ) ∧
      N.SameClass (fun i => ∫ x, u t x i ∂μ) q ∧
      ∀ i, rootVariance μ (fun x => u t x i) ≤ P * B t) :
    ∃ R : Set ℝ, (∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ R) ∧
      N.Clusters μ u q 0 R ∧
      (∀ t ∈ R, ∀ᵐ x ∂μ, ∀ i, 0 < u t x i) ∧
      (∀ t ∈ R, ∀ i, Integrable (fun x => u t x i) μ) ∧
      ∀ t ∈ R, N.SameClass (fun i => ∫ x, u t x i ∂μ) q := by
  obtain ⟨U,a,f⟩ := moments sol hq en wp hp (density w) (by unfold density; fun_prop)
  choose V b g using fun i => moments sol hq en wp hp
    (fun x : S → ℝ => w i * x i) (by fun_prop)
  let R := {t | t ∈ U ∧ (∀ i, t ∈ V i) ∧
    (∀ᵐ x ∂μ, ∀ i, 0 < u t x i) ∧
    Integrable (fun x => N.dissipation (u t x) q) μ ∧
    (∫ x, N.dissipation (u t x) q ∂μ) ≤ B t ∧
    (∀ i, Integrable (fun x => u t x i) μ) ∧
    N.SameClass (fun i => ∫ x, u t x i ∂μ) q ∧
    ∀ i, rootVariance μ (fun x => u t x i) ≤ P * B t}
  have r : ∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ R := by
    filter_upwards [a,ae_all_iff.mpr b,en.slice,slices] with t h v k l
    exact ⟨h,v,k.1,k.2.1,k.2.2.1,l⟩
  have pos (t) (ht : t ∈ R) := ht.2.2.1
  have hu (t) (ht : t ∈ R) := ht.2.2.2.2.2.1
  have cls (t) (ht : t ∈ R) := ht.2.2.2.2.2.2.1
  refine ⟨R,r,?_,pos,hu,cls⟩
  obtain ⟨c,cut⟩ := squareCutSpec hp
  exact N.regularCluster w wp hw q hq.1 u B 0 R en.int en.nonneg r pos hu
    (fun t ht i => rootInt (hu t ht i) ((pos t ht).mono fun _ y => (y i).le))
    cls (fun _ h => h.2.2.2.1) (fun _ h => h.2.2.2.2.1) P
    (fun _ h => h.2.2.2.2.2.2.2) (squareCut H) H mh c cut
    (fun i => (g i R (fun _ h => h.2.1 i)).1) (fun i => (g i R (fun _ h => h.2.1 i)).2)
    (f R (fun _ h => h.1)).1

end SpatialBarrier.Entry

end

/-! ### EntryTail -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d w : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {H : ℝ}

def reflect (u : ℝ → Ω → S → ℝ) (t : ℝ) := u |t|

theorem tail (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (hq : N.Balanced q) (en : Energy μ N q u p B)
    (wp : ∀ j, 0 < w j) (hw : N.Invariant w) (hp : 0 < H) (mh : 2*density w q ≤ H)
    (P : ℝ) (slices : ∀ᵐ t ∂volume.restrict (Ioi 0),
      (∀ i, Integrable (fun x => u t x i) μ) ∧
      N.SameClass (fun i => ∫ x, u t x i ∂μ) q ∧
      ∀ i, rootVariance μ (fun x => u t x i) ≤ P * B t) :
    ∃ R : Set ℝ, Dense R ∧ (∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ R) ∧
      N.Clusters μ (reflect u) q 0 R ∧
      (∀ t ∈ R, ∀ᵐ x ∂μ, ∀ i, 0 < reflect u t x i) ∧
      (∀ t ∈ R, ∀ i, Integrable (fun x => reflect u t x i) μ) ∧
      (∀ t ∈ R, N.SameClass (fun i => ∫ x, reflect u t x i ∂μ) q) ∧
      ∀ A : Finset S, ∃ x : ℝ → ℝ, Continuous x ∧ N.Tracks μ (reflect u) q R A x ∧
        ∀ t ∈ R, x t = ∑ i ∈ A, ∫ y, reflect u t y i * squareCut H (density w (reflect u t y)) ∂μ := by
  obtain ⟨T,a,cl,pos,hi,cls⟩ := clusters sol hq en wp hw hp mh P slices
  choose r c h using proxy sol en wp hp
  let U := {t | t ∈ T ∧ ∀ i, r i t = ∫ x, u t x i * squareCut H (density w (u t x)) ∂μ}
  have good : ∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ U := a.and (ae_all_iff.mpr h)
  let R := {t | |t| ∈ U}
  have b (t) (m : t ∈ R) : |t| ∈ T := m.1
  refine ⟨R,reflectedDense good,?_,?_,fun t m => pos _ (b t m),fun t m => hi _ (b t m),
    fun t m => cls _ (b t m),?_⟩
  · filter_upwards [good,ae_restrict_mem measurableSet_Ioi] with t g t0
    exact (show |t| ∈ U by rw [abs_of_pos t0];exact g)
  · intro τ p r ht
    have a' (n) : |τ n| = τ n := abs_of_nonneg (p n)
    have l (n) : τ n ∈ T := (a' n) ▸ b _ (r n)
    obtain ⟨z,f,y,e,φ,m,v⟩ := cl τ p l ht
    exact ⟨z,f,y,e,φ,m,fun i => by simpa only [reflect,a'] using! v i⟩
  intro A
  let x := fun t => ∑ i ∈ A, r i |t|
  have eq (t) (m : t ∈ R) : x t =
      ∑ i ∈ A, ∫ y, reflect u t y i * squareCut H (density w (reflect u t y)) ∂μ :=
    Finset.sum_congr rfl fun i _ => m.2 i
  obtain ⟨a₁,a₂⟩ := squareCutSpec hp
  have z : 0 ≤ density w q := Finset.sum_nonneg fun j _ =>
    mul_nonneg (wp j).le (hq.1 j).le
  exact ⟨x,continuous_finsetSum _ fun i _ => (c i).comp continuous_abs,
    N.tracksCutoff (reflect u) q w hw wp R
      (fun t m => (pos _ (b t m)).mono fun _ j i => (j i).le)
      (fun t m => hi _ (b t m)) (squareCut H) H hp.le (by linarith) a₁ a₂ A x eq,eq⟩

end SpatialBarrier.Entry

end

/-! ### EntryInputs -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d w : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {H P : ℝ}

/-- Analytic data supplied by the renormalized solution, its entropy inequality,
and a Poincaré estimate for the square roots. -/
structure Inputs (μ : Measure Ω) (N : Network S E) (q d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ)
    (B : ℝ → ℝ) (P : ℝ) : Prop where
  sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x))
  mu : Measurable (Function.uncurry u)
  mp : Measurable (Function.uncurry p)
  nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ j, 0 ≤ u t x j
  m₀ : Measurable u₀
  pos : ∀ᵐ x ∂μ, ∀ j, 0 < u₀ x j
  i₀ : ∀ j, Integrable (fun x => u₀ x j) μ
  int : IntegrableOn B (Ioi 0)
  nonneg : ∀ t, 0 ≤ B t
  slices : ∀ᵐ t ∂volume.restrict (Ioi 0),
    (∀ i, rootVariance μ (fun x => u t x i) ≤ P * B t) ∧
    Integrable (fun x => fisherSum (p t x)) μ ∧
    (∫ x, fisherSum (p t x) ∂μ) ≤ B t ∧
    ((∀ᵐ x ∂μ, ∀ i, 0 < u t x i) →
      Integrable (fun x => N.dissipation (u t x) q) μ ∧
      (∫ x, N.dissipation (u t x) q ∂μ) ≤ B t)

theorem Inputs.energyOn (h : Inputs μ N q d u₀ u p B P) (a b : ℝ)
    (ap : 0 ≤ a) (bp : 0 ≤ b) :
    Integrable (fun z : ℝ × Ω => ‖p z.1 z.2‖^2) ((volume.restrict (uIoc a b)).prod μ) :=
  fisherLocal h.mp h.int (h.slices.mono fun _ e => ⟨e.2.1,e.2.2.1⟩) a b ap bp

theorem Inputs.energy (h : Inputs μ N q d u₀ u p B P) (t : ℝ) (tp : 0 ≤ t) :
    Integrable (fun z : ℝ × Ω => ‖p z.1 z.2‖^2) ((volume.restrict (Ioc 0 t)).prod μ) := by
  have r := h.energyOn 0 t le_rfl tp
  rwa [uIoc_of_le tp] at r

theorem Inputs.integrable (h : Inputs μ N q d u₀ u p B P) (cons : N.Conservative) :
    ∀ᵐ t, 0 ≤ t → ∀ j, Integrable (fun x => u t x j) μ :=
  sliceIntegrable h.sol h.mu h.mp h.energy h.nn h.m₀
    (h.pos.mono fun _ b j => (b j).le) h.i₀ cons

theorem Inputs.reduce (h : Inputs μ N q d u₀ u p B P)
    (hq : N.Balanced q) (dp : ∀ i, 0 < d i) (wp : ∀ j, 0 < w j) (hw : N.Invariant w)
    (cq : N.SameClass q (fun i => ∫ x, u₀ x i ∂μ))
    (hp : 0 < H) (mh : 2*density w q ≤ H) :
    ∃ R : Set ℝ, Dense R ∧ (∀ᵐ t ∂volume.restrict (Ioi 0), t ∈ R) ∧
      N.Clusters μ (reflect u) q 0 R ∧
      (∀ t ∈ R, ∀ᵐ x ∂μ, ∀ i, 0 < reflect u t x i) ∧
      (∀ t ∈ R, ∀ i, Integrable (fun x => reflect u t x i) μ) ∧
      (∀ t ∈ R, N.SameClass (fun i => ∫ x, reflect u t x i ∂μ) q) ∧
      ∀ A : Finset S, ∃ x : ℝ → ℝ, Continuous x ∧ N.Tracks μ (reflect u) q R A x ∧
        ∀ t ∈ R, x t = ∑ i ∈ A, ∫ y, reflect u t y i * squareCut H (density w (reflect u t y)) ∂μ := by
  have cons : N.Conservative := ⟨w,wp,hw⟩
  have pp := positive h.sol h.mu h.mp h.energy h.nn h.m₀ h.pos cons dp
  have cp := sameClass h.sol h.mu h.mp h.energy h.nn h.m₀
    (h.pos.mono fun _ b j => (b j).le) h.i₀ cons cq
  have e : Energy μ N q u p B := by
    refine ⟨h.int,h.nonneg,?_⟩
    filter_upwards [h.slices,ae_restrict_of_ae pp,ae_restrict_mem measurableSet_Ioi]
      with t a b v
    obtain ⟨_,fi,fb,j⟩ := a
    have z := b (le_of_lt v)
    exact ⟨z,(j z).1,(j z).2,fi,fb⟩
  apply tail h.sol hq e wp hw hp mh P
  filter_upwards [h.slices,ae_restrict_of_ae cp,ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (h.integrable cons)] with t a b v z
  exact ⟨z (le_of_lt v),b (le_of_lt v) (z (le_of_lt v)),a.1⟩

end SpatialBarrier.Entry

end

/-! ### FiniteCovariance -/

section

namespace SpatialBarrier

structure FinLaw (A : Type*) [Fintype A] where
  w : A → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

namespace FinLaw
variable {A B : Type*} [Fintype A] [Fintype B] (p : FinLaw A)

noncomputable def avg (f : A → ℝ) := ∑ i, p.w i*f i

theorem mono {f g : A → ℝ} (h : ∀ i, f i ≤ g i) : p.avg f ≤ p.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.pos i)

theorem const (x : ℝ) : p.avg (fun _ => x) = x := by
  rw [avg,← Finset.sum_mul,p.mass,one_mul]

theorem add (f g : A → ℝ) : p.avg (fun i => f i+g i) = p.avg f+p.avg g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem mul (f : A → ℝ) (x : ℝ) : p.avg (fun i => x*f i) = x*p.avg f := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem right (f : A → ℝ) (x : ℝ) : p.avg (fun i => f i*x) = p.avg f*x := by
  simp only [avg,Finset.sum_mul,mul_assoc]

theorem covariance (W R C : A → ℝ)
    (h : ∀ i j, (W i-W j)*(R j-R i) ≤ C i+C j) :
    p.avg W*p.avg R ≤ p.avg (fun i => W i*R i)+p.avg C := by
  have step (i) : W i*p.avg R+p.avg W*R i ≤ W i*R i+p.avg (fun j => W j*R j)+C i+p.avg C := by
    have z := p.mono (f := fun j => W i*R j+W j*R i)
      (g := fun j => W i*R i+W j*R j+C i+C j) (fun j => by linarith [h i j])
    rwa [p.add,p.mul,p.right,p.add,p.add,p.add,p.const,p.const] at z
  have q := p.mono step
  rw [p.add,p.right,p.mul,p.add,p.add,p.add,p.const,p.const] at q
  linarith

theorem nested (q : A → FinLaw B) (W R C : A → B → ℝ) (D : A → ℝ)
    (inside : ∀ i x y, (W i x-W i y)*(R i y-R i x) ≤ C i x+C i y)
    (outer : ∀ i j, ((q i).avg (W i)-(q j).avg (W j))*
      ((q j).avg (R j)-(q i).avg (R i)) ≤ D i+D j) :
    p.avg (fun i => (q i).avg (W i)) * p.avg (fun i => (q i).avg (R i)) ≤
      p.avg (fun i => (q i).avg (fun j => W i j*R i j+C i j)+D i) := by
  refine (p.covariance _ _ D outer).trans ?_
  rw [p.add]
  refine add_le_add (p.mono ?_) le_rfl
  intro i
  rw [(q i).add]
  exact (q i).covariance _ _ _ (inside i)

end FinLaw
end SpatialBarrier

end

/-! ### MemberLaw -/

section

namespace SpatialBarrier.FinLaw

variable {A : Type*} [Fintype A] {B : A → Type*} [∀ i, Fintype (B i)] [DecidableEq A]

omit [DecidableEq A] in
theorem sumAvg {C : Type*} [Fintype C] (p : FinLaw A) (f : A → C → ℝ) :
    p.avg (fun x => ∑ i, f x i) = ∑ i, p.avg (fun x => f x i) := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def independent (p : ∀ i, FinLaw (B i)) : FinLaw (∀ i, B i) where
  w x := ∏ i, (p i).w (x i)
  pos x := Finset.prod_nonneg fun i _ => (p i).pos (x i)
  mass := by rw [← Fintype.prod_sum (fun i b => (p i).w b)]; simp only [mass, Finset.prod_const_one]

theorem marginal (p : ∀ i, FinLaw (B i)) (k : A) (g : ∀ i, B i → ℝ) :
    (independent p).avg (fun x => g k (x k)) = (p k).avg (g k) := by
  let h := fun (i : A) b => (p i).w b * if i = k then g i b else 1
  have h₁ (x : ∀ i, B i) : (∏ i, h i (x i)) = (independent p).w x*g k (x k) := by
    unfold h
    rw [Finset.prod_mul_distrib, Finset.prod_eq_single k (f := fun i => if i = k then g i (x i) else 1)]
    · simp only [ite_true,independent]
    · intro i _ ne
      exact ite_eq_right ne
    · simp
  have h₂ (i : A) : (∑ b, h i b) = if i = k then (p k).avg (g k) else 1 := by
    by_cases e : i = k
    · subst i
      simp only [h, ite_true, avg]
    simp only [h, ite_eq_right e, mul_one, mass]
  have z := Fintype.prod_sum h
  simp only [h₁,h₂,Finset.prod_ite_eq',Finset.mem_univ,ite_true] at z
  exact z.symm

theorem cancelMember (p : ∀ i, FinLaw (B i)) (pos : ∀ i b, 0 < (p i).w b) (f : ∀ i, B i → ℝ) :
    (independent p).avg (fun x => ∑ i, f i (x i)/(p i).w (x i)) = ∑ i, ∑ b, f i b := by
  rw [sumAvg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [marginal p i (fun i b => f i b/(p i).w b)]
  exact Finset.sum_congr rfl fun b _ => mul_div_cancel₀ _ (pos i b).ne'

end SpatialBarrier.FinLaw

end

/-! ### Resampling -/

section

namespace SpatialBarrier.FinLaw

variable {A : Type*} [Fintype A] {B : A → Type*} [∀ i, Fintype (B i)] [DecidableEq A]

theorem resample (p : ∀ i, FinLaw (B i)) (k : A) (g : (∀ i, B i) → ℝ) :
    (independent p).avg (fun x => (p k).avg (fun b => g (Function.update x k b))) =
      (independent p).avg g := by
  let swap : (∀ i, B i) × B k → (∀ i, B i) × B k :=
    fun z => (Function.update z.1 k z.2,z.1 k)
  have inv : Function.Involutive swap := by
    intro z
    simp [swap]
  let f := fun z : (∀ i, B i) × B k => (independent p).w z.1*((p k).w z.2*g z.1)
  have h (x : ∀ i, B i) (b : B k) :
      f (swap (x,b)) = (independent p).w x*((p k).w b*g (Function.update x k b)) := by
    have w (y : ∀ i, B i) : (independent p).w y =
        (∏ i ∈ Finset.univ.erase k, (p i).w (y i))*(p k).w (y k) :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ k)).symm
    have t : (∏ i ∈ Finset.univ.erase k, (p i).w ((Function.update x k b) i)) =
        ∏ i ∈ Finset.univ.erase k, (p i).w (x i) :=
      Finset.prod_congr rfl fun i h => by rw [Function.update_of_ne (Finset.mem_erase.mp h).1]
    dsimp only [f,swap]
    rw [w,w x,t,Function.update_self]
    ring
  have e : ∑ z, f (swap z) = ∑ z, f z := Equiv.sum_comp (inv.toPerm) f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp_rw [h,← Finset.mul_sum] at e
  refine e.trans ?_
  exact Finset.sum_congr rfl fun x _ => by
    dsimp only [f]
    rw [← Finset.mul_sum,← Finset.sum_mul,(p k).mass,one_mul]

end SpatialBarrier.FinLaw

end

/-! ### FieldSpeed -/

section

namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] {q u M : S → ℝ} (N : Network S I)

noncomputable def incoming (q M : S → ℝ) (e : I) (i : S) :=
  2 + 2*N.flux q e*(monomial (M/q) (N.dst e)/(M/q) i)/q i

noncomputable def outgoing (M : S → ℝ) (e : I) (i : S) :=
  N.k e * (monomial M (N.src e)/M i)

noncomputable def speed (q M : S → ℝ) (i : S) :=
  ∑ e, max (N.incoming q M e i) (N.outgoing M e i) *
    |(N.dst e i : ℝ)-(N.src e i : ℝ)|

omit [Fintype I] in
theorem outgoingNonneg (p : ∀ j, 0 < M j) (e : I) (i : S) :
    0 ≤ N.outgoing M e i :=
  (mul_pos (N.positive e) (div_pos (monomialPos p _) (p i))).le

theorem incomingBound (hq : ∀ j, 0 < q j) (hu : ∀ j, 0 < u j)
    (ub : u ≤ M) (e : I) (i : S) (edge : 0 < N.dst e i) :
    N.flux u e ≤ N.incoming q M e i*(u i+N.dissipation u q) := by
  have h (j) : 0 < (u/q) j := div_pos (hu j) (hq j)
  have b : u/q ≤ M/q := fun j => div_le_div_of_nonneg_right (ub j) (hq j).le
  have p (j) := (h j).trans_le (b j)
  let F := monomial (M/q) (N.dst e)/(M/q) i
  have f : 0 < F := div_pos (monomialPos p _) (p i)
  have z : monomial (u/q) (N.dst e) ≤ F*(u i/q i) :=
    stripFactor (u := u/q) h b _ i edge
  have a : 2*N.flux q e*(F*(u i/q i)) = 2*N.flux q e*F/q i*u i := by ring
  have c := N.fluxPos hq e
  have r := N.entropyPositive hq hu
  change _ ≤ (2+2*N.flux q e*F/q i)*_
  linarith only [a,hu i,N.arrowCarry hq hu e,mul_le_mul_of_nonneg_left z
    (show 0 ≤ 2*N.flux q e by positivity),
    mul_nonneg (div_nonneg (show 0 ≤ 2*N.flux q e*F by positivity) (hq i).le) r]

theorem fieldSpeed (hq : ∀ j, 0 < q j) (hu : ∀ j, 0 < u j)
    (ub : u ≤ M) (i : S) :
    |N.field u i| ≤ N.speed q M i*(u i+N.dissipation u q) := by
  have p (j) := (hu j).trans_le (ub j)
  have r := N.entropyPositive hq hu
  have b := add_nonneg (hu i).le r
  unfold field speed
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun e _ => ?_
  rw [abs_mul,abs_of_pos (N.fluxPos hu e),mul_right_comm (max _ _)]
  by_cases h : N.src e i = N.dst e i
  · simp [h]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases v : 0 < N.dst e i
  · exact (N.incomingBound hq hu ub e i v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) b)
  have k : 0 < N.src e i := Nat.pos_of_ne_zero fun a => h (a.trans (Nat.eq_zero_of_not_pos v).symm)
  calc
    _ ≤ N.outgoing M e i*u i := by
      unfold flux outgoing
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (stripFactor hu ub _ i k) (N.positive e).le
    _ ≤ _ := mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right r) (hu i).le
      ((N.outgoingNonneg p e i).trans (le_max_right _ _))

end SpatialBarrier.Network

end

/-! ### FieldDrift -/

section

namespace SpatialBarrier.Correction

variable {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]
    {N : J → J → ℝ} {X : G → ℝ} {w : J → G → ℝ} {T C D : ℝ}

noncomputable def reachableFees (N : J → J → ℝ) (X : G → ℝ) (w : J → G → ℝ)
    (T : ℝ) (i : J) (v : ℝ) :=
  ∑ j, if 0 < N j i then fee X (w j) T v else 0

theorem priceRange (np : ∀ j i, N j i ∈ Set.Icc 0 C) (i : J) (v : ℝ) :
    price N X w T i v ∈ Set.Icc 0 (C*reachableFees N X w T i v) := by
  unfold price reachableFees
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (np j i).1 (rampRange _).1,
    Finset.sum_le_sum fun j _ => ?_⟩
  split
  · exact mul_le_mul_of_nonneg_right (np j i).2 (rampRange _).1
  next h => rw [le_antisymm (le_of_not_gt h) (np j i).1,zero_mul,mul_zero]

theorem incomingFee (np : ∀ j i, N j i ∈ Set.Icc 0 C)
    (i : J) {c m b E : ℝ} (cp : c ∈ Set.Icc 0 C) (mp : 0 ≤ m)
    (edge : m*|price N X w T i b-price N X w T i m| ≤ E*D) :
    price N X w T i b*(c*m) ≤
      C*C*(m*reachableFees N X w T i m)+C*E*D := by
  have p := priceRange (X := X) (w := w) (T := T) np i b
  have q := priceRange (X := X) (w := w) (T := T) np i m
  have a := cp.1.trans cp.2
  have u := (mul_le_mul_of_nonneg_left (le_abs_self _) mp).trans edge
  linarith only [mul_le_mul_of_nonneg_right cp.2 (mul_nonneg mp p.1),
    mul_le_mul_of_nonneg_left u a,mul_le_mul_of_nonneg_left q.2 (mul_nonneg a mp)]

theorem fieldDrift [DecidableEq J] {A : J → J → ℝ} (inv : ∀ i j,
    ∑ k, N i k*A k j = if i = j then -1 else 0)
    (off : ∀ i j, i ≠ j → 0 ≤ A i j) (b db extra E : J → ℝ)
    (i : O → J) (c m : O → ℝ)
    (np : ∀ j k, N j k ∈ Set.Icc 0 C)
    (bp : ∀ j, 0 ≤ b j) (dp : 0 ≤ D) (ep : ∀ j, 0 ≤ E j)
    (cp : ∀ o, c o ∈ Set.Icc 0 C) (mp : ∀ o, 0 ≤ m o)
    (field : ∀ j, db j ≤ (∑ k, A j k*b k)+extra j+
      ∑ o, if i o = j then c o*m o else 0)
    (edge : ∀ j k, j ≠ k → 0 < A j k →
      b k * |price N X w T j (b j)-price N X w T j (b k)| ≤ E j*D)
    (high : ∀ o, m o*|price N X w T (i o) (b (i o))-price N X w T (i o) (m o)| ≤ E (i o)*D) :
    (∑ j, price N X w T j (b j)*db j) ≤
      -(∑ j, b j * fee X (w j) T (b j)) +
      C*C*(∑ o, m o*reachableFees N X w T (i o) (m o))+
      ((∑ k, ∑ j, max (A j k) 0*E j)+(∑ o, C*E (i o)))*D+
      ∑ j, price N X w T j (b j)*extra j := by
  let P (j) := price N X w T j (b j)
  have z := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (field j) (show 0 ≤ P j from (priceRange np j (b j)).1))
  simp only [mul_add,Finset.sum_add_distrib] at z
  have e : (∑ j, P j*(∑ o, if i o = j then c o*m o else 0)) =
      ∑ o, P (i o)*(c o*m o) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite]
  rw [e] at z
  have h := Finset.sum_le_sum (s := Finset.univ) fun o _ =>
    incomingFee np (i o) (cp o) (mp o) (high o)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at h
  unfold P at z
  linarith only [z,h,priceDrift inv off b E bp dp ep edge]

end SpatialBarrier.Correction

end

/-! ### CorrectionTwelve -/

section

open Real
namespace SpatialBarrier.Correction

variable {G J O : Type*} [Fintype G] [Fintype J] [Fintype O]

def Arrival (N : J → J → ℝ) (X : G → ℝ) (w : J → G → ℝ) (T C D r : ℝ)
    (i : J) (x y : ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x ≤ C*a ∧ b ≤ C*y ∧ directedCost a b ≤ C*D ∧
    x ≤ C*(y+D) ∧ ∀ j, 0 < N j i → ∀ v, v = x ∨ v = y →
      0 < score X (w j) T v → y ≤ C*(r*v+D)

noncomputable def edgeCost (N : J → J → ℝ) (w : J → G → ℝ) (C : ℝ) (i : J) :=
  (∑ j, N j i*(1+∑ g, w j g))*(C*(C+C*(2*((C+1)*C+C)))+2*((C+1)*C+C))

theorem twelve [DecidableEq J] {N : ℝ → J → J → ℝ} {X : ℝ → G → ℝ} {w : ℝ → J → G → ℝ}
    {T : ℝ → ℝ} {b : ℝ → J → ℝ} {t dT D C : ℝ} {dN : J → J → ℝ} {dX : G → ℝ}
    {dw : J → G → ℝ} {db : J → ℝ}
    (cp : 0 ≤ C) (dp : 0 ≤ D)
    (dn : ∀ j i, HasDerivAt (fun s => N s j i) (dN j i) t)
    (dx : ∀ g, HasDerivAt (fun s => X s g) (dX g) t)
    (dy : ∀ j g, HasDerivAt (fun s => w s j g) (dw j g) t)
    (dt : HasDerivAt T dT t)
    (du : ∀ i, HasDerivAt (fun s => b s i) (db i) t)
    (bp : ∀ i, 0 < b t i) (bu : ∀ i, b t i ≤ 1)
    (tp : 0 ≤ T t) (tr : -C ≤ dT)
    (np : ∀ j i, N t j i ∈ Set.Icc 0 C) (nz : ∀ j i, N t j i = 0 → dN j i = 0)
    (nr : ∀ j i, |dN j i| ≤ C*√D)
    (p : ∀ g, 0 ≤ X t g) (u : ∀ i g, X t g+b t i ≤ 1)
    (q : ∀ j g, w t j g ∈ Set.Icc 0 C) (loss : ∀ g, -(C*X t g) ≤ dX g)
    (rate : ∀ j g, |dw j g| ≤ C*√D)
    (act : ∀ j i, 0 < N t j i → 0 < score (X t) (w t j) (T t) (b t i) →
      b t i ≤ C*D ∧ |db i| ≤ C*D)
    {A : J → J → ℝ} (inv : ∀ i j, ∑ k, N t i k*A k j = if i = j then -1 else 0)
    (off : ∀ i j, i ≠ j → 0 ≤ A i j) (extra : J → ℝ)
    (i : O → J) (c m : O → ℝ)
    (rc : ∀ o, c o ∈ Set.Icc 0 C) (mp : ∀ o, 0 < m o)
    (field : ∀ j, db j ≤ (∑ k, A j k*b t k)+extra j+
      ∑ o, if i o = j then c o*m o else 0)
    {r : ℝ} (rp : 0 ≤ r) (small : (C+1)*C*r ≤ 1/2)
    (edge : ∀ j k, j ≠ k → 0 < A j k →
      Arrival (N t) (X t) (w t) (T t) C D r j (b t k) (b t j))
    (high : ∀ o, Arrival (N t) (X t) (w t) (T t) C D r (i o) (m o) (b t (i o))) :
    ∃ z, HasDerivAt (fun s => potential (N s) (X s) (w s) (T s) (b s)) z t ∧
      z ≤ -(∑ j, b t j * fee (X t) (w t j) (T t) (b t j)) +
        C*C*(∑ o, m o*reachableFees (N t) (X t) (w t) (T t) (i o) (m o))+
        ((∑ k, ∑ j, max (A j k) 0*edgeCost (N t) (w t) C j)+
          (∑ o, C*edgeCost (N t) (w t) C (i o))+
          Fintype.card J*(Fintype.card J*correctionCost (Fintype.card G) C))*D+
        ∑ j, price (N t) (X t) (w t) (T t) j (b t j)*extra j := by
  obtain ⟨z,d,h⟩ := potentialRate cp dp dn dx dy dt du bp bu tp tr np nz nr p u q loss rate act
  refine ⟨z,d,?_⟩
  let E := edgeCost (N t) (w t) C
  have ep (j) : 0 ≤ E j := by
    have a := Finset.sum_nonneg (s := Finset.univ) (fun l _ =>
      mul_nonneg (np l j).1 (add_nonneg zero_le_one
        (Finset.sum_nonneg (s := Finset.univ) (fun g _ => (q l g).1))))
    unfold E edgeCost
    exact mul_nonneg a (by positivity)
  have pay (j x) (xp : 0 < x) (s : Arrival (N t) (X t) (w t) (T t) C D r j x (b t j)) :
      x*|price (N t) (X t) (w t) (T t) j (b t j)-price (N t) (X t) (w t) (T t) j x| ≤ E j*D := by
    obtain ⟨_,_,ap,yp,src,dst,cost,carry,tree⟩ := s
    exact priceEdge ap yp xp (bp j) cp src dst dp cost p (fun l g => (q l g).1)
      j (fun l => (np l j).1) rp carry small tree
  have f := fieldDrift inv off (b t) db extra E i c m np (fun j => (bp j).le) dp ep
    rc (fun o => (mp o).le) field
    (fun j k ne pos => pay j _ (bp k) (edge j k ne pos))
    (fun o => pay _ _ (mp o) (high o))
  unfold E at f
  linarith only [f,h]

end SpatialBarrier.Correction

end

/-! ### PhysicalArrival -/

section

namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] {q u M L : S → ℝ}

noncomputable def missingPart (s : Finset S) (u : S → ℝ) : S → ℝ := by
  classical
  exact fun i => if i ∈ s then u i else 1

noncomputable def residentPart (s : Finset S) (u : S → ℝ) : S → ℝ := by
  classical
  exact fun i => if i ∈ s then 1 else u i

theorem splitMass (s : Finset S) (u : S → ℝ) (a : S → ℕ) :
    monomial (residentPart s u) a * monomial (missingPart s u) a = monomial u a := by
  classical
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> simp [missingPart,residentPart,h]

omit [Fintype S] in
theorem residentPos (s : Finset S) (lp : ∀ i, i ∉ s → 0 < L i) :
    ∀ i, 0 < residentPart s L i := by
  classical
  intro i
  by_cases h : i ∈ s
  · simp [residentPart,h]
  simpa [residentPart,h] using! lp i h

variable (N : Network S I)

omit [Fintype I] in
theorem sourceLower (s : Finset S) (lp : ∀ i, i ∉ s → 0 < L i)
    (lb : ∀ i, i ∉ s → L i ≤ u i) (hu : ∀ j, 0 < u j) (e : I) :
    N.flux (residentPart s L) e * monomial (missingPart s u) (N.src e) ≤ N.flux u e := by
  classical
  unfold flux
  rw [mul_assoc,← splitMass s u]
  apply mul_le_mul_of_nonneg_left _ (N.positive e).le
  have p (i) : 0 < missingPart s u i := by
    by_cases h : i ∈ s <;> simp [missingPart,h,hu i]
  apply mul_le_mul_of_nonneg_right _ (monomialPos p _).le
  refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (residentPos s lp j).le _)
    (fun j _ => pow_le_pow_left₀ (residentPos s lp j).le ?_ _)
  by_cases h : j ∈ s
  · simp [residentPart,h]
  simpa [residentPart,h] using! lb j h

theorem physicalArrival {G J : Type*}
    [Fintype G] {B : J → J → ℝ} {X : G → ℝ} {w : J → G → ℝ} {T C r : ℝ}
    (s : Finset S) (lp : ∀ j, j ∉ s → 0 < L j) (lb : ∀ j, j ∉ s → L j ≤ u j)
    (hq : ∀ j, 0 < q j) (hu : ∀ j, 0 < u j) (ub : u ≤ M)
    (e : I) (k : S) (i : J) (prod : 0 < N.dst e k)
    (src : N.flux q e ≤ N.flux (residentPart s L) e*C)
    (dst : monomial (M/q) (N.dst e)/(M/q) k/q k ≤ C)
    (cost : 1 ≤ N.flux q e*C) (carry : N.incoming q M e k ≤ N.flux (residentPart s L) e*C)
    (tree : ∀ j, 0 < B j i → ∀ v, v = monomial (missingPart s u) (N.src e) ∨ v = u k →
      0 < Correction.score X (w j) T v → u k ≤ C*(r*v+N.dissipation u q)) :
    Correction.Arrival B X w T C (N.dissipation u q) r i
      (monomial (missingPart s u) (N.src e)) (u k) := by
  have p (j) : 0 < (u/q) j := div_pos (hu j) (hq j)
  have f := N.fluxPos (residentPos s lp) e
  have d := N.entropyPositive hq hu
  have m := N.sourceLower s lp lb hu e
  refine ⟨_,_,monomialPos p (N.src e),monomialPos p (N.dst e),?_,?_,?_,?_,tree⟩
  · apply le_of_mul_le_mul_left _ f
    rw [← mul_assoc]
    exact m.trans ((N.fluxScale u q hq e).symm.trans_le
      (mul_le_mul_of_nonneg_right src (monomialPos p _).le))
  · have b : u/q ≤ M/q := fun j => div_le_div_of_nonneg_right (ub j) (hq j).le
    apply (stripFactor p b _ k prod).trans
    rw [Pi.div_apply u q k,← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right dst (hu k).le
  · apply le_of_mul_le_mul_left _ (N.fluxPos hq e)
    rw [← mul_assoc]
    exact (N.edgeDissipation hq hu e).trans (le_mul_of_one_le_left d cost)
  · apply le_of_mul_le_mul_left _ f
    rw [← mul_assoc]
    exact m.trans ((N.incomingBound hq hu ub e k prod).trans
      (mul_le_mul_of_nonneg_right carry (add_nonneg (hu k).le d)))

end SpatialBarrier.Network

end

/-! ### ExpansionCost -/

section

open Relation
namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] {N : Network S I} {s : Finset S}
    {a b : S → ℕ} {u : S → ℝ} {K D : ℝ}

def Production (N : Network S I) (s : Finset S) (a b : S → ℕ) :=
  ∃ (e : I) (c : S → ℕ), (∀ i ∈ s, a i = c i+N.src e i) ∧
    ∀ i ∈ s, b i ≤ c i+N.dst e i

theorem missingMono (hu : ∀ j, 0 < u j) (small : ∀ j ∈ s, u j ≤ 1)
    (h : ∀ i ∈ s, b i ≤ a i) :
    monomial (missingPart s u) a ≤ monomial (missingPart s u) b := by
  classical
  have p (i) : 0 < missingPart s u i := by
    by_cases e : i ∈ s <;> simp [missingPart,e,hu i]
  refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (p j).le _) (fun j _ => ?_)
  by_cases e : j ∈ s
  · simpa [missingPart,e] using! pow_le_pow_of_le_one (hu j).le (small j e) (h j e)
  simp [missingPart,e]

theorem monoAdd (v : S → ℝ) (x y : S → ℕ) :
    monomial v (x+y) = monomial v x * monomial v y := by
  simp [monomial,pow_add,Finset.prod_mul_distrib]

omit [Fintype I] in
theorem productionCost (hu : ∀ j, 0 < u j) (small : ∀ j ∈ s, u j ≤ 1)
    (kp : 0 ≤ K) (dp : 0 ≤ D)
    (edge : ∀ e, monomial (missingPart s u) (N.src e) ≤
      K*(monomial (missingPart s u) (N.dst e)+D))
    (step : N.Production s a b) :
    monomial (missingPart s u) a ≤ K*(monomial (missingPart s u) b+D) := by
  classical
  obtain ⟨e,c,l,r⟩ := step
  have p (i) : 0 < missingPart s u i := by
    by_cases h : i ∈ s <;> simp [missingPart,h,hu i]
  have t := missingMono (a := a) (b := c+N.src e) hu small (fun i hi => (l i hi).ge)
  have v := missingMono (a := c+N.dst e) (b := b) hu small r
  have z := missingMono (a := c) (b := 0) hu small (fun i _ => Nat.zero_le _)
  have f : monomial (missingPart s u) 0 = 1 := by simp [monomial]
  rw [f] at z
  rw [monoAdd] at t v
  linarith only [t,mul_le_mul_of_nonneg_left v kp,
    mul_le_mul_of_nonneg_left (edge e) (monomialPos p c).le,
    mul_le_mul_of_nonneg_right z (mul_nonneg kp dp)]

omit [Fintype I] in
theorem expansionCost (path : ReflTransGen (N.Production s) a b) (kp : 0 ≤ K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u : S → ℝ) (D : ℝ), (∀ j, 0 < u j) →
      (∀ j ∈ s, u j ≤ 1) → 0 ≤ D →
      (∀ e, monomial (missingPart s u) (N.src e) ≤ K*(monomial (missingPart s u) (N.dst e)+D)) →
      monomial (missingPart s u) a ≤ H*(monomial (missingPart s u) b+D) := by
  induction path with
  | refl =>
    exact ⟨1,zero_le_one,fun _ _ _ _ d _ => by rw [one_mul]; exact le_add_of_nonneg_right d⟩
  | @tail y z h e ih =>
    obtain ⟨H,hp,j⟩ := ih
    refine ⟨H*(K+1),by positivity,?_⟩
    intro v d p t l f
    classical
    have q (i) : 0 < missingPart s v i := by
      by_cases g : i ∈ s <;> simp [missingPart,g,p i]
    linarith only [j v d p t l f,
      mul_le_mul_of_nonneg_left (productionCost p t kp l f e) hp,
      mul_nonneg hp (monomialPos q z).le]

end SpatialBarrier.Network

end

/-! ### BoxExpansion -/

section

namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] {q L M u : S → ℝ} {s : Finset S}

theorem targetUpper (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i)
    (ub : ∀ i, i ∉ s → u i ≤ M i) (a : S → ℕ) :
    monomial (u/q) a ≤ monomial (residentPart s M/q) a * monomial (missingPart s u) a := by
  classical
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (div_pos (hu j) (hq j)).le _)
    (fun j _ => ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (div_pos (hu j) (hq j)).le
  by_cases e : j ∈ s
  · simp [residentPart,missingPart,e,div_eq_mul_inv,mul_comm]
  simpa [residentPart,missingPart,e] using! div_le_div_of_nonneg_right (ub j e) (hq j).le

variable (N : Network S I)

theorem boxArrows (hq : ∀ i, 0 < q i) (lp : ∀ i, i ∉ s → 0 < L i)
    (mp : ∀ i, i ∉ s → 0 < M i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : S → ℝ, (∀ i, 0 < u i) →
      (∀ i, i ∉ s → L i ≤ u i) → (∀ i, i ∉ s → u i ≤ M i) →
      ∀ e, monomial (missingPart s u) (N.src e) ≤
        K*(monomial (missingPart s u) (N.dst e)+N.dissipation u q) := by
  classical
  let F := N.flux (residentPart s L)
  let B := fun e => 2*N.flux q e*monomial (residentPart s M/q) (N.dst e)
  let K := ∑ e, (2+B e)/F e
  have fp (e) : 0 < F e := N.fluxPos (residentPos s lp) e
  have bp (e) : 0 < B e := mul_pos (mul_pos (by norm_num) (N.fluxPos hq e))
    (monomialPos (u := residentPart s M/q) (fun i => div_pos (residentPos s mp i) (hq i)) _)
  have nn (e) (_ : e ∈ Finset.univ) : 0 ≤ (2+B e)/F e :=
    (div_pos (by linarith only [bp e]) (fp e)).le
  refine ⟨K,Finset.sum_nonneg nn,?_⟩
  intro v p l m e
  have f := fp e
  have d := N.entropyPositive hq p
  have h : 2+B e ≤ K*F e := (div_le_iff₀ f).mp (Finset.single_le_sum nn (Finset.mem_univ e))
  have z := N.sourceLower s lp l p e
  have r := N.arrowCarry hq p e
  have t := mul_le_mul_of_nonneg_left (targetUpper hq p m (N.dst e))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (N.fluxPos hq e).le)
  have y (i) : 0 < missingPart s v i := by
    by_cases g : i ∈ s <;> simp [missingPart,g,p i]
  have a := (monomialPos y (N.dst e)).le
  apply le_of_mul_le_mul_left _ f
  change F e * _ ≤ _ at z
  have bb := bp e
  unfold B at bb h
  linarith only [z,r,t,mul_le_mul_of_nonneg_right h (add_nonneg a d),a,mul_nonneg bb.le d]

theorem boxExpansion {a b : S → ℕ} (hq : ∀ i, 0 < q i) (lp : ∀ i, i ∉ s → 0 < L i)
    (mp : ∀ i, i ∉ s → 0 < M i) (path : Relation.ReflTransGen (N.Production s) a b) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ u : S → ℝ, (∀ i, 0 < u i) →
      (∀ i, i ∉ s → L i ≤ u i) → (∀ i, i ∉ s → u i ≤ M i) →
      (∀ i ∈ s, u i ≤ 1) → monomial (missingPart s u) a ≤
        H*(monomial (missingPart s u) b+N.dissipation u q) := by
  obtain ⟨K,kp,h⟩ := N.boxArrows hq lp mp
  obtain ⟨H,hp,g⟩ := expansionCost path kp
  exact ⟨H,hp,fun v p l m z => g v _ p z (N.entropyPositive hq p) (h v p l m)⟩

end SpatialBarrier.Network

end

/-! ### TreeActivity -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S I G J : Type*} [Fintype S] [Fintype I] [Fintype G] [DecidableEq G] [Fintype J]
    {N : Network S I} {q L M u : S → ℝ} {s : Finset S} {a : S → ℕ}
    {X w : G → ℝ} {v T : ℝ}

noncomputable def leafMass (g : S → Option G) (a : S → ℕ) (k : G) :=
  ∑ i, if g i = some k then (a i : ℝ) else 0

theorem leafLog (g : S → Option G) (p : ∀ i, 0 < u i) (vp : 0 < v)
    (leaf : ∀ i, 0 < a i → i ∈ s ∧ ∃ k, g i = some k ∧ u i ≤ X k) :
    log (monomial (missingPart s u) a) ≤ ∑ k, leafMass g a k * log (X k+v) := by
  classical
  have z (i) : 0 < missingPart s u i := by
    by_cases h : i ∈ s <;> simp [missingPart,h,p i]
  unfold monomial leafMass
  rw [log_prod (fun i _ => (pow_pos (z i) (a i)).ne')]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k i => (if g i = some k then (a i : ℝ) else 0)*log (X k+v))]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases Nat.eq_zero_or_pos (a i) with e|e
  · simp [e]
  obtain ⟨h,k,t,b⟩ := leaf i e
  have r := log_le_log (p i) (b.trans (le_add_of_nonneg_right vp.le))
  simpa [missingPart,h,t,ite_mul,Real.log_pow] using!
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) (a i))

theorem treeActivity [DecidableEq S] (hq : ∀ j, 0 < q j)
    (lp : ∀ j, j ∉ s → 0 < L j) (mp : ∀ j, j ∉ s → 0 < M j)
    (i : S) (hi : i ∈ s) (A : J → S → ℕ)
    (paths : ∀ j, ReflTransGen (N.Production s) (Pi.single i 1) (A j))
    (g : S → Option G) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u : S → ℝ) (X w : G → ℝ) (v T : ℝ) (d : J → ℝ),
      (∀ j, 0 < u j) → (∀ j, j ∉ s → L j ≤ u j) → (∀ j, j ∉ s → u j ≤ M j) →
      (∀ j ∈ s, u j ≤ 1) → 0 < v →
      (∀ j k, 0 < A j k → k ∈ s ∧ ∃ l, g k = some l ∧ u k ≤ X l) →
      (∀ j, 0 ≤ d j) → (∑ j, d j) = 1 →
      (∀ k, w k = ∑ j, d j * leafMass g (A j) k) →
      0 < Correction.score X w T v → u i ≤ H*(exp (-T)*v+N.dissipation u q) := by
  choose B bp bound using fun j => N.boxExpansion hq lp mp (paths j)
  refine ⟨∑ j, B j,Finset.sum_nonneg (fun j _ => bp j),?_⟩
  intro y Z z x t d p l m sm xp h dp dm avg active
  obtain ⟨j,_,r⟩ := Correction.activeYield d (fun j => leafMass g (A j)) dp dm avg active
  have a := (leafLog g p xp (h j)).trans_lt r
  have f := exp_le_exp.mpr a.le
  have yp (k) : 0 < missingPart s y k := by
    by_cases h' : k ∈ s <;> simp [missingPart,h',p k]
  rw [exp_log (monomialPos yp _),sub_eq_add_neg,exp_add,exp_log xp,mul_comm x] at f
  have e : monomial (missingPart s y) (Pi.single i 1) = y i := by
    simp [monomial,missingPart,Pi.single_apply,hi,apply_ite]
  have k := bound j y p l m sm
  rw [e] at k
  exact k.trans (mul_le_mul (Finset.single_le_sum (fun j _ => bp j) (Finset.mem_univ j))
    (add_le_add f le_rfl) (add_nonneg (monomialPos yp _).le (N.entropyPositive hq p))
    (Finset.sum_nonneg fun j _ => bp j))

end SpatialBarrier.Network

end

/-! ### ControlledCycle -/

section

open Relation
namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] {N : Network S I}
    {q L M u : S → ℝ} {s : Finset S} {i j k : S}

abbrev unitCount (i : S) : S → ℕ := Pi.single i 1

def Transfer (N : Network S I) (s : Finset S) (i j : S) :=
  N.Production s (unitCount i) (unitCount j)

omit [Fintype I] [Fintype S] [DecidableEq S] in
theorem keepCounts {a b : S → ℕ} (h : ReflTransGen (N.Production s) a b) (d : S → ℕ) :
    ReflTransGen (N.Production s) (a+d) (b+d) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨r,c,l,p⟩ := e
    refine ih.tail ⟨r,c+d,?_,?_⟩
    · intro t ht
      simp only [Pi.add_apply,l t ht]
      omega
    intro t ht
    simp only [Pi.add_apply]
    have v := p t ht
    omega

omit [Fintype I] [Fintype S] in
theorem transferPath (h : ReflTransGen (N.Transfer s) i j) :
    ReflTransGen (N.Production s) (unitCount i) (unitCount j) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e

theorem missingUnit (u : S → ℝ) (hi : i ∈ s) :
    monomial (missingPart s u) (unitCount i) = u i := by
  simp [unitCount,monomial,missingPart,Pi.single_apply,hi,apply_ite]

theorem controlledCycle {l : S}
    (hq : ∀ a, 0 < q a) (lp : ∀ a, a ∉ s → 0 < L a) (mp : ∀ a, a ∉ s → 0 < M a)
    (hi : i ∈ s) (hk : k ∈ s) (hl : l ∈ s)
    (step : N.Production s (unitCount i) (unitCount j+unitCount k))
    (back : ReflTransGen (N.Transfer s) j i) (path : ReflTransGen (N.Transfer s) l i) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ v : S → ℝ, (∀ a, 0 < v a) →
      (∀ a, a ∉ s → L a ≤ v a) → (∀ a, a ∉ s → v a ≤ M a) →
      (∀ a ∈ s, v a ≤ ε) → v l ≤ C*N.dissipation v q := by
  have loop := (keepCounts (transferPath back) (unitCount k)).head step
  obtain ⟨B,bp,f⟩ := N.boxExpansion hq lp mp loop
  obtain ⟨A,ap,g⟩ := N.boxExpansion hq lp mp (transferPath path)
  refine ⟨min 1 (1/(2*(B+1))),A*(2*B+1),by positivity,by positivity,?_⟩
  intro v p a b t
  have sm (x) (h : x ∈ s) := (t x h).trans (min_le_left _ _)
  have r := f v p a b sm
  have y := g v p a b sm
  rw [monoAdd,missingUnit v hi,missingUnit v hk] at r
  rw [missingUnit v hl,missingUnit v hi] at y
  have d := (le_div_iff₀ (by positivity : 0 < 2*(B+1))).mp
    ((t k hk).trans (min_le_right _ _))
  have z : v i ≤ 2*B*N.dissipation v q := by
    linarith only [r,mul_le_mul_of_nonneg_left d (p i).le,mul_pos (p i) (p k)]
  linarith only [y,mul_le_mul_of_nonneg_left z ap]

end SpatialBarrier.Network

end

/-! ### MovedLoss -/

section

open MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D m d v C R : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem lossProxy {p : ℝ} (mp : 0 ≤ m) (dp : 0 < d) (vp : 0 < v)
    (h : p ≤ L+2-log v) (b : m*d ≤ v*(C*m+R)) :
    m*p ≤ m*(-log d+L+2+C)+R := by
  have z := log_le_sub_one_of_pos (div_pos dp vp)
  rw [log_div dp.ne' vp.ne'] at z
  have j : m*(d/v) ≤ C*m+R := by
    rw [← mul_div_assoc,div_le_iff₀ vp,mul_comm _ v]
    exact b
  linarith [mul_le_mul_of_nonneg_left z mp,mul_le_mul_of_nonneg_left h mp]

theorem movedThreshold (ap : 0 < a) (i : ι) (cap : S.b i ≤ S.B i*a^2)
    (ka : S.K i*a ≤ 1) (pa : S.P i*a ≤ 1) (q : ι → ℕ) :
    (S.x (S.slot i)+S.b i)/2 ≤ S.cloud a S.x S.b (q+Pi.single i 1) (S.slot i) := by
  have l := (S.cloudPos ap S.pos S.bp q).1 (S.slot i)
  have j := (S.partsPos ap S.pos S.bp i).2
  have r : S.b i ≤ S.x (S.slot i)+S.sizeAt a S.x S.b i := by
    have h := mul_le_of_le_one_left j pa
    have c : S.P i*a*S.sizeAt a S.x S.b i =
        S.b i-shortCap (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) a := by
      unfold sizeAt jumpSize
      rw [mul_div_cancel₀ _ (mul_pos (S.pp i) ap).ne',fullCap,min_eq_left cap]
    have u : shortCap (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) a ≤ S.x (S.slot i) := by
      refine (min_le_right _ _).trans ?_
      rw [mul_right_comm]
      exact mul_le_of_le_one_left (S.pos _).le ka
    linarith
  have e : S.cloud a S.x S.b (q+Pi.single i 1) =
      stepPoint (S.cloud a S.x S.b q) (S.slot i) (S.sizeAt a S.x S.b i) := jumpShift _ _ _ _ _ _
  rw [e]
  simp only [stepPoint,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  linarith

theorem movedLoss (ap : 0 < a) (i : ι) (cap : S.b i ≤ S.B i*a^2)
    (ka : S.K i*a ≤ 1) (pa : S.P i*a ≤ 1) (g : RayControl G L D)
    (mp : 0 ≤ m) (dp : 0 < d) (vp : 0 < v) (vu : v ≤ 1)
    (low : v ≤ (S.x (S.slot i)+S.b i)/2) (b : m*d ≤ v*(C*m+R)) :
    m*S.movedPrice G a S.x S.b i ≤ m*(-log d+L+2+C)+R := by
  refine lossProxy mp dp vp ?_ b
  have h := S.priceRange ap S.pos S.bp g (S.slot i)
  have B (q) := (abs_of_nonneg (h q).1).trans_le (h q).2
  unfold movedPrice
  refine le_trans (integral_mono (countBounded (fun q => B (q+Pi.single i 1)))
    (integrable_const (L+2-log v)) ?_) (by simp)
  intro q
  exact (g.2 _ (S.cloudPos ap S.pos S.bp _).2).2.above vp vu _
    (low.trans (S.movedThreshold ap i cap ka pa q))

end SpatialBarrier.Frame.ScaleData

end

/-! ### DonorLoss -/

section

open MeasureTheory Real Filter
namespace SpatialBarrier.Frame.ScaleData

private theorem upperAverage (f : ℝ → ℝ) {B : ℝ} (bp : 0 ≤ B)
    (b : ∀ r ∈ scaleWindow, f r ≤ B) : (∫ r, f r ∂doubleLaw) ≤ B := by
  by_cases h : Integrable f doubleLaw
  · simpa using! integral_mono_ae h (integrable_const B) (doubleSupport.mono b)
  rwa [integral_undef h]

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t L D m d v C R : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem donorLoss (tp : 0 < t) (tu : t ≤ 1) (i : ι) (I : Finset (Fin n))
    (ka : S.K i*(2*t) ≤ 1) (pa : S.P i*(2*t) ≤ 1) (g : RayControl G L D)
    (mp : 0 ≤ m) (dp : 0 < d) (du : d ≤ 1) (vp : 0 < v) (vu : v ≤ 1)
    (lp : 0 ≤ L) (cp : 0 ≤ C) (rp : 0 ≤ R)
    (low : v ≤ (S.x (S.slot i)+S.b i)/2) (b : m*d ≤ v*(C*m+R)) :
    m*S.donorBase G I i t ≤ S.w i*(m*(-log d+(if S.slot i ∈ I then 4*(-log t) else 0)
      +L+2+C)+R) := by
  have wp := S.wp i
  have dl := neg_nonneg.mpr (log_nonpos dp.le du)
  have tl := neg_nonneg.mpr (log_nonpos tp.le tu)
  have main : m*S.donorMean G i t ≤ S.w i*(m*(-log d+L+2+C)+R) := by
    unfold donorMean
    rw [← integral_const_mul]
    apply upperAverage _ (by positivity)
    intro r hr
    have s := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
    unfold donorSlope
    split
    next cap =>
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (S.movedLoss (tp.trans s.1) i cap
        ((mul_le_mul_of_nonneg_left s.2.le (S.kp _)).trans ka)
        ((mul_le_mul_of_nonneg_left s.2.le (S.pp _).le).trans pa) g mp dp vp vu low b) wp
    rw [mul_zero]
    positivity
  unfold donorBase
  by_cases e : S.slot i ∈ I
  · rw [ite_eq_left e,ite_eq_left e]
    have gate : capGate (S.B i) (S.b i) t ≤ 1 := by
      apply upperAverage _ zero_le_one
      intro r _
      split <;> norm_num
    linarith only [main,mul_le_mul_of_nonneg_left gate
      (by positivity : 0 ≤ m*(4*(-log t))*S.w i)]
  simpa [e] using! main

end SpatialBarrier.Frame.ScaleData

end

/-! ### SpareFactor -/

section

namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] [DecidableEq S] {A : Finset S} {u : S → ℝ}
    {a : S → ℕ} {i : S} {T : ℝ}

theorem spareFactor (hu : ∀ j, 0 < u j) (small : ∀ j ∈ A, u j ≤ 1)
    (tube : ∀ j ∈ A, u j ≤ T) (high : 2 ≤ ∑ j ∈ A, a j) (hi : i ∈ A) (p : 0 < a i) :
    monomial (missingPart A u) a ≤ u i*T := by
  obtain ⟨j,hj,b⟩ : ∃ j ∈ A, unitCount i j < a j := by
    by_contra! h
    have z := high.trans (Finset.sum_le_sum h)
    simp [unitCount,Pi.single_apply,hi] at z
  have q : ∀ k ∈ A, (unitCount i + unitCount j) k ≤ a k := by
    intro k _
    by_cases e : k = j
    · subst k
      simpa [unitCount] using! Nat.succ_le_of_lt b
    by_cases l : k = i
    · subst k
      simp [unitCount,e]
      exact p
    simp [unitCount,l,e]
  have r := missingMono hu small q
  rw [monoAdd,missingUnit _ hi,missingUnit _ hj] at r
  exact r.trans (mul_le_mul_of_nonneg_left (tube _ hj) (hu _).le)

theorem spareCharge {m v d C J E : ℝ} (tp : 0 < T) (mp : 0 ≤ m) (cp : 0 ≤ C)
    (jp : 0 ≤ J) (ep : 0 ≤ E) (spare : m ≤ 2*v*T) (b : d ≤ C*(v+J+E/T)) :
    m*d ≤ v*(C*m+2*C*(T*J+E)) := by
  have z := mul_le_mul_of_nonneg_right spare (show 0 ≤ J+E/T by positivity)
  have eq : 2*v*T*(J+E/T) = 2*v*(T*J+E) := by
    rw [mul_assoc (2*v),mul_add T,mul_div_cancel₀ _ tp.ne']
  rw [eq] at z
  linarith only [mul_le_mul_of_nonneg_left b mp,mul_le_mul_of_nonneg_left z cp]

end SpatialBarrier.Network

end

/-! ### PriceChoice -/

section

open Relation
namespace SpatialBarrier

def Better (p l x y : ℝ) := x < p ∨ (x = p ∧ y < l)

theorem betterChoice {I : Type*} [Fintype I] (r x y : I → ℝ) (p l : ℝ)
    (rp : ∀ e, 0 ≤ r e) (mass : ∑ e, r e = 1)
    (avg : ∑ e, r e*x e = p) (strict : ∑ e, r e*y e < l) :
    ∃ e, 0 < r e ∧ Better p l (x e) (y e) := by
  by_contra! h
  have m (e) : r e*p ≤ r e*x e := by
    rcases (rp e).eq_or_lt with z|z
    · simp [← z]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt fun a => h e z (Or.inl a)) z.le
  have eq (e) (z : 0 < r e) : x e = p := by
    by_contra ne
    have g := (le_of_not_gt fun a => h e z (Or.inl a)).lt_of_ne (Ne.symm ne)
    have b := Finset.sum_lt_sum (fun k _ => m k)
      ⟨e,Finset.mem_univ e,mul_lt_mul_of_pos_left g z⟩
    rw [← Finset.sum_mul,mass,one_mul,avg] at b
    exact (lt_irrefl _ b)
  have b : ∑ e, r e*l ≤ ∑ e, r e*y e := by
    refine Finset.sum_le_sum fun e _ => ?_
    rcases (rp e).eq_or_lt with z|z
    · simp [← z]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt fun a => h e z (Or.inr ⟨eq e z,a⟩)) z.le
  rw [← Finset.sum_mul,mass,one_mul] at b
  exact (not_lt_of_ge b) strict

theorem betterWF {S : Type*} [Finite S] (R : S → S → Prop) (p l : S → ℝ) :
    WellFounded (fun j i => R i j ∧
      (ReflTransGen R j i → Better (p i) (l i) (p j) (l j))) := by
  let B := fun j i => ReflTransGen R i j ∧
    (ReflTransGen R j i → Better (p i) (l i) (p j) (l j))
  have : Std.Irrefl B := ⟨fun i h => by
    rcases h.2 .refl with u|u
    · exact lt_irrefl _ u
    exact lt_irrefl _ u.2⟩
  have : IsTrans S B := by
    constructor
    intro k j i a b
    refine ⟨b.1.trans a.1,fun h => ?_⟩
    have u := a.2 (h.trans b.1)
    have v := b.2 (a.1.trans h)
    unfold Better at u v ⊢
    rcases u with u|⟨u,f⟩ <;> rcases v with v|⟨v,g⟩
    · exact Or.inl (u.trans v)
    · exact Or.inl (u.trans_eq v)
    · exact Or.inl (u.trans_lt v)
    exact Or.inr ⟨u.trans v,f.trans g⟩
  exact Subrelation.wf (fun h => ⟨ReflTransGen.single h.1,h.2⟩)
    (Finite.wellFounded_of_trans_of_irrefl B)

end SpatialBarrier

end

/-! ### Cascade -/

section

open Real
namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] {H K D t : ℝ} {u V : S → ℝ}

noncomputable def charge (a : S → ℕ) (V : S → ℝ) :=
  ∑ i, (a i : ℝ)*V i

theorem chargeProduct (a : S → ℕ) (hp : 0 ≤ H) (dp : 0 ≤ D)
    (p : ∀ j, 0 < u j) (sm : ∀ j, u j ≤ 1)
    (child : ∀ j, 0 < a j → u j ≤ H*(exp (V j)+D))
    (price : charge a V ≤ t) :
    monomial u a ≤ (2*H+monomial (fun _ => 2*H) a)*(exp t+D) := by
  have m := Finset.prod_nonneg (s := Finset.univ)
    (fun j _ => pow_nonneg (show 0 ≤ 2*H by positivity) (a j))
  change 0 ≤ monomial (fun _ => 2*H) a at m
  by_cases h : ∃ j, 0 < a j ∧ u j ≤ 2*H*D
  · obtain ⟨j,q,f⟩ := h
    have c := stripFactor p (M := fun _ => 1) sm a j q
    simp [monomial] at c
    apply (show monomial u a ≤ u j from c).trans
    exact f.trans (mul_le_mul (le_add_of_nonneg_right m) (le_add_of_nonneg_left
      (exp_pos t).le) dp (by positivity))
  have b : monomial u a ≤ ∏ j, (2*H*exp (V j))^(a j) := by
    refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (p j).le _) (fun j _ => ?_)
    rcases Nat.eq_zero_or_pos (a j) with e|e
    · simp [e]
    have d : 2*H*D < u j := lt_of_not_ge fun r => h ⟨j,e,r⟩
    exact pow_le_pow_left₀ (p j).le (by linarith only [child j e,d]) _
  have w : (∏ j, (2*H*exp (V j))^(a j)) = monomial (fun _ => 2*H) a*exp (charge a V) := by
    simp only [monomial,charge,Real.exp_sum,Real.exp_nat_mul,mul_pow,Finset.prod_mul_distrib]
  rw [w] at b
  exact b.trans (mul_le_mul (le_add_of_nonneg_left (by positivity))
    ((exp_le_exp.mpr price).trans (le_add_of_nonneg_right dp)) (exp_pos _).le (by positivity))

def Descent (A : I → S → ℕ) (R : S → S → Prop) (K D : ℝ) (u V : S → ℝ) :=
  ∀ i, u i ≤ exp (V i) ∨ ∃ e, u i ≤ K*(monomial u (A e)+D) ∧
    charge (A e) V ≤ V i ∧ ∀ j, 0 < A e j → R j i

theorem cascade (A : I → S → ℕ) (R : S → S → Prop) (wf : WellFounded R)
    (kp : 0 ≤ K) (i : S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (u V : S → ℝ), 0 ≤ D → (∀ j, 0 < u j) →
      (∀ j, u j ≤ 1) → Descent A R K D u V → u i ≤ C*(exp (V i)+D) := by
  classical
  induction i using wf.induction with
  | h i ih =>
    choose c cp z using fun j : {j // R j i} => ih j j.property
    let H := ∑ j, c j
    have hp : 0 ≤ H := Finset.sum_nonneg fun j _ => cp j
    let B := fun e => 2*H+monomial (fun _ => 2*H) (A e)
    have bp (e) : 0 ≤ B e := add_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => pow_nonneg (by positivity) _)
    have nn : 0 ≤ ∑ e, B e := Finset.sum_nonneg fun j _ => bp j
    refine ⟨1+K*((∑ e, B e)+1),by positivity,?_⟩
    intro d x v dp p sm g
    rcases g i with b|⟨e,f,a,r⟩
    · exact b.trans ((le_add_of_nonneg_right dp).trans (le_mul_of_one_le_left
        (by positivity) (le_add_of_nonneg_right (by positivity))))
    have l (j) (q : 0 < A e j) : x j ≤ H*(exp (v j)+d) := by
      let k : {j // R j i} := ⟨j,r j q⟩
      exact (z k _ _ _ dp p sm g).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => cp j) (Finset.mem_univ k)) (by positivity))
    have w : monomial x (A e) ≤ B e*(exp (v i)+d) := chargeProduct _ hp dp p sm l a
    have m := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => bp j) (Finset.mem_univ e))
      (show 0 ≤ exp (v i)+d by positivity)
    linarith only [f,mul_le_mul_of_nonneg_left (w.trans m) kp,
      mul_nonneg kp (exp_pos (v i)).le,exp_pos (v i),dp]

end SpatialBarrier.Network

end

/-! ### SpareProduct -/

section

namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] {x y : S → ℝ} {C D T : ℝ}

noncomputable def productFactor (a : S → ℕ) (C : ℝ) :=
  2*C+monomial (fun _ => 2*C) a

theorem productFactorPos (a : S → ℕ) (cp : 0 ≤ C) : 0 ≤ productFactor a C :=
  add_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) _)

theorem spareProduct (a : S → ℕ) (cp : 0 ≤ C) (dp : 0 ≤ D) (tp : 0 ≤ T)
    (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (spare : ∀ i, 0 < a i → monomial x a ≤ x i*T)
    (step : ∀ i, 0 < a i → x i ≤ C*(y i+D)) :
    monomial x a ≤ productFactor a C*(monomial y a+T*D) := by
  have p : 0 ≤ monomial y a := Finset.prod_nonneg fun i _ => pow_nonneg (yp i).le _
  have m : 0 ≤ monomial (fun _ => 2*C) a := Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) _
  unfold productFactor
  by_cases h : ∃ i, 0 < a i ∧ x i ≤ 2*C*D
  · obtain ⟨i,q,r⟩ := h
    have e := (spare i q).trans (mul_le_mul_of_nonneg_right r tp)
    rw [mul_assoc,mul_comm D T] at e
    exact e.trans (mul_le_mul (le_add_of_nonneg_right m) (le_add_of_nonneg_left p)
      (mul_nonneg tp dp) (by positivity))
  have b : monomial x a ≤ ∏ i, (2*C*y i)^a i := by
    refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (xp i).le _) (fun i _ => ?_)
    rcases Nat.eq_zero_or_pos (a i) with e|e
    · simp [e]
    have t : 2*C*D < x i := lt_of_not_ge fun z => h ⟨i,e,z⟩
    exact pow_le_pow_left₀ (xp i).le (by linarith only [step i e,t]) _
  simp only [mul_pow (2*C),Finset.prod_mul_distrib] at b
  exact b.trans (mul_le_mul (le_add_of_nonneg_left (show 0 ≤ 2*C by positivity))
    (le_add_of_nonneg_right (mul_nonneg tp dp)) p (by positivity))

theorem highSpare (a : S → ℕ) (xp : ∀ i, 0 < x i) (xt : ∀ i, x i ≤ T)
    (tu : T ≤ 1) (high : 2 ≤ ∑ i, a i) (i : S) (hi : 0 < a i) :
    monomial x a ≤ x i*T := by
  classical
  have eq : missingPart Finset.univ x = x := by ext; simp [missingPart]
  have v := spareFactor xp (fun j _ => (xt j).trans tu) (fun j _ => xt j) high
    (Finset.mem_univ i) hi
  rwa [eq] at v

end SpatialBarrier.Network

end

/-! ### PolicyBound -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] {K : ℝ}

theorem uniformCascade (A : I → S → ℕ) (kp : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : S → S → Prop), WellFounded R →
      ∀ (D : ℝ) (u V : S → ℝ), 0 ≤ D → (∀ j, 0 < u j) →
      (∀ j, u j ≤ 1) → Descent A R K D u V → ∀ i, u i ≤ C*(exp (V i)+D) := by
  classical
  let F := {R : S → S → Prop // WellFounded R}
  choose c cp h using fun r : F × S => cascade A r.1.val r.1.property kp r.2
  refine ⟨∑ j, c j,Finset.sum_nonneg fun j _ => cp j,?_⟩
  intro R wf D u V dp p sm a i
  let r : F × S := (⟨R,wf⟩,i)
  exact (h r _ _ _ dp p sm a).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => cp j) (Finset.mem_univ r)) (by positivity))

theorem policyBound [DecidableEq S] (A : I → S → ℕ) (kp : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : S → S → Prop) (D : ℝ) (u V L : S → ℝ),
      0 ≤ D → (∀ j, 0 < u j) → (∀ j, u j ≤ 1) →
      (∀ i, u i ≤ exp (V i) ∨ ∃ p : I → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = 1 ∧
        (∑ e, p e*charge (A e) V) = V i ∧ (∑ e, p e*charge (A e) L) < L i ∧
        ∀ e, 0 < p e → u i ≤ K*(monomial u (A e)+D) ∧
          ∀ j, 0 < A e j → R i j ∧ (ReflTransGen R j i → A e = unitCount j)) →
      ∀ i, u i ≤ C*(exp (V i)+D) := by
  obtain ⟨C,cp,h⟩ := uniformCascade A kp
  refine ⟨C,cp,?_⟩
  intro R D u V L dp p sm law
  apply h _ (betterWF R V L) D u V dp p sm
  intro i
  rcases law i with b|⟨r,rp,rm,avg,strict,step⟩
  · exact Or.inl b
  obtain ⟨e,pos,t⟩ := betterChoice r (fun a => charge (A a) V) (fun a => charge (A a) L)
    (V i) (L i) rp rm avg strict
  obtain ⟨v,k⟩ := step e pos
  refine Or.inr ⟨e,v,t.elim (fun z => z.le) (fun z => z.1.le),?_⟩
  intro j b
  refine ⟨(k j b).1,fun back => ?_⟩
  have q (y : S → ℝ) : charge (unitCount j) y = y j := by
    simp [charge,unitCount,Pi.single_apply,ite_mul]
  rw [(k j b).2 back,q,q] at t
  exact t

end SpatialBarrier.Network

end

/-! ### PhysicalPolicy -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] {s : Finset S}
    {q L M u : S → ℝ} (N : Network S I)

def projection (s : Finset S) (a : S → ℕ) (j : S) : ℕ :=
  if j ∈ s then a j else 0

theorem projectMass (s : Finset S) (u : S → ℝ) (a : S → ℕ) :
    monomial (missingPart s u) (projection s a) = monomial (missingPart s u) a := by
  unfold monomial
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ s <;> simp [projection,missingPart,h]

def Unshifted (s : Finset S) (V W : S → ℝ) (i : S) :=
  ∃ r : I → ℝ, (∀ e, 0 ≤ r e) ∧
    (∑ e, r e*(charge (projection s (N.dst e)) V-V i)) = 0 ∧
    (∑ e, r e*(charge (projection s (N.dst e)) W-W i)) < 0 ∧
    ∀ e, 0 < r e → projection s (N.src e) = unitCount i ∧
      ∀ j, 0 < projection s (N.dst e) j →
        ReflTransGen (N.Transfer s) j i → projection s (N.dst e) = unitCount j

omit [Fintype S] [Fintype I] in
theorem transferOfProjection {i j : S} {e : I}
    (src : projection s (N.src e) = unitCount i)
    (child : 0 < projection s (N.dst e) j) : N.Transfer s i j := by
  refine ⟨e,0,?_,?_⟩
  · intro k hk
    simpa [projection,hk] using! (congrFun src k).symm
  intro k hk
  by_cases h : k = j
  · subst k
    simpa [projection,hk,unitCount] using! child
  simp [unitCount,h]

theorem physicalPolicy (hq : ∀ i, 0 < q i) (lp : ∀ i, i ∉ s → 0 < L i)
    (mp : ∀ i, i ∉ s → 0 < M i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u V W : S → ℝ, (∀ i, 0 < u i) →
      (∀ i, i ∉ s → L i ≤ u i) → (∀ i, i ∉ s → u i ≤ M i) →
      (∀ i ∈ s, u i ≤ 1) →
      (∀ i, missingPart s u i ≤ exp (V i) ∨ N.Unshifted s V W i) →
      ∀ i ∈ s, u i ≤ C*(exp (V i)+N.dissipation u q) := by
  obtain ⟨K,kp,g⟩ := N.boxArrows hq lp mp
  let A := fun e => projection s (N.dst e)
  obtain ⟨C,cp,h⟩ := policyBound A kp
  refine ⟨C,cp,?_⟩
  intro v V W p l m t law i hi
  have vp (j) : 0 < missingPart s v j := by
    by_cases r : j ∈ s <;> simp [missingPart,r,p j]
  have sm (j) : missingPart s v j ≤ 1 := by
    by_cases r : j ∈ s
    · simpa [missingPart,r] using! t j r
    simp [missingPart,r]
  have z := h (N.Transfer s) _ _ V W (N.entropyPositive hq p) vp sm
  rw [← show missingPart s v i = v i by simp [missingPart,hi]]
  refine z ?_ i
  intro j
  rcases law j with b|⟨r,rp,avg,dec,edge⟩
  · exact Or.inl b
  let B := ∑ e, r e
  have bp : 0 < B := by
    by_contra! e
    have f (a) : r a = 0 := le_antisymm
      ((Finset.single_le_sum (fun k _ => rp k) (Finset.mem_univ a)).trans e) (rp a)
    simp [f] at dec
  refine Or.inr ⟨fun e => r e/B,fun e => div_nonneg (rp e) bp.le,?_,?_,?_,?_⟩
  · rw [← Finset.sum_div]
    exact div_self bp.ne'
  · simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,div_eq_iff bp.ne']
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at avg
    rw [mul_comm]
    exact sub_eq_zero.mp avg
  · simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,div_lt_iff₀ bp,mul_comm (W j)]
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at dec
    exact sub_neg.mp dec
  intro e f
  obtain ⟨src,child⟩ := edge e (by simpa [div_mul_cancel₀ _ bp.ne'] using! (mul_pos f bp))
  refine ⟨?_,fun k a => ⟨N.transferOfProjection src a,child k a⟩⟩
  have b := g v p l m e
  rw [← projectMass s v (N.src e),src] at b
  have eq : monomial (missingPart s v) (unitCount j) = missingPart s v j := by
    simp [monomial,unitCount,Pi.single_apply,apply_ite]
  rw [eq] at b
  unfold A
  rw [projectMass]
  exact b

end SpatialBarrier.Network

end
