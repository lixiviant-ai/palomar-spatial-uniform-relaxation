module

/- Adapted from spatial-global-attractor, Spatial/Part01.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier. Imports are
   local to this package and the domain estimates are supplied separately. -/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-! ### DonorBudget -/

section

namespace SpatialBarrier

/-- A supporting slope evaluated at any lower threshold bounds the
amount available for restoring a production price above that threshold. -/
theorem priceReserve (x q f g p w : ℝ)
    (hx : g ≤ f + p * (q - x)) (hq : q * w ≤ g) :
    q * (w - p) ≤ f - p * x := by
  linarith

/-- The two payments in the singleton comparison. Columns are sources.
The variables F and p give values and supporting slopes of a common
concave primitive at the ratios r. No differentiability is needed. -/
theorem donorBudget {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (L r weight T H F p : ι → ℝ)
    (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hL : ∀ i, 0 ≤ L i) (hw : ∀ i, 0 ≤ weight i)
    (hrow : ∀ i, ∑ j, A i j * L j = - H i)
    (hcol : ∀ j, ∑ i, weight i * A i j = - T j)
    (hs : ∀ i j, F j ≤ F i + p i * (r j - r i)) :
    (∑ i, weight i * H i * (F i - p i * r i)) ≤
      (∑ i, weight i * p i * ∑ j, A i j * (L j * r j)) +
      ∑ j, T j * L j * F j := by
  have localBound (i j : ι) :
      weight i * A i j * (L j * F j) -
        weight i * (F i - p i * r i) * (A i j * L j) ≤
      weight i * p i * (A i j * (L j * r j)) := by
    by_cases h : i = j
    · subst j
      apply le_of_eq
      ring
    · have hn := mul_le_mul_of_nonneg_left (hs i j)
        (mul_nonneg (mul_nonneg (hw i) (hA i j h)) (hL j))
      linarith only [hn]
  have rows (i : ι) :
      (∑ j, weight i * A i j * (L j * F j)) +
        weight i * H i * (F i - p i * r i) ≤
      weight i * p i * ∑ j, A i j * (L j * r j) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => localBound i j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, ← Finset.mul_sum] at h
    linarith only [h]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rows i)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at total
  have cols (j : ι) :
      (∑ i, weight i * A i j * (L j * F j)) = -(T j * L j * F j) := by
    rw [← Finset.sum_mul, hcol]
    ring
  simp only [cols, Finset.sum_neg_distrib] at total
  linarith only [total]

end SpatialBarrier

end

/-! ### PriceSupport -/

section

open MeasureTheory Set Filter

namespace SpatialBarrier

noncomputable def pricePrimitive (w : ℝ → ℝ) (x : ℝ) := ∫ z in (0 : ℝ)..x, w z

/-- The supporting line remains valid at either side of a threshold jump. -/
theorem priceSupport (w : ℝ → ℝ) (hw : Antitone w) (x y : ℝ) :
    pricePrimitive w y ≤ pricePrimitive w x + w x * (y-x) := by
  unfold pricePrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable (a := 0) (b := x)) (hw.intervalIntegrable (b := y))]
  refine add_le_add le_rfl ?_
  rcases le_total x y with h|h
  · have a := intervalIntegral.integral_mono_on h (hw.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (c := w x)) (fun z hz => hw hz.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using a
  · have a := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (μ := volume) (c := w x)) hw.intervalIntegrable
      (fun z hz => hw hz.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at a
    rw [intervalIntegral.integral_symm]
    linarith

theorem reservePositivePart (w : ℝ → ℝ) (hw : Antitone w) (x q : ℝ) :
    q * max (w q - w x) 0 ≤ pricePrimitive w x - w x * x := by
  have h (p : ℝ) : p * w p ≤ pricePrimitive w p := by
    have a := priceSupport w hw p 0
    rw [show pricePrimitive w 0 = 0 by simp [pricePrimitive]] at a
    linarith
  rcases le_total (w q - w x) 0 with hq|hq
  · rw [max_eq_right hq, mul_zero]
    linarith [h x]
  · rw [max_eq_left hq]
    exact priceReserve x q _ _ _ _ (priceSupport w hw x q) (h q)

/-- The upper cutoff and positive-part lower switch preserve order
for the common expected slope. The law may have arbitrary dependence. -/
theorem donorPriceOrder {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (g : ℝ → Y → ℝ) (hi : ∀ v, Integrable (g v) ν)
    (dec : ∀ y, Antitone (fun v => g v y)) (pos : ∀ v y, 0 ≤ g v y)
    (d B scale W : ℝ) (hs : 0 ≤ scale) (hw : 0 ≤ W) :
    Antitone (fun r => if r ≤ B then
      W * ∫ y, g (max (r-d) 0 / scale) y ∂ν else 0) := by
  intro r s hrs
  dsimp only
  by_cases h : s ≤ B
  · rw [ite_eq_left h, ite_eq_left (hrs.trans h)]
    refine mul_le_mul_of_nonneg_left (integral_mono (hi _) (hi _) fun y => dec y ?_) hw
    exact div_le_div_of_nonneg_right (max_le_max (sub_le_sub hrs le_rfl) le_rfl) hs
  · rw [ite_eq_right h]
    split
    · exact mul_nonneg hw (integral_nonneg (pos _))
    · exact le_rfl

end SpatialBarrier

end

/-! ### SwitchPlus -/

section

open Real MeasureTheory
open scoped ContDiff

namespace SpatialBarrier

noncomputable def switchPlus (x : ℝ) := ∫ t in (0:ℝ)..x, smoothTransition t

theorem switchDeriv (x : ℝ) : HasDerivAt switchPlus (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right (smoothTransition.continuous.intervalIntegrable _ _)
    smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuousAt

theorem switchSmooth : ContDiff ℝ ∞ switchPlus := by
  have e : deriv switchPlus = smoothTransition := funext fun x => (switchDeriv x).deriv
  rw [contDiff_infty_iff_deriv, e]
  exact ⟨fun x => (switchDeriv x).differentiableAt,smoothTransition.contDiff⟩

theorem switchSupport (x y : ℝ) :
    switchPlus x + smoothTransition x * (y-x) ≤ switchPlus y := by
  have anti : Antitone (fun t => -smoothTransition t) := fun _ _ h =>
    neg_le_neg (smoothTransition.monotone h)
  have h := priceSupport _ anti x y
  simp only [pricePrimitive,intervalIntegral.integral_neg] at h
  unfold switchPlus
  linarith

theorem switchLeft {x : ℝ} (h : x ≤ 0) : switchPlus x = 0 := by
  have a := switchSupport x 0
  have b := switchSupport 0 x
  have e : switchPlus 0 = 0 := by simp [switchPlus]
  rw [smoothTransition.zero_of_nonpos h] at a
  rw [smoothTransition.zero] at b
  linarith

theorem switchRight {x : ℝ} (h : 1 ≤ x) : switchPlus x = x - 1 + switchPlus 1 := by
  have a := switchSupport x 1
  have b := switchSupport 1 x
  rw [smoothTransition.one_of_one_le h] at a
  rw [smoothTransition.one] at b
  linarith

theorem switchMass : 0 ≤ switchPlus 1 ∧ switchPlus 1 ≤ 1 := by
  have a := switchSupport 0 1
  have b := switchSupport 1 0
  rw [smoothTransition.zero, switchLeft le_rfl] at a
  rw [smoothTransition.one, switchLeft le_rfl] at b
  constructor <;> linarith

end SpatialBarrier

end

/-! ### LinkageError -/

section

open Real

namespace SpatialBarrier

noncomputable def directedCost (a b : ℝ) := a * log (a/b) - a + b

theorem rootEntropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (√a - √b)^2 ≤ directedCost a b := by
  have h := log_le_sub_one_of_pos (show 0 < √b / √a by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hb.le, log_sqrt ha.le] at h
  have r : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    nlinarith only [congrArg (fun v => v * √b) (sq_sqrt ha.le)]
  have k := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a _ 1, r] at k
  unfold directedCost
  rw [log_div ha.ne' hb.ne', sub_sq, sq_sqrt ha.le, sq_sqrt hb.le]
  linarith

theorem activityError {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (ma : a ≤ M) (mb : b ≤ M) :
    (a-b)^2 ≤ 4*M*directedCost a b := by
  have e := rootEntropy ha hb
  have f : (√a+√b)^2 ≤ 4*M := by
    nlinarith [sq_nonneg (√a-√b), sq_sqrt ha.le, sq_sqrt hb.le]
  have eq : a-b = (√a+√b)*(√a-√b) := by
    nlinarith [sq_sqrt ha.le, sq_sqrt hb.le]
  rw [eq, mul_pow]
  exact mul_le_mul f e (sq_nonneg _) (by linarith)

variable {I V : Type*} [Fintype I]

/-- A balanced flux rewrites the drift as an edge difference paired
with the target alone. No path constants are needed. -/
theorem linkageError (s t : I → V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (bal : ∀ f : V → ℝ, ∑ i, w i * f (s i) = ∑ i, w i * f (t i))
    (a y : V → ℝ) (M : ℝ) (hs : ∀ i, 0 < a (s i)) (ht : ∀ i, 0 < a (t i))
    (ms : ∀ i, a (s i) ≤ M) (mt : ∀ i, a (t i) ≤ M) :
    (∑ i, w i * a (s i) * (y (t i) - y (s i)))^2 ≤
      (∑ i, w i * (y (t i))^2) * (4*M * ∑ i, w i * directedCost (a (s i)) (a (t i))) := by
  let X := fun i => √(w i) * y (t i)
  let Z := fun i => √(w i) * (a (s i) - a (t i))
  have eq : ∑ i, w i * a (s i) * (y (t i) - y (s i)) = ∑ i, X i * Z i := by
    have e (i : I) : X i * Z i = w i * a (s i) * y (t i) - w i * (a (t i)*y (t i)) := by
      unfold X Z
      rw [mul_mul_mul_comm, mul_self_sqrt (hw i)]
      ring
    simp_rw [e, mul_sub, Finset.sum_sub_distrib]
    have k := bal (fun v => a v * y v)
    simp only [← mul_assoc] at k ⊢
    rw [k]
  have xeq : (∑ i, X i ^ 2) = ∑ i, w i * (y (t i))^2 :=
    Finset.sum_congr rfl fun i _ => by unfold X; rw [mul_pow, sq_sqrt (hw i)]
  have ze : (∑ i, Z i ^ 2) ≤ 4*M * ∑ i, w i * directedCost (a (s i)) (a (t i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Z
    rw [mul_pow, sq_sqrt (hw i), mul_left_comm (4*M)]
    exact mul_le_mul_of_nonneg_left (activityError (hs i) (ht i) (ms i) (mt i)) (hw i)
  rw [eq, ← xeq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X Z).trans
    (mul_le_mul_of_nonneg_left ze (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end SpatialBarrier

end

/-! ### EdgeLog -/

section

open Real
namespace SpatialBarrier

variable {a b x y C L D : ℝ}

theorem edgeLog (ap : 0 < a) (bp : 0 < b) (xp : 0 < x) (yp : 0 < y)
    (cp : 0 ≤ C) (src : x ≤ C*a) (dst : b ≤ C*y) :
    x*|log x-log y| ≤ C*(directedCost a b+C*x)+y := by
  have d := (sq_nonneg _).trans (rootEntropy ap bp)
  rcases le_total (log x) (log y) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have j := log_le_sub_one_of_pos (div_pos yp xp)
    rw [log_div yp.ne' xp.ne'] at j
    have w := mul_le_mul_of_nonneg_left j xp.le
    rw [mul_sub x _ 1,mul_div_cancel₀ _ xp.ne'] at w
    linarith only [w,xp,show 0 ≤ C*(directedCost a b+C*x) by positivity]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have j := log_le_sub_one_of_pos (div_pos (mul_pos bp xp) (mul_pos ap yp))
  rw [log_div (by positivity) (by positivity), log_mul bp.ne' xp.ne',
    log_mul ap.ne' yp.ne'] at j
  have w := mul_le_mul_of_nonneg_left j ap.le
  rw [mul_sub a _ 1,← mul_div_assoc, mul_div_mul_left _ _ ap.ne'] at w
  have t : b*x/y ≤ C*x := (div_le_iff₀ yp).mpr (by
    linarith only [mul_le_mul_of_nonneg_right dst xp.le])
  have k : a*(log x-log y) ≤ directedCost a b+C*x := by
    unfold directedCost
    rw [log_div ap.ne' bp.ne']
    linarith only [w,t,bp]
  exact (mul_le_mul_of_nonneg_right src (sub_nonneg.mpr h)).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left k cp).trans (le_add_of_nonneg_right yp.le))

theorem edgeReplacement (ap : 0 < a) (bp : 0 < b) (xp : 0 < x) (yp : 0 < y)
    (cp : 0 ≤ C) (src : x ≤ C*a) (dst : b ≤ C*y) (dp : 0 ≤ D)
    (cost : directedCost a b ≤ C*D) (lp : 0 ≤ L) (P : ℝ → ℝ)
    (lip : |P y-P x| ≤ L*|log x-log y|)
    (act : P y ≠ P x → x+y ≤ C*D) :
    x*|P y-P x| ≤ L*(C*(C+C*C)+C)*D := by
  by_cases e : P y = P x
  · rw [e,sub_self,abs_zero,mul_zero]
    positivity
  have z := act e
  have m := edgeLog ap bp xp yp cp src dst
  have u : x*|log x-log y| ≤ (C*(C+C*C)+C)*D := by
    linarith only [m,mul_le_mul_of_nonneg_left cost cp,
      mul_le_mul_of_nonneg_left (show x ≤ C*D by linarith) (sq_nonneg C),z,xp]
  linarith only [mul_le_mul_of_nonneg_left lip xp.le,mul_le_mul_of_nonneg_left u lp]

end SpatialBarrier

end

/-! ### CorrectionFee -/

section

open Real
namespace SpatialBarrier.Correction

variable {G : Type*} [Fintype G] {X w : G → ℝ} {x y T : ℝ}

theorem rampUpper (x y : ℝ) :
    switchPlus x - switchPlus y ≤ max (x-y) 0 := by
  have a := switchSupport x y
  rcases le_total x y with h|h
  · linarith only [a,mul_nonneg (smoothTransition.nonneg x) (sub_nonneg.mpr h),
      le_max_right (x-y) 0]
  linarith only [a,mul_le_mul_of_nonneg_right (smoothTransition.le_one x) (sub_nonneg.mpr h),
    le_max_left (x-y) 0]

theorem rampLip (x y : ℝ) :
    |switchPlus x - switchPlus y| ≤ |x-y| := by
  refine abs_sub_le_iff.mpr ⟨(rampUpper x y).trans (max_le (le_abs_self _) (abs_nonneg _)),?_⟩
  exact (rampUpper y x).trans (max_le (by linarith only [neg_le_abs (x-y)]) (abs_nonneg _))

theorem rampRange (x : ℝ) :
    0 ≤ switchPlus x ∧ x-1 ≤ switchPlus x ∧ switchPlus x ≤ max x 0 := by
  have h := switchSupport 0 x
  have k := rampUpper x 0
  rw [switchLeft le_rfl,smoothTransition.zero_of_nonpos le_rfl,zero_mul,add_zero] at h
  rw [switchLeft le_rfl,sub_zero,sub_zero] at k
  refine ⟨h,?_,k⟩
  rcases le_total 1 x with e|e
  · rw [switchRight e]
    exact le_add_of_nonneg_right switchMass.1
  linarith

theorem logShift (xp : 0 < x) (yp : 0 < y) {a : ℝ} (p : 0 ≤ a) :
    |log (a+x)-log (a+y)| ≤ |log x-log y| := by
  have m (u v : ℝ) (up : 0 < u) (uv : u ≤ v) :
      |log (a+u)-log (a+v)| ≤ |log u-log v| := by
    have vp := up.trans_le uv
    have q : 0 < a+u := by positivity
    rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log q (add_le_add_right uv a))),
      abs_of_nonpos (sub_nonpos.mpr (log_le_log up uv)),neg_sub,neg_sub,
      ← log_div (by positivity) q.ne',← log_div vp.ne' up.ne']
    exact log_le_log (by positivity) ((div_le_div_iff₀ q up).mpr (by
      linarith only [mul_le_mul_of_nonneg_left uv p]))
  rcases le_total x y with h|h
  · exact m x y xp h
  rw [abs_sub_comm,abs_sub_comm (log x)]
  exact m y x yp h

noncomputable def score (X w : G → ℝ) (T v : ℝ) :=
  log v - (∑ g, w g*log (X g+v)) - T

noncomputable def fee (X w : G → ℝ) (T v : ℝ) := switchPlus (score X w T v)

theorem feeLip (xp : 0 < x) (yp : 0 < y) (p : ∀ i, 0 ≤ X i) (q : ∀ i, 0 ≤ w i) :
    |fee X w T x-fee X w T y| ≤ (1+∑ i, w i)*|log x-log y| := by
  apply (rampLip _ _).trans
  unfold score
  rw [sub_sub_sub_cancel_right,sub_sub_sub_comm,← Finset.sum_sub_distrib,add_mul,one_mul,
    Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)))
  rw [← mul_sub,abs_mul,abs_of_nonneg (q i)]
  exact mul_le_mul_of_nonneg_left (logShift xp yp (p i)) (q i)

end SpatialBarrier.Correction

end

/-! ### FiniteSwitches -/

section

open Set

namespace SpatialBarrier

/-- Each threshold lies strictly between its two nominal values
and strictly inside both validity neighborhoods. -/
def SwitchLink (r : ℝ → ℝ) (a b t : ℝ) : Prop :=
  a < t ∧ t < b ∧ t < a + r a ∧ b - r b < t

def Reached (r : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ (m : ℕ) (c θ : ℕ → ℝ), c 0 = 0 ∧ c m = b ∧
    ∀ j < m, SwitchLink r (c j) (c (j+1)) (θ j)

theorem extendChain {r : ℝ → ℝ} {a b : ℝ} (h : Reached r a) (lt : a < b)
    (pa : 0 < r a) (pb : 0 < r b) (overlap : b - r b < a + r a) :
    Reached r b := by
  obtain ⟨m,c,θ,z,last,good⟩ := h
  have sep : max a (b-r b) < min b (a+r a) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    exact ⟨⟨lt,by linarith⟩,by linarith,overlap⟩
  obtain ⟨t,l,u⟩ := exists_between sep
  obtain ⟨l1,l2⟩ := max_lt_iff.mp l
  obtain ⟨u1,u2⟩ := lt_min_iff.mp u
  refine ⟨m+1,fun j => if j ≤ m then c j else b,fun j => if j < m then θ j else t,
    by simp [z],by simp,?_⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with a'|rfl
  · simp only [ite_eq_left a'.le,ite_eq_left (show j+1 ≤ m from a'),ite_eq_left a']
    exact good j a'
  · simp only [le_refl,ite_true,Nat.not_succ_le_self,ite_false,lt_self_iff_false,last]
    exact ⟨l1,u1,u2,l2⟩

/-- No continuity or a uniform positive lower bound on r is needed. -/
theorem finiteSwitches (r : ℝ → ℝ) (p : ∀ x ∈ Icc (0:ℝ) 1, 0 < r x) :
    ∃ (m : ℕ) (c θ : ℕ → ℝ), 0 < m ∧ c 0 = 0 ∧ c m = 1 ∧
      ∀ j < m, SwitchLink r (c j) (c (j+1)) (θ j) := by
  let S := {b | b ∈ Icc (0:ℝ) 1 ∧ Reached r b}
  have z : 0 ∈ S := ⟨⟨le_rfl,zero_le_one⟩,0,fun _ => 0,fun _ => 0,rfl,rfl,by simp⟩
  have bd : BddAbove S := ⟨1,fun _ h => h.1.2⟩
  let a := sSup S
  have az : 0 ≤ a := le_csSup bd z
  have au : a ≤ 1 := csSup_le ⟨0,z⟩ fun _ h => h.1.2
  have pa := p a ⟨az,au⟩
  have reach : Reached r a := by
    obtain ⟨b,hb,l⟩ := exists_lt_of_lt_csSup (s := S) ⟨0,z⟩
      (show a - r a < a by linarith)
    rcases lt_or_eq_of_le (show b ≤ a from le_csSup bd hb) with lt|eq
    · exact extendChain hb.2 lt (p _ hb.1) pa (by linarith [p _ hb.1])
    exact eq ▸ hb.2
  have eq : a = 1 := by
    by_contra ne
    have gap : a < min 1 (a+r a) := lt_min (lt_of_le_of_ne au ne) (by linarith)
    obtain ⟨b,l,u⟩ := exists_between gap
    obtain ⟨u1,u2⟩ := lt_min_iff.mp u
    have ib : b ∈ Icc (0:ℝ) 1 := ⟨az.trans l.le,u1.le⟩
    have hb : b ∈ S := ⟨ib,extendChain reach l pa (p b ib) (by linarith [p b ib])⟩
    exact l.not_ge (le_csSup bd hb)
  rw [eq] at reach
  obtain ⟨m,c,θ,h0,h1,g⟩ := reach
  refine ⟨m,c,θ,Nat.pos_of_ne_zero ?_,h0,h1,g⟩
  rintro rfl
  exact zero_ne_one (h0.symm.trans h1)

end SpatialBarrier

end

/-! ### PeriodChain -/

section

namespace SpatialBarrier

noncomputable def periodLift (m : ℕ) (c : ℕ → ℝ) (k : ℕ) :=
  (k / m : ℕ) + c (k % m)

theorem periodNext {m : ℕ} (p : 0 < m) (c : ℕ → ℝ) (z : c 0 = 0) (o : c m = 1) (k : ℕ) :
    periodLift m c (k+1) = (k / m : ℕ) + c (k % m + 1) := by
  have r := Nat.mod_lt k p
  have e := Nat.mod_add_div k m
  unfold periodLift
  rcases lt_or_eq_of_le (show k%m+1 ≤ m from r) with l|l
  · have eq : k+1 = k%m+1 + m*(k/m) := by omega
    conv_lhs => rw [eq,Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt l,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  · have eq : k+1 = m + m*(k/m) := by omega
    conv_lhs => rw [eq,Nat.add_mul_div_left _ _ p, Nat.div_self p,Nat.add_mul_mod_self_left,
      Nat.mod_self,z]
    rw [l,o,Nat.cast_add,Nat.cast_one,add_zero,add_comm]

structure PeriodChain (r : ℝ → ℝ) (m : ℕ) (c θ : ℕ → ℝ) : Prop where
  pos : 0 < m
  start : c 0 = 0
  stop : c m = 1
  link : ∀ j < m, SwitchLink r (c j) (c (j+1)) (θ j)

namespace PeriodChain

variable {r : ℝ → ℝ} {m : ℕ} {c θ : ℕ → ℝ} (h : PeriodChain r m c θ)

include h

theorem ordered (i j : ℕ) (le : i ≤ j) (jm : j ≤ m) : c i ≤ c j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have a := h.link j jm
    exact (ih (Nat.le_of_succ_le jm)).trans (a.1.trans a.2.1).le

theorem cell (k : ℕ) : c (k%m) ∈ Set.Ico (0:ℝ) 1 := by
  have r := Nat.mod_lt k h.pos
  have a := h.link _ r
  exact ⟨h.start.symm.trans_le (h.ordered 0 _ (Nat.zero_le _) r.le),
    (a.1.trans a.2.1).trans_le ((h.ordered _ m r le_rfl).trans_eq h.stop)⟩

theorem periodic (join : r 1 = r 0) (k : ℕ) :
    SwitchLink (fun y => r (Int.fract y)) (periodLift m c k) (periodLift m c (k+1))
      (periodLift m θ k) := by
  have a := h.link _ (Nat.mod_lt k h.pos)
  obtain ⟨a1,a2,a3,a4⟩ := a
  have frac (n : ℕ) : Int.fract (periodLift m c n) = c (n%m) := by
    unfold periodLift
    rw [add_comm,Int.fract_add_natCast,Int.fract_eq_self.mpr (h.cell n)]
  have e : r (Int.fract (periodLift m c (k+1))) = r (c (k%m+1)) := by
    rw [periodNext h.pos c h.start h.stop,add_comm,Int.fract_add_natCast]
    have r1 := Nat.mod_lt k h.pos
    rcases lt_or_eq_of_le (show k%m+1 ≤ m from r1) with l|l
    · have a : 0 ≤ c (k%m+1) := h.start.symm.trans_le (h.ordered _ _ (Nat.zero_le _) l.le)
      have b := h.link _ l
      have u := (b.1.trans b.2.1).trans_le ((h.ordered _ _ l le_rfl).trans_eq h.stop)
      rw [Int.fract_eq_self.mpr ⟨a,u⟩]
    · rw [l,h.stop,Int.fract_one,join]
  dsimp only [SwitchLink]
  rw [e,frac k,periodNext h.pos c h.start h.stop]
  unfold periodLift
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end PeriodChain
end SpatialBarrier

end

/-! ### SwitchGrid -/

section

namespace SpatialBarrier

structure SwitchGrid (c θ : ℕ → ℝ) (r : ℝ → ℝ) (η : ℝ) : Prop where
  start : c 0 = 0
  pos : 0 < η
  gap : ∀ j, c j + η ≤ θ j ∧ θ j + η ≤ c (j+1) ∧ c (j+1) ≤ c j + 1
  band : ∀ j, θ j + η ≤ c j + r (Int.fract (c j)) ∧
    c (j+1) - r (Int.fract (c (j+1))) + η ≤ θ j

theorem PeriodChain.spacing {r : ℝ → ℝ} {m : ℕ} {c θ : ℕ → ℝ}
    (h : PeriodChain (fun x => r (Int.fract x)) m c θ) :
    ∃ η, SwitchGrid (periodLift m c) (periodLift m θ) r η := by
  let f := fun j => min (min (θ j - c j) (c (j+1) - θ j))
    (min (c j + r (Int.fract (c j)) - θ j) (θ j - c (j+1) + r (Int.fract (c (j+1)))))
  obtain ⟨i,hi,lo⟩ := Finset.exists_min_image (Finset.range m) f
    ⟨0,Finset.mem_range.mpr h.pos⟩
  have p : 0 < f i := by
    obtain ⟨a,b,d,e⟩ := h.link i (Finset.mem_range.mp hi)
    dsimp only at d e
    exact lt_min (lt_min (sub_pos.mpr a) (sub_pos.mpr b))
      (lt_min (sub_pos.mpr d) (by linarith))
  refine ⟨f i,by simp [periodLift,h.start],p,?_,?_⟩
  · intro k
    have v := Nat.mod_lt k h.pos
    obtain ⟨a,b⟩ := le_min_iff.mp (le_min_iff.mp (lo _ (Finset.mem_range.mpr v))).1
    have e := (h.ordered (k%m+1) m v le_rfl).trans_eq h.stop
    have z := (h.cell k).1
    rw [periodNext h.pos c h.start h.stop]
    unfold periodLift
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro k
    obtain ⟨a,b⟩ := le_min_iff.mp (le_min_iff.mp
      (lo _ (Finset.mem_range.mpr (Nat.mod_lt k h.pos)))).2
    rw [periodNext h.pos c h.start h.stop]
    unfold periodLift
    rw [add_comm ((k/m : ℕ) : ℝ) (c (k%m)), Int.fract_add_natCast,
      add_comm ((k/m : ℕ) : ℝ) (c (k%m+1)),Int.fract_add_natCast]
    exact ⟨by linarith,by linarith⟩

theorem periodicGrid (r : ℝ → ℝ) (p : ∀ y, 0 < r y) :
    ∃ (m : ℕ) (c θ : ℕ → ℝ) (η : ℝ), 0 < m ∧
      SwitchGrid (periodLift m c) (periodLift m θ) r η ∧
      ∀ k, Int.fract (periodLift m c k) = c (k%m) := by
  obtain ⟨m,c,θ,h,z,o,links⟩ := finiteSwitches (fun y => r (Int.fract y)) (fun _ _ => p _)
  have a : PeriodChain (fun y => r (Int.fract y)) m c θ := ⟨h,z,o,links⟩
  obtain ⟨η,g⟩ := a.spacing
  refine ⟨m,c,θ,η,h,g,?_⟩
  intro k
  unfold periodLift
  rw [add_comm,Int.fract_add_natCast,Int.fract_eq_self.mpr (a.cell k)]

end SpatialBarrier

end

/-! ### NodeBlend -/

section

open Real

namespace SpatialBarrier

noncomputable def switchArg (a b E F : ℝ) := (a-b)/(E-F)+2

noncomputable def nodeBlend (a b E F : ℝ) :=
  a + (1 + switchPlus 1)*E - (E-F)*switchPlus (switchArg a b E F)

private theorem switchScale {E F : ℝ} (h : F < E) (a b : ℝ) :
    (E-F) * switchArg a b E F = a-b+(E-F)*2 := by
  unfold switchArg
  rw [mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]

theorem blendLeft {a b E F : ℝ} (h : F < E) (l : a + 2*E ≤ b + 2*F) :
    nodeBlend a b E F = a + (1+switchPlus 1)*E := by
  have s : switchArg a b E F ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr h)
    rw [switchScale h]
    linarith
  rw [nodeBlend,switchLeft s,mul_zero,sub_zero]

theorem blendRight {a b E F : ℝ} (h : F < E) (l : b+F ≤ a+E) :
    nodeBlend a b E F = b + (1+switchPlus 1)*F := by
  have s : 1 ≤ switchArg a b E F := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    rw [switchScale h]
    linarith
  rw [nodeBlend,switchRight s,mul_add (E-F),mul_sub (E-F),switchScale h]
  ring

theorem blendBounds (a b : ℝ) {E F : ℝ} (h : F < E) (p : 0 ≤ F) :
    min (a+E) (b+F) ≤ nodeBlend a b E F ∧
      nodeBlend a b E F ≤ min (a+2*E) (b+2*F) := by
  have ep := p.trans h.le
  have d := sub_pos.mpr h
  have k := switchScale h a b
  obtain ⟨u,v⟩ := switchMass
  constructor
  · rcases le_total (b+F) (a+E) with l|l
    · rw [blendRight h l,min_eq_right l]
      linarith [mul_nonneg u p]
    have s : switchArg a b E F ≤ 1 := by
      apply le_of_mul_le_mul_left _ d
      linarith
    have r := switchSupport (switchArg a b E F) 1
    have le : switchPlus (switchArg a b E F) ≤ switchPlus 1 :=
      (le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr s))).trans r
    rw [min_eq_left l,nodeBlend]
    linarith only [mul_le_mul_of_nonneg_left le d.le,mul_nonneg u p]
  · have l := switchSupport 0 (switchArg a b E F)
    have r := switchSupport 1 (switchArg a b E F)
    rw [switchLeft le_rfl,smoothTransition.zero,zero_mul,add_zero] at l
    rw [smoothTransition.one,one_mul] at r
    unfold nodeBlend
    apply le_min
    · linarith only [mul_nonneg d.le l,mul_le_mul_of_nonneg_right v ep]
    · linarith only [mul_le_mul_of_nonneg_left r d.le,k,mul_le_mul_of_nonneg_right v p]

theorem blendSupport (a b x y : ℝ) {E F : ℝ} (h : F < E) :
    nodeBlend x y E F ≤ nodeBlend a b E F +
      (1-smoothTransition (switchArg a b E F))*(x-a) +
      smoothTransition (switchArg a b E F)*(y-b) := by
  have k := mul_le_mul_of_nonneg_left
    (switchSupport (switchArg a b E F) (switchArg x y E F)) (sub_pos.mpr h).le
  rw [mul_add, mul_left_comm (E-F) (smoothTransition _),mul_sub,switchScale h,switchScale h] at k
  unfold nodeBlend
  linarith only [k]

end SpatialBarrier

end

/-! ### NodeLocalization -/

section

namespace SpatialBarrier

/-- A single scalar λ in [1,2] perturbs every intercept in a node. -/
noncomputable def nodeCost (c E R : ℕ → ℝ) (Y t : ℝ) (k : ℕ) :=
  c k * Y + R k + t * E k

theorem adjacentBounds (c E R : ℕ → ℝ) (Y t : ℝ) (k : ℕ)
    (ht : 1 ≤ t) (tu : t ≤ 2)
    (en : ∀ j, 0 ≤ E j) (small : E (k+1) ≤ E k/4)
    (rn : ∀ j, 0 ≤ R j) (ru : ∀ j, R j ≤ E j/4) :
    (c (k+1)-c k)*Y - 9*E k/4 ≤ nodeCost c E R Y t (k+1) - nodeCost c E R Y t k ∧
    nodeCost c E R Y t (k+1) - nodeCost c E R Y t k ≤ (c (k+1)-c k)*Y - E k/2 := by
  have h : 0 ≤ E k - E (k+1) := by linarith [en k]
  unfold nodeCost
  constructor
  · linarith only [mul_le_mul_of_nonneg_right tu h, rn (k+1), ru k, en (k+1)]
  · linarith only [mul_le_mul_of_nonneg_right ht h, rn k, ru (k+1), small, en k]

/-- A common pair of competitors works for every perturbation. -/
theorem nodeLocalization (c E R : ℕ → ℝ) (Y : ℝ)
    (ep : ∀ j, 0 < E j) (small : ∀ j, E (j+1) ≤ E j/4)
    (rn : ∀ j, 0 ≤ R j) (ru : ∀ j, R j ≤ E j/4)
    (start : ∃ j, E j/2 ≤ (c (j+1)-c j)*Y)
    (separated : ∀ j, E j/2 ≤ (c (j+1)-c j)*Y →
      9*E (j+1)/4 < (c (j+2)-c (j+1))*Y) :
    ∃ k, E k/2 ≤ (c (k+1)-c k)*Y ∧
      ∀ t, 1 ≤ t → t ≤ 2 → ∀ j,
        min (nodeCost c E R Y t k) (nodeCost c E R Y t (k+1)) ≤ nodeCost c E R Y t j ∧
        (j < k ∨ k+1 < j →
          min (nodeCost c E R Y t k) (nodeCost c E R Y t (k+1)) < nodeCost c E R Y t j) := by
  classical
  let k := Nat.find start
  have hit : E k/2 ≤ (c (k+1)-c k)*Y := Nat.find_spec start
  refine ⟨k,hit,?_⟩
  intro t ht tu
  let f := nodeCost c E R Y t
  have bd (j : ℕ) := adjacentBounds c E R Y t j ht tu (fun a => (ep a).le) (small j) rn ru
  have down (j : ℕ) (hj : j < k) : f (j+1) < f j := by
    have l : (c (j+1)-c j)*Y < E j/2 := lt_of_not_ge (Nat.find_min start hj)
    exact sub_neg.mp ((bd j).2.trans_lt (sub_neg.mpr l))
  have high (j : ℕ) (hj : k+1 ≤ j) : 9*E j/4 < (c (j+1)-c j)*Y := by
    induction j, hj using Nat.le_induction with
    | base => exact separated k hit
    | succ j _ ih => exact separated j (by linarith only [ih,ep j])
  have up (j : ℕ) (hj : k+1 ≤ j) : f j < f (j+1) :=
    sub_pos.mp ((sub_pos.mpr (high j hj)).trans_le (bd j).1)
  have left (j : ℕ) (hj : j < k) : f k < f j := by
    suffices ∀ a, j < a → a ≤ k → f a < f j from this k hj le_rfl
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact fun _ => down j hj
    | succ a _ ih => exact fun h => (down a h).trans (ih (Nat.le_of_succ_le h))
  have right (j : ℕ) (hj : k+1 < j) : f (k+1) < f j := by
    induction j, hj using Nat.le_induction with
    | base => exact up _ le_rfl
    | succ j h ih => exact ih.trans (up j (Nat.le_of_succ_le h))
  intro j
  have strict (h : j < k ∨ k+1 < j) : min (f k) (f (k+1)) < f j := by
    rcases h with h|h
    · exact (min_le_left _ _).trans_lt (left j h)
    exact (min_le_right _ _).trans_lt (right j h)
  refine ⟨?_, strict⟩
  by_cases h : j < k ∨ k+1 < j
  · exact (strict h).le
  rcases (show j = k ∨ j = k+1 by omega) with rfl|rfl
  · exact min_le_left _ _
  exact min_le_right _ _

end SpatialBarrier

end

/-! ### NodeEnvelope -/

section

namespace SpatialBarrier

theorem blendCeilings (a b : ℝ) {E F : ℝ} (h : F < E) :
    nodeBlend a b E F ≤ a + (1+switchPlus 1)*E ∧
    nodeBlend a b E F ≤ b + (1+switchPlus 1)*F := by
  have l := switchSupport 0 (switchArg a b E F)
  have r := switchSupport 1 (switchArg a b E F)
  rw [switchLeft le_rfl,Real.smoothTransition.zero,zero_mul,add_zero] at l
  rw [Real.smoothTransition.one,one_mul] at r
  have k : (E-F) * switchArg a b E F = a-b+(E-F)*2 := by
    unfold switchArg
    rw [mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  unfold nodeBlend
  exact ⟨sub_le_self _ (mul_nonneg (sub_pos.mpr h).le l), by
    linarith only [mul_le_mul_of_nonneg_left r (sub_pos.mpr h).le,k]⟩

def ActivePair (c E : ℕ → ℝ) (Y : ℝ) (k : ℕ) : Prop :=
  (∀ j < k, (c (j+1)-c j)*Y < E j/2) ∧ 9*E (k+1)/4 < (c (k+2)-c (k+1))*Y

def SeparateBands (c E : ℕ → ℝ) (Y : ℝ) : Prop :=
  ∀ j, E j/2 ≤ (c (j+1)-c j)*Y → 9*E (j+1)/4 < (c (j+2)-c (j+1))*Y

theorem activeExists {c E : ℕ → ℝ} {Y : ℝ} (sep : SeparateBands c E Y)
    (start : ∃ j, E j/2 ≤ (c (j+1)-c j)*Y) : ∃ k, ActivePair c E Y k := by
  classical
  exact ⟨Nat.find start,fun _ h => lt_of_not_ge (Nat.find_min start h),sep _ (Nat.find_spec start)⟩

noncomputable def pairCost (c E R : ℕ → ℝ) (Y : ℝ) (k : ℕ) :=
  nodeBlend (c k*Y+R k) (c (k+1)*Y+R (k+1)) (E k) (E (k+1))

noncomputable def nodeValue (c E R : ℕ → ℝ) (Y : ℝ) := ⨅ k, pairCost c E R Y k

theorem activeValue {c E R : ℕ → ℝ} {Y : ℝ} {k : ℕ}
    (ep : ∀ j, 0 < E j) (small : ∀ j, E (j+1) ≤ E j/4)
    (rn : ∀ j, 0 ≤ R j) (ru : ∀ j, R j ≤ E j/4)
    (sep : SeparateBands c E Y) (act : ActivePair c E Y k) :
    nodeValue c E R Y = pairCost c E R Y k := by
  let t := 1 + switchPlus 1
  let f := nodeCost c E R Y t
  have d (j : ℕ) : E (j+1) < E j := by linarith only [ep j,small j]
  have upper (j : ℕ) : pairCost c E R Y j ≤ f j ∧ pairCost c E R Y j ≤ f (j+1) :=
    blendCeilings _ _ (d j)
  have bd (j : ℕ) := adjacentBounds c E R Y t j
    (le_add_of_nonneg_right switchMass.1) (by unfold t; linarith [switchMass.2])
    (fun a => (ep a).le) (small j) rn ru
  have low (j : ℕ) (h : j < k) : nodeCost c E R Y 1 (j+1) ≤ nodeCost c E R Y 1 j := by
    have e := (adjacentBounds c E R Y 1 j le_rfl (by norm_num) (fun a => (ep a).le)
      (small j) rn ru).2
    linarith only [e,act.1 j h]
  have high (j : ℕ) (h : k < j) : 9*E j/4 < (c (j+1)-c j)*Y := by
    induction j, h using Nat.le_induction with
    | base => exact act.2
    | succ j _ ih => exact sep j (by linarith only [ih,ep j])
  have left (j : ℕ) (h : j ≤ k) : f k ≤ f j := by
    suffices ∀ r, j ≤ r → r ≤ k → f r ≤ f j from this k h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro lt
      exact (sub_nonpos.mp ((bd r).2.trans (sub_nonpos.mpr (act.1 r lt).le))).trans
        (ih (Nat.le_of_succ_le lt))
  have right (j : ℕ) (h : k+1 ≤ j) : f (k+1) ≤ f j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (sub_nonneg.mp
        ((sub_nonneg.mpr (high j hj).le).trans (bd j).1))
  have least (j : ℕ) : pairCost c E R Y k ≤ pairCost c E R Y j := by
    rcases lt_trichotomy j k with l|rfl|g
    · have b : pairCost c E R Y j = f (j+1) := by
        apply blendRight (d j)
        simpa only [nodeCost,one_mul] using low j l
      rw [b]
      exact (upper k).1.trans (left _ l)
    · exact le_rfl
    have b : pairCost c E R Y j = f j := by
      apply blendLeft (d j)
      have e := (adjacentBounds c E R Y 2 j (by norm_num) le_rfl (fun a => (ep a).le)
        (small j) rn ru).1
      exact sub_nonneg.mp ((sub_nonneg.mpr (high j g).le).trans e)
    rw [b]
    exact (upper k).2.trans (right j g)
  exact le_antisymm (ciInf_le ⟨_,Set.forall_mem_range.mpr least⟩ k) (le_ciInf least)

end SpatialBarrier

end

/-! ### NodeSmooth -/

section

open Filter
open scoped ContDiff

namespace SpatialBarrier

structure NodeGrid (c E : ℕ → ℝ) (l u : ℝ) : Prop where
  pos : ∀ j, 0 < E j
  small : ∀ j, E (j+1) ≤ E j/4
  vanish : Tendsto E atTop (nhds 0)
  lp : 0 < l
  lower : ∀ j, l ≤ c (j+1)-c j
  upper : ∀ j, c (j+1)-c j ≤ u
  gap : ∀ j, 9 * E (j+1)*u < 2 * E j*l

namespace NodeGrid

variable {c E : ℕ → ℝ} {l u : ℝ} (g : NodeGrid c E l u)

include g

theorem separate {Y : ℝ} (p : 0 < Y) : SeparateBands c E Y := by
  intro j h
  have a : 0 < u := g.lp.trans_le ((g.lower j).trans (g.upper j))
  have b := h.trans (mul_le_mul_of_nonneg_right (g.upper j) p.le)
  apply lt_of_mul_lt_mul_right _ a.le
  have e := mul_le_mul_of_nonneg_right (g.lower (j+1)) p.le
  linarith only [g.gap j,mul_le_mul_of_nonneg_right b g.lp.le,mul_le_mul_of_nonneg_right e a.le]

theorem active {Y : ℝ} (p : 0 < Y) : ∃ k, ActivePair c E Y k := by
  apply activeExists (g.separate p)
  obtain ⟨j,hj⟩ := (g.vanish.eventually
    (gt_mem_nhds (show 0 < 2*l*Y from mul_pos (mul_pos (by norm_num) g.lp) p))).exists
  exact ⟨j,le_trans (by linarith : E j/2 ≤ l*Y) (mul_le_mul_of_nonneg_right (g.lower j) p.le)⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
theorem localPair (Y : X → ℝ) (R : X → ℕ → ℝ) (x : X)
    (p : 0 < Y x) (cy : ContinuousAt Y x)
    (b : ∀ᶠ y in nhds x, ∀ j, 0 ≤ R y j ∧ R y j ≤ E j/4)
    {k : ℕ} (act : ActivePair c E (Y x) k) :
    (fun y => nodeValue c E (R y) (Y y)) =ᶠ[nhds x] (fun y => pairCost c E (R y) (Y y) k) := by
  have left : ∀ᶠ y in nhds x, ∀ j ∈ Finset.range k, (c (j+1)-c j)*Y y < E j/2 := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact (cy.const_mul _).eventually (gt_mem_nhds (act.1 j (Finset.mem_range.mp hj)))
  have right : ∀ᶠ y in nhds x, 9*E (k+1)/4 < (c (k+2)-c (k+1))*Y y :=
    (cy.const_mul _).eventually (lt_mem_nhds act.2)
  filter_upwards [left,right,b,cy.eventually (lt_mem_nhds p)] with y a d h py
  exact activeValue g.pos g.small (fun j => (h j).1) (fun j => (h j).2)
    (g.separate py) ⟨fun j hj => a j (Finset.mem_range.mpr hj),d⟩

theorem smooth (Y : X → ℝ) (R : X → ℕ → ℝ) (x : X)
    (p : 0 < Y x) (cy : ContDiffAt ℝ ∞ Y x)
    (cr : ∀ j, ContDiffAt ℝ ∞ (fun y => R y j) x)
    (b : ∀ᶠ y in nhds x, ∀ j, 0 ≤ R y j ∧ R y j ≤ E j/4) :
    ContDiffAt ℝ ∞ (fun y => nodeValue c E (R y) (Y y)) x := by
  obtain ⟨k,hk⟩ := g.active p
  have eq := g.localPair Y R x p cy.continuousAt b hk
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  unfold pairCost nodeBlend switchArg
  have hs := switchSmooth
  fun_prop

end NodeGrid
end SpatialBarrier

end

/-! ### NodeSupport -/

section

open Real

namespace SpatialBarrier.NodeGrid

variable {c E : ℕ → ℝ} {l u : ℝ} (g : NodeGrid c E l u)

include g

theorem decay (j : ℕ) : E (j+1) < E j := by linarith only [g.pos j,g.small j]

theorem floor {R : ℕ → ℝ} {Y : ℝ} (yp : 0 ≤ Y) (rn : ∀ j, 0 ≤ R j) (k : ℕ) :
    c 0 * Y ≤ pairCost c E R Y k := by
  have mono : Monotone c :=
    monotone_nat_of_le_succ fun j => sub_nonneg.mp (g.lp.le.trans (g.lower j))
  have le (j : ℕ) : c 0 * Y ≤ c j * Y + R j + E j :=
    ((mul_le_mul_of_nonneg_right (mono (Nat.zero_le j)) yp).trans
      (le_add_of_nonneg_right (rn j))).trans (le_add_of_nonneg_right (g.pos j).le)
  exact (le_min (le k) (le (k+1))).trans (blendBounds _ _ (g.decay k) (g.pos _).le).1

theorem compete {R : ℕ → ℝ} {Y : ℝ} (yp : 0 ≤ Y) (rn : ∀ j, 0 ≤ R j) (k : ℕ) :
    nodeValue c E R Y ≤ pairCost c E R Y k :=
  ciInf_le ⟨_,Set.forall_mem_range.mpr (g.floor yp rn)⟩ k

theorem residual {R : ℕ → ℝ} {Y : ℝ} (yp : 0 ≤ Y) (rn : ∀ j, 0 ≤ R j)
    (ru : ∀ j, R j ≤ E j/4) :
    0 ≤ nodeValue c E R Y - c 0 * Y ∧ nodeValue c E R Y - c 0 * Y ≤ 9*E 0/4 := by
  have b := (g.compete yp rn 0).trans ((blendBounds _ _ (g.decay 0) (g.pos _).le).2.trans
    (min_le_left _ _))
  exact ⟨sub_nonneg.mpr (le_ciInf (g.floor yp rn)),by linarith only [b,ru 0]⟩

theorem support {R R' : ℕ → ℝ} {Y Z : ℝ} {k : ℕ}
    (yp : 0 < Y) (zp : 0 ≤ Z) (rn : ∀ j, 0 ≤ R j) (ru : ∀ j, R j ≤ E j/4)
    (rs : ∀ j, 0 ≤ R' j) (act : ActivePair c E Y k) (a b : ℝ)
    (ha : c k * Z + R' k - (c k * Y + R k) ≤ a)
    (hb : c (k+1) * Z + R' (k+1) - (c (k+1) * Y + R (k+1)) ≤ b) :
    nodeValue c E R' Z ≤ nodeValue c E R Y +
      (1-smoothTransition (switchArg (c k * Y + R k) (c (k+1) * Y + R (k+1)) (E k) (E (k+1))))*a +
      smoothTransition (switchArg (c k * Y + R k) (c (k+1) * Y + R (k+1)) (E k) (E (k+1)))*b := by
  rw [activeValue g.pos g.small rn ru (g.separate yp) act]
  apply (g.compete zp rs k).trans
  unfold pairCost
  refine (blendSupport (c k*Y+R k) (c (k+1)*Y+R (k+1)) _ _ (g.decay k)).trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha
    (sub_nonneg.mpr (smoothTransition.le_one _)))) (mul_le_mul_of_nonneg_left hb
      (smoothTransition.nonneg _))

end SpatialBarrier.NodeGrid

end

/-! ### EligibleChoice -/

section

open Real

namespace SpatialBarrier

def Eligible (c E : ℕ → ℝ) (Y : ℝ) (k : ℕ) : Prop :=
  E k/2 ≤ (c (k+1)-c k)*Y ∧ ∀ j < k, (c (j+1)-c j)*Y ≤ 9*E j/4

noncomputable def rightShare (c E R : ℕ → ℝ) (Y : ℝ) (k : ℕ) :=
  smoothTransition (switchArg (c k*Y+R k) (c (k+1)*Y+R (k+1)) (E k) (E (k+1)))

theorem NodeGrid.eligible {c E R : ℕ → ℝ} {l u Y : ℝ} {k : ℕ} (g : NodeGrid c E l u)
    (rn : ∀ j, 0 ≤ R j) (ru : ∀ j, R j ≤ E j/4)
    (act : ActivePair c E Y k) :
    (rightShare c E R Y k < 1 → Eligible c E Y k) ∧
    (0 < rightShare c E R Y k → Eligible c E Y (k+1)) := by
  have left (j : ℕ) (h : j < k) : (c (j+1)-c j)*Y ≤ 9*E j/4 := by
    linarith only [act.1 j h,g.pos j]
  have d := sub_pos.mpr (g.decay k)
  constructor
  · intro h
    refine ⟨?_,left⟩
    by_contra! bad
    have r : 1 ≤ switchArg (c k*Y+R k) (c (k+1)*Y+R (k+1)) (E k) (E (k+1)) := by
      unfold switchArg
      rw [← sub_le_iff_le_add, le_div_iff₀ d]
      linarith only [bad,rn k,ru (k+1),g.small k,g.pos k]
    exact h.not_ge (smoothTransition.one_of_one_le r).ge
  · intro h
    refine ⟨by linarith only [act.2,g.pos (k+1)],?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|rfl
    · exact left j l
    by_contra! bad
    have r : switchArg (c j*Y+R j) (c (j+1)*Y+R (j+1)) (E j) (E (j+1)) ≤ 0 := by
      unfold switchArg
      rw [← le_sub_iff_add_le,div_le_iff₀ d]
      linarith only [bad,ru j,rn (j+1),g.pos (j+1)]
    exact h.not_ge (smoothTransition.zero_of_nonpos r).le

end SpatialBarrier

end

/-! ### ScaleGrid -/

section

open Real Filter

namespace SpatialBarrier

noncomputable def gridScale (L b x : ℝ) := exp (-(L*(b+x)))

structure ScaleReady (L η D : ℝ) : Prop where
  pos : 0 < L
  decay : 9 * exp (-(L*η)) < 1
  offset : 9 * exp (-(L*η)) < η
  size : D * exp (-(L*η)) < 1/2

theorem eventuallyReady {η : ℝ} (p : 0 < η) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ScaleReady L η D := by
  have t : Tendsto (fun L : ℝ => exp (-(L*η))) atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const p)
  have a := t.const_mul 9
  have b := t.const_mul D
  rw [mul_zero] at a b
  filter_upwards [eventually_gt_atTop 0,a.eventually (gt_mem_nhds zero_lt_one),
    a.eventually (gt_mem_nhds p), b.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with L l d o s
  exact ⟨l,d,o,s⟩

theorem scaleStep {L η D x y : ℝ} (h : ScaleReady L η D) (b : ℝ) (le : x+η ≤ y) :
    gridScale L b y ≤ exp (-(L*η)) * gridScale L b x := by
  unfold gridScale
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left le h.pos.le]

namespace SwitchGrid

variable {c θ : ℕ → ℝ} {r : ℝ → ℝ} {L η D : ℝ} (g : SwitchGrid c θ r η)

include g

theorem step (j : ℕ) : θ j + η ≤ θ (j+1) :=
  (g.gap j).2.1.trans ((le_add_of_nonneg_right g.pos.le).trans (g.gap (j+1)).1)

theorem liftGrid (h : ScaleReady L η D) (b : ℝ) :
    NodeGrid c (fun j => gridScale L b (θ j)) η 1 := by
  have ep (j : ℕ) : 0 < gridScale L b (θ j) := exp_pos _
  have lt (j : ℕ) : 9 * gridScale L b (θ (j+1)) < gridScale L b (θ j) :=
    by linarith only [scaleStep h b (g.step j),mul_lt_mul_of_pos_right h.decay (ep j)]
  refine ⟨ep,fun j => by linarith only [lt j,ep (j+1)],?_,g.pos,?_,?_,?_⟩
  · have grow (j : ℕ) : (j:ℝ)*η ≤ θ j := by
      induction j with
      | zero => simp only [Nat.cast_zero,zero_mul]; linarith [(g.gap 0).1,g.start,g.pos]
      | succ j ih => rw [Nat.cast_succ]; linarith [g.step j]
    have lim := tendsto_atTop_mono grow (tendsto_natCast_atTop_atTop.atTop_mul_const g.pos)
    have a : Tendsto (fun j => b + θ j) atTop atTop :=
      tendsto_atTop_add_const_left _ b lim
    exact tendsto_exp_neg_atTop_nhds_zero.comp (a.const_mul_atTop h.pos)
  · intro j
    linarith [(g.gap j).1,(g.gap j).2.1,g.pos]
  · intro j
    linarith [(g.gap j).2.2]
  · intro j
    linarith only [scaleStep h b (g.step j),mul_lt_mul_of_pos_right h.offset (ep j),
      mul_pos (ep j) g.pos]

end SwitchGrid
end SpatialBarrier

end

/-! ### TransitionBound -/

section

open Real Filter
open scoped ContDiff
namespace SpatialBarrier

theorem inactiveSwitch {x : ℝ} (h : smoothTransition x = 0 ∨ smoothTransition x = 1) :
    deriv smoothTransition x = 0 := by
  rcases h with e|e
  · have m : IsLocalMin smoothTransition x :=
      Eventually.of_forall fun y => e.trans_le (smoothTransition.nonneg y)
    exact m.deriv_eq_zero
  have m : IsLocalMax smoothTransition x :=
    Eventually.of_forall fun y => (smoothTransition.le_one y).trans_eq e.symm
  exact m.deriv_eq_zero

theorem transitionBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv smoothTransition x| ≤ C := by
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨C,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (c.continuous_deriv (by decide)).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  by_cases h : x ∈ Set.Icc (0:ℝ) 1
  · exact (Real.norm_eq_abs _).symm.trans_le ((b x h).trans (le_max_left _ _))
  have e : smoothTransition x = 0 ∨ smoothTransition x = 1 := by
    rcases le_total x 0 with l|l
    · exact .inl (smoothTransition.zero_of_nonpos l)
    exact .inr (smoothTransition.one_of_one_le (le_of_not_gt fun r => h ⟨l,r.le⟩))
  rw [inactiveSwitch e,abs_zero]
  exact le_max_right _ _

theorem ScaleReady.uniform {L η D : ℝ} (r : ScaleReady L η D) : exp (-L) ≤ η := by
  rcases le_total η 1 with l|l
  · have e := exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right r.pos.le l))
    exact e.trans (by linarith only [r.offset,exp_pos (-(L*η))])
  exact (exp_le_one_iff.mpr (neg_nonpos.mpr r.pos.le)).trans l

end SpatialBarrier

end

/-! ### ActiveYield -/

section

open Real
namespace SpatialBarrier.Correction

variable {G J : Type*} [Fintype G] [Fintype J] {X w : G → ℝ} {x σ K T : ℝ}

theorem feeActive (a : fee X w T x ≠ 0 ∨ smoothTransition (score X w T x) ≠ 0 ∨
    deriv smoothTransition (score X w T x) ≠ 0) : 0 < score X w T x := by
  by_contra! h
  have z := smoothTransition.zero_of_nonpos h
  have m : IsLocalMin smoothTransition (score X w T x) :=
    Filter.Eventually.of_forall fun y => z.trans_le (smoothTransition.nonneg y)
  exact a.elim (fun e => e (switchLeft h)) (fun r => r.elim (· z) (· m.deriv_eq_zero))

theorem feeSmall (xp : 0 < x) (xu : x ≤ 1) (sp : 0 < σ) (su : σ ≤ 1)
    (p : ∀ i, 0 ≤ X i) (q : ∀ i, 0 ≤ w i) (k : 4*(∑ i, w i) ≤ K)
    (a : 0 < score X w (K*(-log σ)) x) : x < σ^4 := by
  by_contra! h
  have u := log_le_log (by positivity : 0 < σ^4) h
  rw [log_pow] at u
  norm_num at u
  have z : (∑ i, w i)*(4*log σ) ≤ ∑ i, w i*log (X i+x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (u.trans (log_le_log xp (le_add_of_nonneg_left (p i)))) (q i)
  unfold score at a
  linarith only [a,z,log_nonpos xp.le xu,mul_le_mul_of_nonneg_right k
    (neg_nonneg.mpr (log_nonpos sp.le su))]

theorem activeYield (p : J → ℝ) (Y : J → G → ℝ)
    (pp : ∀ j, 0 ≤ p j) (pm : ∑ j, p j = 1)
    (yield : ∀ i, w i = ∑ j, p j * Y j i)
    (a : 0 < score X w T x) :
    ∃ j, 0 < p j ∧ ∑ i, Y j i * log (X i+x) < log x-T := by
  by_contra! h
  have r : log x-T ≤ ∑ j, p j * (∑ i, Y j i * log (X i+x)) := by
    calc
      _ = ∑ j, p j * (log x-T) := by rw [← Finset.sum_mul,pm,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        rcases (pp j).eq_or_lt with e|e
        · rw [← e,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (h j e) (pp j)
  simp_rw [Finset.mul_sum,← mul_assoc] at r
  rw [Finset.sum_comm] at r
  simp_rw [← Finset.sum_mul,← yield] at r
  unfold score at a
  linarith

end SpatialBarrier.Correction

end

/-! ### PriceEdge -/

section

open Real
namespace SpatialBarrier.Correction

variable {G J : Type*} [Fintype G] [Fintype J] {X : G → ℝ} {w : J → G → ℝ}
    {N : J → J → ℝ} {a b C D r T x y : ℝ}

noncomputable def price (N : J → J → ℝ) (X : G → ℝ) (w : J → G → ℝ)
    (T : ℝ) (i : J) (v : ℝ) := ∑ j, N j i * fee X (w j) T v

theorem endpointMass (cp : 0 ≤ C) (rp : 0 ≤ r) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (src : x ≤ C*(y+D)) (small : (C+1)*C*r ≤ 1/2)
    (dst : y ≤ C*(r*x+D) ∨ y ≤ C*(r*y+D)) :
    x+y ≤ 2*((C+1)*C+C)*D := by
  have h : y ≤ C*(r*(x+y)+D) := by
    rcases dst with e|e
    · linarith only [e,mul_nonneg (mul_nonneg cp rp) yp]
    linarith only [e,mul_nonneg (mul_nonneg cp rp) xp]
  linarith only [src,mul_le_mul_of_nonneg_left h (show 0 ≤ C+1 by positivity),
    mul_le_mul_of_nonneg_right small (add_nonneg xp yp)]

theorem priceEdge (ap : 0 < a) (bp : 0 < b) (xp : 0 < x) (yp : 0 < y)
    (cp : 0 ≤ C) (src : x ≤ C*a) (dst : b ≤ C*y) (dp : 0 ≤ D)
    (cost : directedCost a b ≤ C*D) (p : ∀ g, 0 ≤ X g) (q : ∀ j g, 0 ≤ w j g)
    (i : J) (np : ∀ j, 0 ≤ N j i) (rp : 0 ≤ r)
    (carry : x ≤ C*(y+D)) (small : (C+1)*C*r ≤ 1/2)
    (tree : ∀ j, 0 < N j i → ∀ v, v = x ∨ v = y →
      0 < score X (w j) T v → y ≤ C*(r*v+D)) :
    x*|price N X w T i y-price N X w T i x| ≤
      (∑ j, N j i*(1+∑ g, w j g))*
        (C*(C+C*(2*((C+1)*C+C)))+2*((C+1)*C+C))*D := by
  let B := 2*((C+1)*C+C)
  have z (j) : x*|N j i*fee X (w j) T y-N j i*fee X (w j) T x| ≤
      N j i*(1+∑ g, w j g)*(C*(C+C*B)+B)*D := by
    have l := Finset.sum_nonneg (s := Finset.univ) (fun g _ => q j g)
    have m := np j
    have w0 : 0 ≤ B := by unfold B; positivity
    by_cases e : N j i*fee X (w j) T y = N j i*fee X (w j) T x
    · rw [e,sub_self,abs_zero,mul_zero]
      positivity
    have n : 0 < N j i := m.lt_of_ne fun h => e (by rw [← h,zero_mul,zero_mul])
    have u : x+y ≤ B*D := by
      apply endpointMass cp rp xp.le yp.le carry small
      by_cases g : 0 < score X (w j) T x
      · exact .inl (tree j n x (.inl rfl) g)
      by_cases h : 0 < score X (w j) T y
      · exact .inr (tree j n y (.inr rfl) h)
      exact (e (by unfold fee; rw [switchLeft (le_of_not_gt h),switchLeft (le_of_not_gt g)])).elim
    have v : x*|log x-log y| ≤ (C*(C+C*B)+B)*D := by
      linarith only [edgeLog ap bp xp yp cp src dst,mul_le_mul_of_nonneg_left cost cp,
        mul_le_mul_of_nonneg_left (show x ≤ B*D by linarith) (sq_nonneg C),u,xp]
    rw [← mul_sub,abs_mul,abs_of_nonneg m]
    have f := feeLip (T := T) yp xp p (q j)
    rw [abs_sub_comm (log y)] at f
    linarith only [mul_le_mul_of_nonneg_left f (mul_nonneg xp.le m),
      mul_le_mul_of_nonneg_left v (show 0 ≤ N j i*(1+∑ g, w j g) by positivity)]
  unfold price
  rw [← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) xp.le).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => z j

end SpatialBarrier.Correction

end

/-! ### PriceDrift -/

section

namespace SpatialBarrier.Correction

variable {G J : Type*} [Fintype G] [Fintype J] {X : G → ℝ} {w : J → G → ℝ}
    {N A : J → J → ℝ} {T D : ℝ}

theorem priceColumn [DecidableEq J] (inv : ∀ i j,
    ∑ k, N i k*A k j = if i = j then -1 else 0) (j : J) (x : ℝ) :
    ∑ k, price N X w T k x*A k j = -fee X (w j) T x := by
  unfold price
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm (N _ _) (fee _ _ _ _) (A _ _),← Finset.sum_mul,inv]
  simp [ite_mul]

theorem priceDrift [DecidableEq J] (inv : ∀ i j,
    ∑ k, N i k*A k j = if i = j then -1 else 0)
    (off : ∀ i j, i ≠ j → 0 ≤ A i j) (b E : J → ℝ)
    (bp : ∀ i, 0 ≤ b i) (dp : 0 ≤ D) (ep : ∀ i, 0 ≤ E i)
    (edge : ∀ i j, i ≠ j → 0 < A i j →
      b j * |price N X w T i (b i)-price N X w T i (b j)| ≤ E i*D) :
    (∑ i, price N X w T i (b i) * ∑ j, A i j*b j) ≤
      -(∑ j, b j * fee X (w j) T (b j)) +
      (∑ j, ∑ i, max (A i j) 0*E i)*D := by
  let P := price N X w T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_neg,← priceColumn inv, Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change P i (b i)*(A i j*b j) ≤ b j*(P i (b j)*A i j)+max (A i j) 0*E i*D
  by_cases h : i = j
  · subst i
    linarith only [mul_nonneg (mul_nonneg (le_max_right (A j j) 0) (ep j)) dp]
  rw [max_eq_left (off i j h)]
  rcases (off i j h).eq_or_lt with z|z
  · simp [← z]
  have u : b j*(P i (b i)-P i (b j)) ≤ E i*D := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (bp j)).trans (edge i j h z)
  linarith only [mul_le_mul_of_nonneg_left u z.le]

end SpatialBarrier.Correction

end

/-! ### PriceTree -/

section

open scoped ContDiff
open Filter

namespace SpatialBarrier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The slopes c are increments relative to the parent choice.
Y evaluates the sum of the remaining coordinates. -/
inductive PriceTree (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  | leaf
  | node (Y : X →L[ℝ] ℝ) (c E : ℕ → ℝ) (l u : ℝ) (child : ℕ → PriceTree X)

namespace PriceTree

noncomputable def value : PriceTree X → X → ℝ
  | leaf => fun _ => 0
  | node Y c E _ _ f => fun x => nodeValue c E (fun k => value (f k) x) (Y x)

noncomputable def first : PriceTree X → ℝ
  | leaf => 0
  | node _ _ E _ _ _ => E 0

def Valid (s : Set X) : PriceTree X → Prop
  | leaf => True
  | node Y c E l u f =>
    NodeGrid c E l u ∧ c 0 = 0 ∧ (∀ x ∈ s, 0 < Y x) ∧
      (∀ k, 9 * first (f k) ≤ E k) ∧ ∀ k, Valid s (f k)

theorem bounds {s : Set X} (t : PriceTree X) (h : Valid s t) {x : X} (hx : x ∈ s) :
    0 ≤ value t x ∧ value t x ≤ 9*first t/4 := by
  induction t with
  | leaf => simp [value,first]
  | node Y c E l u f ih =>
    rw [Valid] at h
    obtain ⟨g,zero,pos,sc,v⟩ := h
    have b (j : ℕ) := ih j (v j)
    have up (j : ℕ) : value (f j) x ≤ E j/4 :=
      (b j).2.trans (div_le_div_of_nonneg_right (sc j) (by norm_num))
    have k := g.residual (pos x hx).le (fun j => (b j).1) up
    simpa only [value,first,zero,zero_mul,sub_zero] using k

theorem smooth {s : Set X} (hs : IsOpen s) (t : PriceTree X) (h : Valid s t)
    {x : X} (hx : x ∈ s) : ContDiffAt ℝ ∞ (value t) x := by
  induction t with
  | leaf => exact contDiffAt_const
  | node Y c E l u f ih =>
    rw [Valid] at h
    obtain ⟨g,_,pos,sc,v⟩ := h
    rw [value]
    apply g.smooth Y (fun y j => value (f j) y) x (pos x hx) Y.contDiff.contDiffAt
      (fun j => ih j (v j))
    filter_upwards [hs.mem_nhds hx] with y hy
    intro j
    have b := bounds _ (v j) hy
    exact ⟨b.1,b.2.trans (div_le_div_of_nonneg_right (sc j) (by norm_num))⟩

end PriceTree
end SpatialBarrier

end

/-! ### TreeSupport -/

section

open Real Filter
open scoped ContDiff

namespace SpatialBarrier.PriceTree

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Slopes along a direction, restricted to paths inside the bands. -/
def LeafSlope (x v : X) : PriceTree X → ℝ → Prop
  | leaf => fun a => a = 0
  | node Y c E _ _ f => fun a => ∃ j, Eligible c E (Y x) j ∧
      ∃ b, LeafSlope x v (f j) b ∧ a = c j * Y v + b

theorem treeSupport {s : Set X} (t : PriceTree X) (h : Valid s t) {x : X} (hx : x ∈ s) :
    ∃ W : X →L[ℝ] ℝ, (∀ y ∈ s, value t y ≤ value t x + W (y-x)) ∧
      ∀ v, ∃ a, LeafSlope x v t a ∧ W v ≤ a := by
  induction t with
  | leaf =>
    refine ⟨0,fun _ _ => ?_,fun _ => ⟨0,rfl,le_rfl⟩⟩
    simp [value]
  | node Y c E l u f ih =>
    rw [Valid] at h
    obtain ⟨g,_,pos,sc,ok⟩ := h
    let R := fun y k => value (f k) y
    have rn (y : X) (hy : y ∈ s) (j : ℕ) : 0 ≤ R y j := (bounds _ (ok j) hy).1
    have ru (y : X) (hy : y ∈ s) (j : ℕ) : R y j ≤ E j/4 :=
      (bounds _ (ok j) hy).2.trans (div_le_div_of_nonneg_right (sc j) (by norm_num))
    choose w sup slope using fun j => ih j (ok j)
    let W := fun j => c j • Y + w j
    obtain ⟨k,hk⟩ := g.active (pos x hx)
    let r := rightShare c E (R x) (Y x) k
    have rp : 0 ≤ r := smoothTransition.nonneg _
    have rl : r ≤ 1 := smoothTransition.le_one _
    refine ⟨(1-r) • W k + r • W (k+1),?_,?_⟩
    · intro y hy
      have b (j : ℕ) : c j * Y y + R y j - (c j * Y x + R x j) ≤ W j (y-x) := by
        simp only [W,add_apply,smul_apply,smul_eq_mul,
          map_sub,R]
        have le := sup j y hy
        rw [map_sub] at le
        linarith only [le]
      rw [value,add_apply,smul_apply,
        smul_apply,smul_eq_mul,smul_eq_mul,← add_assoc]
      exact g.support (pos x hx) (pos y hy).le (rn x hx) (ru x hx) (rn y hy) hk _ _ (b k) (b (k+1))
    · intro v
      have one (j : ℕ) (e : Eligible c E (Y x) j) :
          ∃ a, LeafSlope x v (node Y c E l u f) a ∧ W j v ≤ a := by
        obtain ⟨a,ha,le⟩ := slope j v
        refine ⟨c j * Y v + a,?_,add_le_add le_rfl le⟩
        rw [LeafSlope]
        exact ⟨j,e,a,ha,rfl⟩
      obtain ⟨left,right⟩ := g.eligible (rn x hx) (ru x hx) hk
      simp only [add_apply,smul_apply,smul_eq_mul]
      rcases rp.eq_or_lt with eq|p
      · rw [← eq,sub_zero,one_mul,zero_mul,add_zero]
        exact one k (left (eq.symm.trans_lt zero_lt_one))
      rcases rl.eq_or_lt with eq|lt
      · rw [eq,sub_self,zero_mul,one_mul,zero_add]
        exact one _ (right p)
      rcases le_total (W k v) (W (k+1) v) with l|l
      · obtain ⟨a,ha,le⟩ := one _ (right p)
        exact ⟨a,ha,by nlinarith only [le,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr rl)]⟩
      obtain ⟨a,ha,le⟩ := one k (left lt)
      exact ⟨a,ha,by nlinarith only [le,mul_le_mul_of_nonneg_left l rp]⟩

end SpatialBarrier.PriceTree

end

/-! ### TreeDerivative -/

section

open Filter

namespace SpatialBarrier.PriceTree

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem concave {s : Set X} (hs : Convex ℝ s) (t : PriceTree X) (h : Valid s t) :
    ConcaveOn ℝ s (value t) := by
  refine ⟨hs,?_⟩
  intro x hx y hy a b ha hb eq
  let z := a • x + b • y
  obtain ⟨W,sup,_⟩ := treeSupport t h (hs hx hy ha hb eq)
  have u := mul_le_mul_of_nonneg_left (sup x hx) ha
  have v := mul_le_mul_of_nonneg_left (sup y hy) hb
  rw [map_sub] at u v
  have l : a * W x + b * W y = W z := by simp [z]
  have k := congrArg (fun r => r*(value t z - W z)) eq
  change a * value t x + b * value t y ≤ value t z
  change a * value t x ≤ a * (value t z + (W x - W z)) at u
  change b * value t y ≤ b * (value t z + (W y - W z)) at v
  linarith only [u,v,l,k]

theorem derivativeLeaf {s : Set X} (hs : IsOpen s) (t : PriceTree X) (h : Valid s t)
    {x : X} (hx : x ∈ s) (v : X) :
    ∃ a, LeafSlope x v t a ∧ fderiv ℝ (value t) x v ≤ a := by
  obtain ⟨W,sup,sl⟩ := treeSupport t h hx
  have m : IsLocalMax (fun y => value t y - W y) x := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have l := sup y hy
    rw [map_sub] at l
    change value t y - W y ≤ value t x - W x
    linarith
  have d := ((smooth hs t h hx).differentiableAt (by simp)).hasFDerivAt
  have eq := sub_eq_zero.mp (m.hasFDerivAt_eq_zero (d.sub W.hasFDerivAt))
  rw [eq]
  exact sl v

end SpatialBarrier.PriceTree

end

/-! ### EligibleClose -/

section

open Real

namespace SpatialBarrier.SwitchGrid

variable {c θ : ℕ → ℝ} {r : ℝ → ℝ} {L η D : ℝ} (g : SwitchGrid c θ r η)

include g

theorem close {b z Y : ℝ} {k : ℕ} (h : ScaleReady L η D) (d : 0 ≤ D)
    (left : -r 0 < z) (lo : gridScale L b z ≤ Y) (up : Y ≤ D * gridScale L b z)
    (el : Eligible c (fun j => gridScale L b (θ j)) Y k) :
    |z - c k| < r (Int.fract (c k)) := by
  have yp : 0 < Y := (exp_pos _).trans_le lo
  have ep (j : ℕ) : 0 < gridScale L b (θ j) := exp_pos _
  have q := g.liftGrid h b
  rw [abs_lt]
  constructor
  · cases k with
    | zero => simpa [g.start] using left
    | succ j =>
      by_contra! bad
      have le : z + η ≤ θ j := by linarith only [bad,(g.band j).2]
      have e := (scaleStep h b le).trans (mul_le_mul_of_nonneg_left lo (exp_pos _).le)
      have a := (mul_le_mul_of_nonneg_right (q.lower j) yp.le).trans (el.2 j (Nat.lt_succ_self _))
      linarith only [a,e,mul_lt_mul_of_pos_right h.offset yp,ep j]
  · by_contra! bad
    have le : θ k + η ≤ z := by linarith only [bad,(g.band k).1]
    have a := mul_le_mul_of_nonneg_left (scaleStep h b le) d
    have l := el.1.trans (mul_le_mul_of_nonneg_right (q.upper k) yp.le)
    linarith only [up,a,l,mul_lt_mul_of_pos_right h.size (ep k)]

theorem childSmall (h : ScaleReady L η D) (b : ℝ) (k : ℕ) (a : ℝ)
    (l : r (Int.fract (c k)) ≤ a) :
    9 * gridScale L (b+c k) a ≤ gridScale L b (θ k) := by
  have le : θ k + η ≤ c k + a := by linarith only [l,(g.band k).1]
  have eq : gridScale L (b+c k) a = gridScale L b (c k+a) := by simp [gridScale,add_assoc]
  rw [eq]
  have ep : 0 < gridScale L b (θ k) := exp_pos _
  linarith only [scaleStep h b le,mul_lt_mul_of_pos_right h.decay ep]

end SpatialBarrier.SwitchGrid

end

/-! ### LogFrame -/

section

open Real Filter

namespace SpatialBarrier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Frame (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  total : X →L[ℝ] ℝ
  size : X → ℝ

namespace Frame

noncomputable def level (a : Frame X) (x : X) (L : ℝ) := -log (a.size x) / L

noncomputable def leading : List (Frame X) → X →L[ℝ] ℝ
  | [] => 0
  | a :: _ => a.total

noncomputable def score (x v : X) (L : ℝ) : List (Frame X) → ℝ → ℝ
  | [], _ => 0
  | a :: t, b => (a.level x L - b) * a.total v + score x v L t (a.level x L)

def Above (x : X) (L b ε : ℝ) : List (Frame X) → Prop
  | [] => True
  | a :: _ => b - ε < a.level x L

def Ordered (x : X) (D : ℝ) : List (Frame X) → Prop
  | [] => True
  | a :: t => 0 < a.size x ∧ a.size x ≤ a.total x ∧ a.total x ≤ D*a.size x ∧
    (∀ f ∈ t, f.size x ≤ a.size x) ∧ Ordered x D t

theorem scoreStep (x v : X) (L b c : ℝ) (a : Frame X) (t : List (Frame X)) :
    score x v L (a::t) b = c * a.total v + score x v L t (b+c) +
      (a.level x L - b - c) * (a.total v - leading t v) := by
  cases t <;> simp only [score,leading,zero_apply] <;> ring

theorem scaleLevel {x : X} {L : ℝ} (b : ℝ) {a : Frame X} (p : 0 < a.size x)
    (lp : 0 < L) : gridScale L b (a.level x L-b) = a.size x := by
  unfold gridScale level
  rw [add_sub_cancel, mul_div_cancel₀ _ lp.ne',neg_neg,exp_log p]

theorem aboveChild {x : X} {D L b c ε : ℝ} {a : Frame X} {t : List (Frame X)}
    (ord : Ordered x D (a::t)) (lp : 0 < L)
    (near : |a.level x L - b - c| < ε) :
    Above x L (b+c) ε t := by
  cases t with
  | nil => trivial
  | cons d u =>
    rw [Ordered] at ord
    obtain ⟨_,_,_,le,h⟩ := ord
    rw [Ordered] at h
    have lev : a.level x L ≤ d.level x L :=
      div_le_div_of_nonneg_right (neg_le_neg (log_le_log h.1 (le d (by simp)))) lp.le
    rw [Above]
    linarith only [lev,(abs_lt.mp near).1]

variable {J : Type*}

def Fits (s : Set X) (v : J → X) (D L b ε γ : ℝ) (a : J → ℝ)
    (t : List (Frame X)) (T : PriceTree X) : Prop :=
  T.Valid s ∧ T.first ≤ gridScale L b ε ∧
  ∀ x ∈ s, Ordered x D t → Above x L b ε t → ∀ i y, PriceTree.LeafSlope x (v i) T y →
    ∀ n : ℤ, (n : ℝ) < a i + y → (n : ℝ) + γ ≤ a i + score x (v i) L t b

def Realizable (s : Set X) (v : J → X) (D : ℝ) (a : J → ℝ) (t : List (Frame X)) : Prop :=
  ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ L in atTop, ∀ b, ∃ T, Fits s v D L b ε γ a t T

end Frame
end SpatialBarrier

end

/-! ### LeafMargin -/

section

open Filter Set
open scoped Topology

namespace SpatialBarrier.Frame

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]

theorem commonSmall (a : J → ℝ) (p : ∀ i, 0 < a i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d < a i := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d < a i :=
    eventually_all.mpr fun i => (gt_mem_nhds (p i) : ∀ᶠ d in 𝓝 (0:ℝ), d < a i).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨d,le,hd⟩ := (h.and (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin)).exists
  exact ⟨d,hd,le⟩

theorem realizeLeaf (s : Set X) (v : J → X) (D : ℝ) (a : J → ℝ) :
    Realizable s v D a [] := by
  obtain ⟨γ,gp,g⟩ := commonSmall (fun i => a i + 1 - (⌈a i⌉ : ℝ))
    (fun i => sub_pos.mpr (Int.ceil_lt_add_one _))
  refine ⟨1,γ,one_pos,gp,Eventually.of_forall fun L b =>
    ⟨PriceTree.leaf,trivial,(Real.exp_pos _).le,?_⟩⟩
  intro x _ _ _ i y h n l
  rw [PriceTree.LeafSlope] at h
  rw [h,add_zero] at l
  have u : ((n+1 : ℤ) : ℝ) ≤ ⌈a i⌉ := Int.cast_le.mpr (Int.lt_ceil.mpr l)
  rw [Int.cast_add,Int.cast_one] at u
  rw [score]
  linarith only [u,g i]

theorem marginTransfer (a b c w v y t z γ δ : ℝ) (n : ℤ) (q : ℤ)
    (int : v = q) (small : |z - b - c| * |v - w| ≤ γ/2)
    (gap : δ ≤ γ/2)
    (rule : ∀ m : ℤ, (m : ℝ) < a + Int.fract c * v + y →
      (m : ℝ) + γ ≤ a + Int.fract c * v + t)
    (lt : (n : ℝ) < a + (c*v+y)) :
    (n : ℝ) + δ ≤ a + (c*v+t+(z-b-c)*(v-w)) := by
  have eq : (((⌊c⌋ * q : ℤ) : ℝ)) + Int.fract c * v = c*v := by
    rw [Int.cast_mul,← int,← add_mul,Int.floor_add_fract]
  have h := rule (n-⌊c⌋*q) (by rw [Int.cast_sub]; linarith only [eq,lt])
  rw [Int.cast_sub] at h
  rw [← abs_mul] at small
  linarith only [eq,h,gap,(abs_le.mp small).1]

end SpatialBarrier.Frame

end

/-! ### FitsNode -/

section

open Real

namespace SpatialBarrier.Frame

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {v : J → X} {D L b η δ : ℝ} {a : J → ℝ} {t : List (Frame X)}
    {c θ : ℕ → ℝ} {r ε γ : ℝ → ℝ} {f : Frame X}

theorem fitsNode (g : SwitchGrid c θ r η) (ready : ScaleReady L η D) (d : 0 ≤ D)
    (p : ∀ x ∈ s, 0 < f.total x) (int : ∀ i, ∃ n : ℤ, f.total (v i) = n)
    (cut : ∀ q, r q ≤ ε q)
    (err : ∀ q i, r q * |f.total (v i) - leading t (v i)| ≤ γ q/2)
    (gap : ∀ j, δ ≤ γ (Int.fract (c j))/2)
    (F : ℕ → PriceTree X)
    (child : ∀ j, Fits s v D L (b+c j) (ε (Int.fract (c j))) (γ (Int.fract (c j)))
      (fun i => a i + Int.fract (c j)*f.total (v i)) t (F j)) :
    Fits s v D L b (min η (r 0)) δ a (f::t)
      (.node f.total c (fun j => gridScale L b (θ j)) η 1 F) := by
  refine ⟨?_,?_,?_⟩
  · rw [PriceTree.Valid]
    refine ⟨g.liftGrid ready b,g.start,p,?_,fun j => (child j).1⟩
    intro j
    exact (mul_le_mul_of_nonneg_left (child j).2.1 (by norm_num : (0:ℝ) ≤ 9)).trans
      (g.childSmall ready b j _ (cut _))
  · rw [PriceTree.first]
    unfold gridScale
    rw [exp_le_exp]
    have l : min η (r 0) ≤ θ 0 := (min_le_left _ _).trans (by linarith [g.start,(g.gap 0).1])
    exact neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add le_rfl l) ready.pos.le)
  intro x hx ord base i y slope n lt
  rw [PriceTree.LeafSlope] at slope
  obtain ⟨k,hk,w,hw,rfl⟩ := slope
  rw [Above] at base
  have left : -r 0 < f.level x L - b := by linarith [min_le_right η (r 0)]
  have bounds := ord
  rw [Ordered] at bounds
  have eq := scaleLevel b bounds.1 ready.pos
  have near := g.close ready d left (eq.trans_le bounds.2.1)
    (by rw [eq]; exact bounds.2.2.1) hk
  have next := aboveChild ord ready.pos (near.trans_le (cut _))
  have rule := (child k).2.2 x hx bounds.2.2.2.2 next i w hw
  obtain ⟨q,hq⟩ := int i
  rw [scoreStep x (v i) L b (c k) f t]
  exact marginTransfer _ _ _ _ _ _ _ _ _ _ n q hq
    ((mul_le_mul_of_nonneg_right near.le (abs_nonneg _)).trans (err _ i)) (gap k) rule lt

end SpatialBarrier.Frame

end

/-! ### RealizeFrames -/

section

open Real Filter

namespace SpatialBarrier.Frame

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]

theorem shrinkRadius (ε γ : ℝ → ℝ) (ep : ∀ q, 0 < ε q) (gp : ∀ q, 0 < γ q)
    (w : J → ℝ) :
    ∃ r : ℝ → ℝ, (∀ q, 0 < r q) ∧ (∀ q, r q ≤ ε q) ∧
      ∀ q i, r q * |w i| ≤ γ q / 2 := by
  choose d hp hd using fun q => commonSmall (fun i => (γ q/2)/(|w i|+1))
    (fun i => div_pos (half_pos (gp q)) (by positivity))
  refine ⟨fun q => min (ε q) (d q),fun q => lt_min (ep q) (hp q),fun q => min_le_left _ _,?_⟩
  intro q i
  have g := (lt_div_iff₀ (by positivity : 0 < |w i|+1)).mp (hd q i)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans
    (by linarith only [g,hp q])

theorem realizeFrames (s : Set X) (v : J → X) (D : ℝ) (d : 0 ≤ D)
    (t : List (Frame X))
    (pos : ∀ f ∈ t, ∀ x ∈ s, 0 < f.total x)
    (int : ∀ f ∈ t, ∀ i, ∃ n : ℤ, f.total (v i) = n)
    (a : J → ℝ) : Realizable s v D a t := by
  induction t generalizing a with
  | nil => exact realizeLeaf s v D a
  | cons f t ih =>
    let prior := fun q : ℝ => fun i => a i + q*f.total (v i)
    have branch (q : ℝ) := ih (fun j hj => pos j (List.mem_cons_of_mem _ hj))
      (fun j hj => int j (List.mem_cons_of_mem _ hj)) (prior q)
    unfold Realizable at branch
    choose ε γ ep gp fit using branch
    obtain ⟨r,rp,cut,err⟩ := shrinkRadius ε γ ep gp (fun i => f.total (v i) - leading t (v i))
    obtain ⟨m,C,H,η,mp,g,frac⟩ := periodicGrid r rp
    obtain ⟨δ,dp,ds⟩ := commonSmall (fun i : Fin m => γ (C i.val)/2) (fun _ => half_pos (gp _))
    have gap (j : ℕ) : δ ≤ γ (Int.fract (periodLift m C j))/2 := by
      rw [frac]
      exact (ds ⟨_,Nat.mod_lt j mp⟩).le
    have all : ∀ᶠ L in atTop, ∀ j : Fin m, ∀ b, ∃ T,
        Fits s v D L b (ε (C j.val)) (γ (C j.val)) (prior (C j.val)) t T :=
      eventually_all.mpr (fun j => fit (C j.val))
    refine ⟨min η (r 0),δ,lt_min g.pos (rp 0),dp,?_⟩
    filter_upwards [all,eventuallyReady g.pos D] with L good ready
    intro b
    have pick (j : ℕ) : ∃ T, Fits s v D L (b+periodLift m C j)
        (ε (Int.fract (periodLift m C j))) (γ (Int.fract (periodLift m C j)))
        (prior (Int.fract (periodLift m C j))) t T := by
      rw [frac]
      exact good ⟨_,Nat.mod_lt j mp⟩ _
    choose F hF using pick
    exact ⟨_,fitsNode g ready d (pos f (by simp)) (int f (by simp)) cut err gap F hF⟩

end SpatialBarrier.Frame

end

/-! ### SuffixFrames -/

section

open Real

namespace SpatialBarrier.Frame

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def suffix (i : S) (l : List S) : Frame (S → ℝ) where
  total := ∑ j ∈ (i::l).toFinset, ContinuousLinearMap.proj j
  size := fun x => x i

noncomputable def suffixes : List S → List (Frame (S → ℝ))
  | [] => []
  | i :: l => suffix i l :: suffixes l

theorem suffixTotal (i : S) (l : List S) (x : S → ℝ) :
    (suffix i l).total x = ∑ j ∈ (i::l).toFinset, x j := by
  simp [suffix]

theorem leadingTotal (l : List S) (x : S → ℝ) :
    leading (suffixes l) x = ∑ j ∈ l.toFinset, x j := by
  cases l with
  | nil => simp [suffixes,leading]
  | cons i l => exact suffixTotal i l x

theorem suffixScore (l : List S) (nodup : l.Nodup) (x v : S → ℝ) (L b : ℝ) :
    score x v L (suffixes l) b =
      ∑ j ∈ l.toFinset, (-log (x j)/L - b)*v j := by
  induction l with
  | nil => simp [suffixes,score]
  | cons i l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    have f : i ∉ l.toFinset := by simpa
    rw [suffixes,scoreStep x v L b 0,zero_mul,zero_add,add_zero,sub_zero,
      suffixTotal,leadingTotal,List.toFinset_cons,Finset.sum_insert f,Finset.sum_insert f,ih nd]
    change _ + (-log (x i)/L - b) * _ = _
    ring

theorem suffixData (l : List S) (f : Frame (S → ℝ)) (h : f ∈ suffixes l) :
    ∃ i ∈ l, ∃ m, f = suffix i m := by
  induction l with
  | nil => simp [suffixes] at h
  | cons i l ih =>
    rw [suffixes,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨i,by simp,l,rfl⟩
    obtain ⟨j,hj,m,e⟩ := ih h
    exact ⟨j,List.mem_cons_of_mem _ hj,m,e⟩

theorem suffixInteger (l : List S) (f : Frame (S → ℝ)) (h : f ∈ suffixes l) (v : S → ℤ) :
    ∃ n : ℤ, f.total (fun i => (v i : ℝ)) = n := by
  obtain ⟨i,_,m,rfl⟩ := suffixData l _ h
  refine ⟨∑ j ∈ (i::m).toFinset, v j,?_⟩
  rw [suffixTotal,Int.cast_sum]

theorem suffixPositive (l : List S) (f : Frame (S → ℝ)) (h : f ∈ suffixes l)
    (x : S → ℝ) (p : ∀ i, 0 < x i) : 0 < f.total x := by
  obtain ⟨i,_,m,rfl⟩ := suffixData l _ h
  rw [suffixTotal]
  exact (p i).trans_le (Finset.single_le_sum (fun j _ => (p j).le) (by simp))

theorem suffixOrdered (l : List S) (x : S → ℝ) (p : ∀ i, 0 < x i)
    (ord : l.Pairwise (fun i j => x j ≤ x i)) :
    Ordered x (Fintype.card S) (suffixes l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨le,o⟩ := List.pairwise_cons.mp ord
    rw [suffixes,Ordered,suffixTotal]
    refine ⟨p i,Finset.single_le_sum (fun j _ => (p j).le) (by simp : i ∈ (i::l).toFinset),
      ?_,?_,ih o⟩
    · have b (j : S) (hj : j ∈ (i::l).toFinset) : x j ≤ x i := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl|h
        · exact le_rfl
        exact le j h
      apply (Finset.sum_le_sum b).trans
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (p i).le
    intro f hf
    obtain ⟨j,hj,m,rfl⟩ := suffixData l _ hf
    exact le j hj

end SpatialBarrier.Frame

end

/-! ### SuffixShelter -/

section

open Real Filter
namespace SpatialBarrier
namespace Frame

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]

inductive Geometry (L : ℝ) : List (Frame X) → PriceTree X → Prop where
  | leaf : Geometry L [] .leaf
  | node {a : Frame X} {t : List (Frame X)} {c E : ℕ → ℝ} {l u : ℝ} {F : ℕ → PriceTree X}
      (gap : exp (-L) ≤ l) (next : ∀ j, Geometry L t (F j)) :
      Geometry L (a::t) (.node a.total c E l u F)

def Sheltered (x v w : X) (M : ℝ) : List (Frame X) → Prop
  | [] => True
  | a::t => (M ≤ a.total x ∨ (∀ f ∈ a::t, f.total v = 0) ∨ (∀ f ∈ a::t, f.total w = 0)) ∧
      Sheltered x v w M t

theorem suffixShelter {S : Type*} [Fintype S] [DecidableEq S] {x : S → ℝ}
    (p : ∀ i, 0 < x i) (i j : S) (l : List S) :
    Sheltered x (Pi.single i 1) (Pi.single j 1) (max (x i) (x j)) (suffixes l) := by
  induction l with
  | nil => trivial
  | cons k l ih =>
    rw [suffixes,Sheltered]
    refine ⟨?_,ih⟩
    have z (r : S) (h : r ∉ k::l) : ∀ f ∈ suffix k l :: suffixes l, f.total (Pi.single r 1) = 0 := by
      intro f hf
      have aux (a : S) (m : List S) (nr : r ∉ a::m) :
          (suffix a m).total (Pi.single r 1) = 0 := by
        rw [suffixTotal]
        refine Finset.sum_eq_zero fun b hb => Pi.single_eq_of_ne ?_ _
        exact fun e => nr (e ▸ List.mem_toFinset.mp hb)
      have recAux (u : List S) (nu : r ∉ u) (fu : f ∈ suffixes u) : f.total (Pi.single r 1) = 0 := by
        clear hf h ih
        induction u with
        | nil => simp [suffixes] at fu
        | cons a m ind =>
          rw [suffixes,List.mem_cons] at fu
          rcases fu with rfl|tail
          · exact aux _ _ nu
          exact ind (fun e => nu (List.mem_cons_of_mem _ e)) tail
      exact recAux (k::l) h hf
    by_cases hi : i ∈ k::l
    · by_cases hj : j ∈ k::l
      · left
        rw [suffixTotal]
        exact max_le (Finset.single_le_sum (fun r _ => (p r).le) (List.mem_toFinset.mpr hi))
          (Finset.single_le_sum (fun r _ => (p r).le) (List.mem_toFinset.mpr hj))
      exact .inr (.inr (z j hj))
    exact .inr (.inl (z i hi))

end Frame
end SpatialBarrier

end

/-! ### RealizeGeometry -/

section

open Real Filter
namespace SpatialBarrier.Frame

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite J]

def Geometric (s : Set X) (v : J → X) (D : ℝ) (a : J → ℝ) (t : List (Frame X)) : Prop :=
  ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ L in atTop, ∀ b, ∃ T, Fits s v D L b ε γ a t T ∧ Geometry L t T

private theorem geometricLeaf (s : Set X) (v : J → X) (D : ℝ) (a : J → ℝ) :
    Geometric s v D a [] := by
  obtain ⟨γ,gp,g⟩ := commonSmall (fun i => a i + 1 - (⌈a i⌉ : ℝ))
    (fun i => sub_pos.mpr (Int.ceil_lt_add_one _))
  refine ⟨1,γ,one_pos,gp,Eventually.of_forall fun L b =>
    ⟨PriceTree.leaf,⟨trivial,(Real.exp_pos _).le,?_⟩,.leaf⟩⟩
  intro x _ _ _ i y h n l
  rw [PriceTree.LeafSlope] at h
  rw [h,add_zero] at l
  have u : ((n+1 : ℤ) : ℝ) ≤ ⌈a i⌉ := Int.cast_le.mpr (Int.lt_ceil.mpr l)
  rw [Int.cast_add,Int.cast_one] at u
  rw [score]
  linarith only [u,g i]

theorem realizeGeometry (s : Set X) (v : J → X) (D : ℝ) (d : 0 ≤ D)
    (t : List (Frame X))
    (pos : ∀ f ∈ t, ∀ x ∈ s, 0 < f.total x)
    (int : ∀ f ∈ t, ∀ i, ∃ n : ℤ, f.total (v i) = n)
    (a : J → ℝ) : Geometric s v D a t := by
  induction t generalizing a with
  | nil => exact geometricLeaf s v D a
  | cons f t ih =>
    let prior := fun q : ℝ => fun i => a i + q*f.total (v i)
    have branch (q : ℝ) := ih (fun j hj => pos j (List.mem_cons_of_mem _ hj))
      (fun j hj => int j (List.mem_cons_of_mem _ hj)) (prior q)
    unfold Geometric at branch
    choose ε γ ep gp fit using branch
    obtain ⟨r,rp,cut,err⟩ := shrinkRadius ε γ ep gp (fun i => f.total (v i) - leading t (v i))
    obtain ⟨m,C,H,η,mp,g,frac⟩ := periodicGrid r rp
    obtain ⟨δ,dp,ds⟩ := commonSmall (fun i : Fin m => γ (C i.val)/2) (fun _ => half_pos (gp _))
    have gap (j : ℕ) : δ ≤ γ (Int.fract (periodLift m C j))/2 := by
      rw [frac]
      exact (ds ⟨_,Nat.mod_lt j mp⟩).le
    have all : ∀ᶠ L in atTop, ∀ j : Fin m, ∀ b, ∃ T,
        Fits s v D L b (ε (C j.val)) (γ (C j.val)) (prior (C j.val)) t T ∧ Geometry L t T :=
      eventually_all.mpr (fun j => fit (C j.val))
    refine ⟨min η (r 0),δ,lt_min g.pos (rp 0),dp,?_⟩
    filter_upwards [all,eventuallyReady g.pos D] with L good ready
    intro b
    have pick (j : ℕ) : ∃ T, Fits s v D L (b+periodLift m C j)
        (ε (Int.fract (periodLift m C j))) (γ (Int.fract (periodLift m C j)))
        (prior (Int.fract (periodLift m C j))) t T ∧ Geometry L t T := by
      rw [frac]
      exact good ⟨_,Nat.mod_lt j mp⟩ _
    choose F hF using pick
    exact ⟨_,fitsNode g ready d (pos f (by simp)) (int f (by simp)) cut err gap F (fun j => (hF j).1),
      .node ready.uniform (fun j => (hF j).2)⟩

end SpatialBarrier.Frame

end

/-! ### SortedComparison -/

section

open Real Filter Set

namespace SpatialBarrier.Frame

variable {S J : Type*} [Fintype S] [DecidableEq S] [Finite J]

def positiveCone (S : Type*) := {x : S → ℝ | ∀ i, 0 < x i}

omit [DecidableEq S] in
theorem openCone : IsOpen (positiveCone S) := by
  unfold positiveCone
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

omit [Fintype S] [DecidableEq S] in
theorem convexCone : Convex ℝ (positiveCone S) := by
  intro x p y q a b ha hb h i
  change 0 < a * x i + b * y i
  rcases ha.eq_or_lt with z|l
  · rw [← z,zero_mul,zero_add]
    exact mul_pos (by linarith) (q i)
  exact add_pos_of_pos_of_nonneg (mul_pos l (p i)) (mul_nonneg hb (q i).le)

theorem aboveRoot {x : S → ℝ} (p : x ∈ positiveCone S) (u : ∀ i, x i ≤ 1)
    {L ε : ℝ} (lp : 0 < L) (ep : 0 < ε) (l : List S) :
    Above x L 0 ε (suffixes l) := by
  cases l with
  | nil => trivial
  | cons i l =>
    rw [suffixes,Above]
    exact (sub_neg.mpr ep).trans_le (div_nonneg (neg_nonneg.mpr (log_nonpos (p i).le (u i))) lp.le)

noncomputable def castDirection (v : S → ℤ) := fun j => (v j : ℝ)

noncomputable def logScore (x : S → ℝ) (v : S → ℤ) := ∑ j, -log (x j) * (v j : ℝ)

theorem sortedComparison (l : List S) (nd : l.Nodup) (all : l.toFinset = Finset.univ)
    (v : J → S → ℤ) (B : ℝ) :
    ∃ (L : ℝ) (T : PriceTree (S → ℝ)), 0 < L ∧ T.Valid (positiveCone S) ∧
      ∀ x ∈ positiveCone S, (∀ i, x i ≤ 1) → l.Pairwise (fun i j => x j ≤ x i) →
      ∀ i, (0 < fderiv ℝ T.value x (castDirection (v i)) → B < logScore x (v i)) ∧
        L * fderiv ℝ T.value x (castDirection (v i)) ≤ logScore x (v i) + L := by
  have r := realizeFrames (positiveCone S) (fun i => castDirection (v i))
    (Fintype.card S) (by positivity) (suffixes l)
    (fun f h x hx => suffixPositive l f h x hx) (fun f h i => suffixInteger l f h (v i)) 0
  obtain ⟨ε,γ,ep,gp,ev⟩ := r
  obtain ⟨L,ok,lp,b⟩ := (ev.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (B/γ)))).exists
  obtain ⟨T,h⟩ := ok 0
  refine ⟨L,T,lp,h.1,?_⟩
  intro x p u ord i
  obtain ⟨y,hy,le⟩ := PriceTree.derivativeLeaf openCone T h.1 p (castDirection (v i))
  have rule := h.2.2 x p (suffixOrdered l x p ord) (aboveRoot p u lp ep l) i y hy
  have eq : L * score x (castDirection (v i)) L (suffixes l) 0 = logScore x (v i) := by
    rw [suffixScore l nd,all,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [sub_zero,← mul_assoc,mul_div_cancel₀ _ lp.ne']
      rfl
  simp only [Pi.zero_apply,zero_add] at rule
  constructor
  · intro pos
    have k := rule 0 (by simpa only [Int.cast_zero] using pos.trans_le le)
    rw [Int.cast_zero,zero_add] at k
    exact ((div_lt_iff₀ gp).mp b).trans_le ((mul_le_mul_of_nonneg_left k lp.le).trans_eq eq)
  have lt : ((⌈y⌉-1 : ℤ) : ℝ) < y := by
    rw [Int.cast_sub,Int.cast_one]
    linarith [Int.ceil_lt_add_one y]
  have k := rule _ lt
  rw [Int.cast_sub,Int.cast_one] at k
  have a : y ≤ score x (castDirection (v i)) L (suffixes l) 0 + 1 := by
    linarith only [k,gp,Int.le_ceil y]
  rw [← eq]
  nlinarith only [mul_le_mul_of_nonneg_left (le.trans a) lp.le]

end SpatialBarrier.Frame

end

/-! ### TieMean -/

section

open scoped ContDiff

namespace SpatialBarrier

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def partialPrice (L : (S → ℝ) →L[ℝ] ℝ) (i : S) := L (Pi.single i 1)

theorem sumPrice (L : (S → ℝ) →L[ℝ] ℝ) (x : S → ℝ) :
    L x = ∑ i, partialPrice L i * x i := by
  have eq : ∑ i, x i • (Pi.single i (1:ℝ)) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← eq,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

noncomputable def ties (x : S → ℝ) (i : S) := Finset.univ.filter fun j => x j = x i

noncomputable def tieMean (x y : S → ℝ) (i : S) :=
  ∑ j, if x i = x j then y j / ((ties x j).card : ℝ) else 0

omit [DecidableEq S] in
theorem tieSame (x y : S → ℝ) (i j : S) (h : x i = x j) : tieMean x y i = tieMean x y j := by
  simp only [tieMean,h]

omit [DecidableEq S] in
theorem tieCount (x : S → ℝ) (i : S) : ((ties x i).card : ℝ) ≠ 0 := by
  have h : i ∈ ties x i := by simp [ties]
  exact_mod_cast (Finset.card_pos.mpr ⟨i,h⟩).ne'

omit [DecidableEq S] in
theorem tieSelf (x : S → ℝ) : tieMean x x = x := by
  ext i
  unfold tieMean
  rw [← Finset.sum_filter]
  have eq (j) (h : j ∈ Finset.univ.filter (fun j => x i = x j)) :
      x j / ((ties x j).card : ℝ) = x i / ((ties x i).card : ℝ) := by
    simp only [ties,← (Finset.mem_filter.mp h).2]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul]
  have same : Finset.univ.filter (fun j => x i = x j) = ties x i := by
    ext j
    simp [ties,eq_comm]
  rw [same,mul_div_cancel₀ _ (tieCount x i)]

omit [DecidableEq S] in
theorem tieSmooth (x : S → ℝ) : ContDiff ℝ ∞ (tieMean x) := by
  apply contDiff_pi.mpr
  intro i
  unfold tieMean
  apply ContDiff.sum
  intro j _
  split <;> fun_prop

theorem tiePrice (x y : S → ℝ) (L : (S → ℝ) →L[ℝ] ℝ)
    (flat : ∀ i j, x i = x j → partialPrice L i = partialPrice L j) :
    L (tieMean x y) = L y := by
  rw [sumPrice,sumPrice L y]
  simp only [tieMean,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  have eq (i) (h : i ∈ ties x j) :
      partialPrice L i * (y j / ((ties x j).card : ℝ)) =
        partialPrice L j * (y j / ((ties x j).card : ℝ)) := by
    rw [flat i j (Finset.mem_filter.mp h).2]
  rw [show Finset.univ.filter (fun i => x i = x j) = ties x j from rfl,
    Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,mul_left_comm,
    mul_div_cancel₀ _ (tieCount x j)]

theorem permPrice (x y : S → ℝ) (L : (S → ℝ) →L[ℝ] ℝ)
    (flat : ∀ i j, x i = x j → partialPrice L i = partialPrice L j)
    (σ : Equiv.Perm S) (fix : x ∘ σ = x) : L (y ∘ σ) = L y := by
  rw [sumPrice,sumPrice L y,← Equiv.sum_comp σ (fun i => partialPrice L i * y i)]
  exact Finset.sum_congr rfl fun i _ => by rw [flat (σ i) i (congrFun fix i)]; rfl

end SpatialBarrier

end

/-! ### Descending -/

section

open Filter
open scoped ContDiff

namespace SpatialBarrier

variable {n : ℕ}

noncomputable def descending (x : Fin n → ℝ) := Tuple.sort (-x)

noncomputable def orderedPoint (x : Fin n → ℝ) := x ∘ descending x

theorem orderedAnti (x : Fin n → ℝ) : Antitone (orderedPoint x) := by
  intro i j h
  exact neg_le_neg_iff.mp (Tuple.monotone_sort (-x) h)

theorem orderedPerm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    orderedPoint (x ∘ σ) = orderedPoint x :=
  Tuple.unique_antitone (σ := (descending (x ∘ σ)).trans σ)
    (τ := descending x) (orderedAnti (x ∘ σ)) (orderedAnti x)

theorem orderStable (x : Fin n → ℝ) :
    ∀ᶠ y in nhds x, ∀ i j, x i < x j → y i < y j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases lt : x i < x j
  · exact ((isOpen_lt (continuous_apply i) (continuous_apply j)).eventually_mem lt).mono
      fun _ h _ => h
  exact Eventually.of_forall fun _ h => False.elim (lt h)

theorem descendingFix {x : Fin n → ℝ} (a : Antitone x) :
    ∀ᶠ y in nhds x, x ∘ descending y = x := by
  filter_upwards [orderStable x] with y hy
  apply Tuple.unique_antitone (τ := Equiv.refl _) _ a
  intro i j h
  exact le_of_not_gt fun l => (hy _ _ l).not_ge (orderedAnti y h)

theorem orderedContinuous {x : Fin n → ℝ} (a : Antitone x) :
    Tendsto orderedPoint (nhds x) (nhds x) := by
  apply tendsto_def.mpr
  intro s hs
  have every : ∀ᶠ y in nhds x, ∀ σ : Equiv.Perm (Fin n), x ∘ σ = x → y ∘ σ ∈ s := by
    refine eventually_all.mpr fun σ => ?_
    by_cases fix : x ∘ σ = x
    · have c : Continuous (fun y : Fin n → ℝ => y ∘ σ) := by unfold Function.comp; fun_prop
      have t := c.tendsto x
      change Tendsto _ _ (nhds (x ∘ σ)) at t
      rw [fix] at t
      exact (t.eventually hs).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (fix h)
  exact (every.and (descendingFix a)).mono fun y h => h.1 _ h.2

theorem meanAnti {x : Fin n → ℝ} (a : Antitone x) :
    ∀ᶠ y in nhds x, Antitone (tieMean x y) := by
  have lim := (tieSmooth x).continuous.tendsto x
  rw [tieSelf] at lim
  filter_upwards [lim.eventually (orderStable x)] with y h
  intro i j le
  rcases (a le).eq_or_lt with eq|lt
  · exact (tieSame x y j i eq).le
  exact (h j i lt).le

end SpatialBarrier

end

/-! ### TieChart -/

section

open Filter
open scoped ContDiff

namespace SpatialBarrier

open SpatialBarrier.Frame

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]


namespace PriceTree

theorem tangent {s : Set X} (hs : IsOpen s) (t : PriceTree X) (h : Valid s t)
    {x : X} (hx : x ∈ s) {y : X} (hy : y ∈ s) :
    value t y ≤ value t x + fderiv ℝ (value t) x (y-x) := by
  obtain ⟨W,sup,_⟩ := treeSupport t h hx
  have m : IsLocalMax (fun y => value t y - W y) x := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have l := sup y hy
    rw [map_sub] at l
    change value t y - W y ≤ value t x - W x
    linarith
  have d := ((smooth hs t h hx).differentiableAt (by simp)).hasFDerivAt
  have eq := sub_eq_zero.mp (m.hasFDerivAt_eq_zero (d.sub W.hasFDerivAt))
  rw [eq]
  exact sup y hy

end PriceTree

variable {n : ℕ} {x : Fin n → ℝ} {T : PriceTree (Fin n → ℝ)}

def FlatAt (T : PriceTree (Fin n → ℝ)) (x y : Fin n → ℝ) :=
  ∀ i j, x i = x j → partialPrice (fderiv ℝ T.value y) i = partialPrice (fderiv ℝ T.value y) j

theorem tieChart (v : T.Valid (positiveCone (Fin n))) (p : x ∈ positiveCone (Fin n))
    (a : Antitone x) (f : ∀ᶠ y in nhds x, Antitone y → FlatAt T x y) :
    (T.value ∘ orderedPoint) =ᶠ[nhds x] T.value ∘ tieMean x := by
  have t := (tieSmooth x).continuous.tendsto x
  rw [tieSelf] at t
  have e := f.and (show ∀ᶠ y in nhds x, y ∈ positiveCone (Fin n) from openCone.mem_nhds p)
  filter_upwards [(orderedContinuous a).eventually e,t.eventually e,meanAnti a,descendingFix a]
    with y hy hm am fix
  have eq (z) (h : FlatAt T x z) :
      fderiv ℝ T.value z (tieMean x y) = fderiv ℝ T.value z (orderedPoint y) :=
    (tiePrice x y _ h).trans (permPrice x y _ h _ fix).symm
  have u := T.tangent openCone v hy.2 hm.2
  have w := T.tangent openCone v hm.2 hy.2
  rw [map_sub,eq _ (hy.1 (orderedAnti y)),sub_self,add_zero] at u
  rw [map_sub,eq _ (hm.1 am),sub_self,add_zero] at w
  exact le_antisymm w u

end SpatialBarrier

end

/-! ### SmoothWall -/

section

open Filter
open scoped ContDiff

namespace SpatialBarrier
open SpatialBarrier.Frame

variable {n : ℕ} {x : Fin n → ℝ} {T : PriceTree (Fin n → ℝ)}

theorem smoothWall (v : T.Valid (positiveCone (Fin n))) (p : x ∈ positiveCone (Fin n))
    (a : Antitone x) (f : ∀ᶠ y in nhds x, Antitone y → FlatAt T x y) :
    ContDiffAt ℝ ∞ (T.value ∘ orderedPoint) x ∧
    fderiv ℝ (T.value ∘ orderedPoint) x = fderiv ℝ T.value x := by
  have c : ContDiffAt ℝ ∞ T.value (tieMean x x) := by
    rw [tieSelf]
    exact PriceTree.smooth openCone T v p
  have s := (c.comp x (tieSmooth x).contDiffAt).congr_of_eventuallyEq (tieChart v p a f)
  refine ⟨s,?_⟩
  let L := fderiv ℝ T.value x
  have m : IsLocalMax (fun y => (T.value ∘ orderedPoint) y - L y) x := by
    filter_upwards [tieChart v p a f,(tieSmooth x).continuous.continuousAt.preimage_mem_nhds
      (openCone.mem_nhds (show tieMean x x ∈ positiveCone (Fin n) by rwa [tieSelf]))] with y e h
    have b := T.tangent openCone v p h
    have fix : orderedPoint x = x := (descendingFix a).self_of_nhds
    change T.value (tieMean x y) ≤ T.value x + L (tieMean x y - x) at b
    rw [map_sub,tiePrice x y L (f.self_of_nhds a)] at b
    change (T.value ∘ orderedPoint) y - L y ≤ T.value (orderedPoint x) - L x
    rw [e,fix,Function.comp_apply]
    linarith
  exact sub_eq_zero.mp (m.hasFDerivAt_eq_zero
    ((s.differentiableAt (by simp)).hasFDerivAt.sub L.hasFDerivAt))

end SpatialBarrier

end

/-! ### GapRule -/

section

open Filter Real
namespace SpatialBarrier
open SpatialBarrier.Frame

variable {n : ℕ} {x : Fin n → ℝ} {T : PriceTree (Fin n → ℝ)}

def SmallPoint (x : Fin n → ℝ) := x ∈ positiveCone (Fin n) ∧ ∀ i, x i < 1

theorem SmallPoint.near (p : SmallPoint x) : ∀ᶠ y in nhds x, SmallPoint y := by
  have u : ∀ᶠ y in nhds x, ∀ i, y i < 1 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_lt
      continuousAt_const (p.2 i)
  exact (show ∀ᶠ y in nhds x, y ∈ positiveCone (Fin n) from openCone.mem_nhds p.1).and u

def GapRule (T : PriceTree (Fin n → ℝ)) :=
  ∀ y, SmallPoint y → Antitone y → ∀ i j,
    partialPrice (fderiv ℝ T.value y) j < partialPrice (fderiv ℝ T.value y) i →
    1 < log (y j) - log (y i)

theorem GapRule.mono (g : GapRule T) (p : SmallPoint x) (a : Antitone x) :
    Monotone (partialPrice (fderiv ℝ T.value x)) := by
  intro i j ij
  exact le_of_not_gt fun h => by linarith [g x p a i j h,log_le_log (p.1 j) (a ij)]

theorem GapRule.flat (g : GapRule T) (p : SmallPoint x) :
    ∀ᶠ y in nhds x, Antitone y → FlatAt T x y := by
  have e : ∀ᶠ y in nhds x, ∀ i j, x i = x j → log (y j) - log (y i) < 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases eq : x i = x j
    · have c (k) : ContinuousAt (fun y : Fin n → ℝ => log (y k)) x :=
        (continuous_apply k).continuousAt.log (p.1 k).ne'
      have l : log (x j) - log (x i) < 1 := by simp [eq]
      exact (((c j).sub (c i)).eventually_lt continuousAt_const l).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (eq h)
  filter_upwards [p.near,e] with y q h
  intro a i j eq
  exact le_antisymm (le_of_not_gt fun l => (g y q a i j l).not_ge (h i j eq).le)
    (le_of_not_gt fun l => (g y q a j i l).not_ge (h j i eq.symm).le)

end SpatialBarrier

end

/-! ### SmoothSorted -/

section

open scoped ContDiff
namespace SpatialBarrier
open SpatialBarrier.Frame

variable {n : ℕ} {x : Fin n → ℝ} {T : PriceTree (Fin n → ℝ)}

noncomputable def shuffle (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)

theorem SmallPoint.ordered (p : SmallPoint x) : SmallPoint (orderedPoint x) :=
  ⟨fun i => p.1 (descending x i),fun i => p.2 (descending x i)⟩

theorem smoothSorted (v : T.Valid (positiveCone (Fin n))) (g : GapRule T) (p : SmallPoint x) :
    ContDiffAt ℝ ∞ (T.value ∘ orderedPoint) x ∧
    fderiv ℝ (T.value ∘ orderedPoint) x =
      (fderiv ℝ T.value (orderedPoint x)).comp (shuffle (descending x)) := by
  let σ := descending x
  let F := T.value ∘ orderedPoint
  have eq : F ∘ shuffle σ = F := funext fun y => congrArg T.value (orderedPerm y σ)
  obtain ⟨s,d⟩ := smoothWall v p.ordered.1 (orderedAnti x) (g.flat p.ordered)
  change ContDiffAt ℝ ∞ F (shuffle σ x) at s
  have c := s.comp x (shuffle σ).contDiff.contDiffAt
  rw [eq] at c
  refine ⟨c,?_⟩
  have h := ((s.differentiableAt (by simp)).hasFDerivAt.comp x (shuffle σ).hasFDerivAt).fderiv
  rw [eq] at h
  exact h.trans (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L.comp (shuffle σ)) d)

end SpatialBarrier

end

/-! ### SortedTangent -/

section

namespace SpatialBarrier
open SpatialBarrier.Frame
variable {n : ℕ} {x : Fin n → ℝ} {T : PriceTree (Fin n → ℝ)}

theorem minPrice (L : (Fin n → ℝ) →L[ℝ] ℝ) (m : Monotone (partialPrice L))
    (y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    L (orderedPoint y) ≤ L (shuffle σ y) := by
  have h := (m.antivary (orderedAnti y)).sum_mul_le_sum_mul_comp_perm
    (σ := σ.trans (descending y).symm)
  rw [sumPrice,sumPrice L (shuffle σ y)]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  change _ * y (descending y ((descending y).symm (σ i))) = _ * y (σ i)
  rw [Equiv.apply_symm_apply]

theorem sortedTangent (v : T.Valid (positiveCone (Fin n))) (g : GapRule T)
    (p : SmallPoint x) {y} (q : SmallPoint y) :
    (T.value ∘ orderedPoint) y ≤ (T.value ∘ orderedPoint) x +
      fderiv ℝ (T.value ∘ orderedPoint) x (y-x) := by
  rw [(smoothSorted v g p).2,ContinuousLinearMap.comp_apply,map_sub,map_sub]
  have b := T.tangent openCone v p.ordered.1 q.ordered.1
  rw [map_sub] at b
  exact b.trans (add_le_add le_rfl (sub_le_sub (minPrice _ (g.mono p.ordered (orderedAnti x)) y (descending x)) le_rfl))

theorem convexSmall : Convex ℝ {x : Fin n → ℝ | SmallPoint x} := by
  intro x p y q a b ha hb eq
  refine ⟨convexCone p.1 q.1 ha hb eq,?_⟩
  intro i
  change a * x i + b * y i < 1
  rcases ha.eq_or_lt with z|l
  · rw [← z,zero_mul,zero_add,show b = 1 by linarith,one_mul]
    exact q.2 i
  nlinarith only [eq,mul_lt_mul_of_pos_left (p.2 i) l,mul_le_mul_of_nonneg_left (q.2 i).le hb]

theorem sortedConcave (v : T.Valid (positiveCone (Fin n))) (g : GapRule T) :
    ConcaveOn ℝ {x | SmallPoint x} (T.value ∘ orderedPoint) := by
  refine ⟨convexSmall,?_⟩
  intro x hx y hy a b ha hb eq
  let z := a • x + b • y
  let W := fderiv ℝ (T.value ∘ orderedPoint) z
  have sup := fun w (hw : SmallPoint w) => sortedTangent v g (convexSmall hx hy ha hb eq) hw
  have u := mul_le_mul_of_nonneg_left (sup x hx) ha
  have v := mul_le_mul_of_nonneg_left (sup y hy) hb
  rw [map_sub] at u v
  have l : a * W x + b * W y = W z := by simp [z]
  have k := congrArg (fun r => r*((T.value ∘ orderedPoint) z - W z)) eq
  change a * (T.value ∘ orderedPoint) x + b * (T.value ∘ orderedPoint) y ≤ (T.value ∘ orderedPoint) z
  change a * (T.value ∘ orderedPoint) x ≤ a * ((T.value ∘ orderedPoint) z + (W x - W z)) at u
  change b * (T.value ∘ orderedPoint) y ≤ b * ((T.value ∘ orderedPoint) z + (W y - W z)) at v
  linarith only [u,v,l,k]

end SpatialBarrier

end

/-! ### PermutedComparison -/

section

namespace SpatialBarrier.Frame
open Real
variable {n : ℕ}

def gapDirection (i j : Fin n) : Fin n → ℤ := Pi.single i 1 - Pi.single j 1

theorem gapEvaluation (L : (Fin n → ℝ) →L[ℝ] ℝ) (i j : Fin n) :
    L (castDirection (gapDirection i j)) = partialPrice L i - partialPrice L j := by
  unfold partialPrice
  rw [← map_sub]
  congr 1
  ext k
  simp [castDirection,gapDirection,Pi.single_apply]

theorem gapScore (x : Fin n → ℝ) (i j : Fin n) :
    logScore x (gapDirection i j) = log (x j) - log (x i) := by
  simp [logScore,gapDirection,Pi.single_apply,mul_sub,Finset.sum_sub_distrib]
  ring

theorem sortedRange {x : Fin n → ℝ} (a : Antitone x) :
    (List.finRange n).Pairwise (fun i j => x j ≤ x i) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij
  apply a
  simp [Fin.le_def,ij.le]

theorem scorePerm (x : Fin n → ℝ) (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    logScore (x ∘ σ) (v ∘ σ) = logScore x v :=
  Equiv.sum_comp σ (fun i => -log (x i) * (v i : ℝ))


variable {J : Type*} [Finite J]

def enlarged (v : J → Fin n → ℤ) :
    (Fin n × Fin n) ⊕ (Equiv.Perm (Fin n) × J) → Fin n → ℤ
  | .inl (i,j) => gapDirection i j
  | .inr (σ,i) => v i ∘ σ

theorem permutedComparison (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L : ℝ) (T : PriceTree (Fin n → ℝ)), 0 < L ∧ T.Valid (positiveCone (Fin n)) ∧
      GapRule T ∧ ∀ x, SmallPoint x → ∀ i,
      (0 < fderiv ℝ (T.value ∘ orderedPoint) x (castDirection (v i)) → B < logScore x (v i)) ∧
      L * fderiv ℝ (T.value ∘ orderedPoint) x (castDirection (v i)) ≤ logScore x (v i) + L := by
  obtain ⟨L,T,lp,h,k⟩ := sortedComparison (List.finRange n) (List.nodup_finRange n)
    (List.toFinset_finRange n) (enlarged v) (max 1 B)
  have g : GapRule T := by
    intro y p a i j lt
    have r := (k y p.1 (fun l => (p.2 l).le) (sortedRange a) (.inl (i,j))).1
    simp only [enlarged,gapEvaluation,gapScore] at r
    exact (le_max_left 1 B).trans_lt (r (sub_pos.mpr lt))
  refine ⟨L,T,lp,h,g,?_⟩
  intro x p i
  rw [(smoothSorted h g p).2,ContinuousLinearMap.comp_apply]
  have r := k (orderedPoint x) p.ordered.1 (fun l => (p.ordered.2 l).le)
    (sortedRange (orderedAnti x)) (.inr (descending x,i))
  change (0 < fderiv ℝ T.value (orderedPoint x) (castDirection (v i ∘ descending x)) →
    max 1 B < logScore (x ∘ descending x) (v i ∘ descending x)) ∧
    L * fderiv ℝ T.value (orderedPoint x) (castDirection (v i ∘ descending x)) ≤
      logScore (x ∘ descending x) (v i ∘ descending x) + L at r
  rw [scorePerm] at r
  exact ⟨fun u => (le_max_right 1 B).trans_lt (r.1 u),r.2⟩

end SpatialBarrier.Frame

end

/-! ### FirstOrder -/

section

open scoped ContDiff

namespace SpatialBarrier.Frame

variable {n : ℕ} {J : Type*} [Finite J]

def signedList (v : J → Fin n → ℤ) : (J ⊕ Fin n) ⊕ (J ⊕ Fin n) → Fin n → ℤ :=
  let w : J ⊕ Fin n → Fin n → ℤ := Sum.elim v (fun i => Pi.single i 1)
  Sum.elim w (fun j => -w j)

theorem firstOrder (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L : ℝ) (G : (Fin n → ℝ) → ℝ), 0 < L ∧
    (∀ x σ, G (x ∘ (σ : Equiv.Perm (Fin n))) = G x) ∧
    ConcaveOn ℝ {x | SmallPoint x} G ∧
    ∀ x, SmallPoint x → 0 ≤ G x ∧ ContDiffAt ℝ ∞ G x ∧
      (∀ i, |partialPrice (fderiv ℝ G x) i + Real.log (x i)| ≤ L) ∧
      (∀ i, (0 < fderiv ℝ G x (castDirection (v i)) → B < logScore x (v i)) ∧
        |fderiv ℝ G x (castDirection (v i)) - logScore x (v i)| ≤ L) := by
  obtain ⟨L,T,lp,h,g,k⟩ := permutedComparison (signedList v) B
  let F := T.value ∘ orderedPoint
  refine ⟨L,L • F,lp,fun x σ => ?_,(sortedConcave h g).smul lp.le,?_⟩
  · change L * T.value (orderedPoint (x ∘ σ)) = L * T.value (orderedPoint x)
    rw [orderedPerm]
  intro x p
  have c : ContDiffAt ℝ ∞ F x := (smoothSorted h g p).1
  have d : fderiv ℝ (L • F) x = L • fderiv ℝ F x :=
    ((c.differentiableAt (by simp)).hasFDerivAt.const_smul L).fderiv
  refine ⟨mul_nonneg lp.le (T.bounds h p.ordered.1).1,contDiffAt_const.smul c,?_⟩
  rw [d]
  let w : J ⊕ Fin n → Fin n → ℤ := Sum.elim v (fun i => Pi.single i 1)
  have both (j) : |L * fderiv ℝ F x (castDirection (w j)) - logScore x (w j)| ≤ L := by
    have r : L * fderiv ℝ F x (castDirection (w j)) ≤ logScore x (w j) + L := (k x p (.inl j)).2
    have s : L * fderiv ℝ F x (castDirection (-w j)) ≤ logScore x (-w j) + L := (k x p (.inr j)).2
    have a : castDirection (-w j) = -castDirection (w j) := by ext; simp [castDirection]
    have b : logScore x (-w j) = -logScore x (w j) := by
      simp only [logScore,Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
    rw [a,b,map_neg] at s
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  constructor
  · intro i
    have a : castDirection (w (.inr i)) = Pi.single i 1 := by
      ext; simp [w,castDirection,Pi.single_apply]
    have b : logScore x (w (.inr i)) = -Real.log (x i) := by simp [w,logScore,Pi.single_apply]
    have r := both (.inr i)
    rw [a,b,sub_neg_eq_add] at r
    exact r
  intro i
  refine ⟨fun pos => (k x p (.inl (.inl i))).1 ?_,both (.inl i)⟩
  exact pos_of_mul_pos_right pos lp.le

end SpatialBarrier.Frame

end

/-! ### BranchSlope -/

section

namespace SpatialBarrier.PriceTree
open SpatialBarrier.Frame
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v : X} {s : Set X} {T : PriceTree X} {t : List (Frame X)} {L : ℝ}

def Spread (x v : X) (T : PriceTree X) :=
  ∀ a b, LeafSlope x v T a → LeafSlope x (-v) T b → a + b ≤ 2

theorem silent (geom : Geometry L t T) (z : ∀ f ∈ t, f.total v = 0)
    {a : ℝ} (h : LeafSlope x v T a) : a = 0 := by
  induction geom generalizing a with
  | leaf => exact h
  | @node f t c E l u F gap next ih =>
    rw [LeafSlope] at h
    obtain ⟨j,_,b,bh,rfl⟩ := h
    rw [z f (by simp),mul_zero,zero_add]
    exact ih j (fun r hr => z r (List.mem_cons_of_mem _ hr)) bh

variable {Y : X →L[ℝ] ℝ} {c E : ℕ → ℝ} {l u : ℝ} {F : ℕ → PriceTree X}

theorem Spread.child (p : Spread x v (.node Y c E l u F)) {j} (h : Eligible c E (Y x) j) :
    Spread x v (F j) := by
  intro a b ha hb
  have r := p (c j*Y v+a) (c j*Y (-v)+b) (by rw [LeafSlope]; exact ⟨j,h,a,ha,rfl⟩)
    (by rw [LeafSlope]; exact ⟨j,h,b,hb,rfl⟩)
  rw [map_neg] at r
  linarith

noncomputable def branch (Y : X →L[ℝ] ℝ) (c : ℕ → ℝ) (F : ℕ → PriceTree X) (j : ℕ) :=
  fun y => c j * Y y + value (F j) y

theorem branchSlope (hs : IsOpen s) (p : x ∈ s) (ok : ∀ j, Valid s (F j))
    (Y : X →L[ℝ] ℝ) (c : ℕ → ℝ) (j : ℕ) (v : X) :
    fderiv ℝ (branch Y c F j) x v = c j * Y v + fderiv ℝ (value (F j)) x v := by
  have d := ((smooth hs _ (ok j) p).differentiableAt (by simp)).hasFDerivAt
  have h := ((Y.hasFDerivAt.const_smul (c j)).add d).fderiv
  exact congrArg (fun A : X →L[ℝ] ℝ => A v) h

theorem branchLeaf (hs : IsOpen s) (p : x ∈ s) (ok : ∀ j, Valid s (F j))
    {j} (h : Eligible c E (Y x) j) (l u : ℝ) (v : X) :
    ∃ a, LeafSlope x v (.node Y c E l u F) a ∧ fderiv ℝ (branch Y c F j) x v ≤ a := by
  obtain ⟨b,hb,le⟩ := derivativeLeaf hs _ (ok j) p v
  refine ⟨c j*Y v+b,?_,?_⟩
  · rw [LeafSlope]
    exact ⟨j,h,b,hb,rfl⟩
  rw [branchSlope hs p ok]
  exact add_le_add le_rfl le

end SpatialBarrier.PriceTree

end

/-! ### BlendSlope -/

section

open Real
open scoped ContDiff
namespace SpatialBarrier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b : X → ℝ} {x : X} {E F : ℝ}

theorem along {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : X → B} (x v : X) (h : DifferentiableAt ℝ f x) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 := by
  have l : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) l (by simp)

theorem alongArg (da : DifferentiableAt ℝ a x) (db : DifferentiableAt ℝ b x) (v : X) (E F : ℝ) :
    HasDerivAt (fun r : ℝ => switchArg (a (x + r • v)) (b (x + r • v)) E F)
      ((fderiv ℝ a x v - fderiv ℝ b x v)/(E-F)) 0 :=
  (((along x v da).sub (along x v db)).div_const (E-F)).add_const 2

theorem blendSlope (ca : ContDiffAt ℝ ∞ a x) (cb : ContDiffAt ℝ ∞ b x) (h : F < E) (v : X) :
    fderiv ℝ (fun y => nodeBlend (a y) (b y) E F) x v =
      fderiv ℝ a x v - smoothTransition (switchArg (a x) (b x) E F) *
        (fderiv ℝ a x v - fderiv ℝ b x v) := by
  have c : ContDiffAt ℝ ∞ (fun y => nodeBlend (a y) (b y) E F) x := by
    unfold nodeBlend switchArg
    have hs := switchSmooth
    fun_prop
  have da := ca.differentiableAt (by simp)
  have db := cb.differentiableAt (by simp)
  have r := (switchDeriv _).comp (0:ℝ) (alongArg da db v E F)
  have t := ((along x v da).add_const ((1 + switchPlus 1)*E)).sub (r.const_mul (E-F))
  have eq := (along x v (c.differentiableAt (by simp))).unique t
  rw [eq,zero_smul,add_zero,mul_left_comm (E-F),mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]

end SpatialBarrier

end

/-! ### BlendHessian -/

section

open Real Filter
open scoped ContDiff
namespace SpatialBarrier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b : X → ℝ} {x : X} {E F : ℝ}

theorem alongSlope (ca : ContDiffAt ℝ ∞ a x) (v w : X) :
    HasDerivAt (fun r : ℝ => fderiv ℝ a (x + r • v) w) (fderiv ℝ (fderiv ℝ a) x v w) 0 := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ a) x := ca.fderiv_right (by decide)
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (along x v (h.differentiableAt (by decide)))

theorem blendHessian (ea : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ a y)
    (eb : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ b y) (h : F < E) (v w : X) :
    fderiv ℝ (fderiv ℝ (fun y => nodeBlend (a y) (b y) E F)) x v w =
      (1-smoothTransition (switchArg (a x) (b x) E F)) * fderiv ℝ (fderiv ℝ a) x v w +
      smoothTransition (switchArg (a x) (b x) E F) * fderiv ℝ (fderiv ℝ b) x v w -
      deriv smoothTransition (switchArg (a x) (b x) E F) *
        ((fderiv ℝ a x v - fderiv ℝ b x v)/(E-F)) * (fderiv ℝ a x w - fderiv ℝ b x w) := by
  have ca := ea.self_of_nhds
  have cb := eb.self_of_nhds
  have c : ContDiffAt ℝ ∞ (fun y => nodeBlend (a y) (b y) E F) x := by
    unfold nodeBlend switchArg
    have hs := switchSmooth
    fun_prop
  have ds : Differentiable ℝ smoothTransition := (show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable (by simp)
  have r := (ds _).hasDerivAt.comp (0:ℝ) (alongArg (ca.differentiableAt (by simp))
    (cb.differentiableAt (by simp)) v E F)
  have A := alongSlope ca v w
  have d := A.sub (r.mul (A.sub (alongSlope cb v w)))
  have l : Tendsto (fun t : ℝ => x + t • v) (nhds 0) (nhds x) := by
    have u : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using u.tendsto 0
  have eq := d.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
      fderiv ℝ (fun y => nodeBlend (a y) (b y) E F) (x + t • v) w)
    ((l.eventually (ea.and eb)).mono fun _ p => blendSlope p.1 p.2 h w)
  rw [(alongSlope c v w).unique eq]
  simp only [Function.comp_apply,Pi.sub_apply,zero_smul,add_zero]
  ring

end SpatialBarrier

end

/-! ### WeightedMix -/

section

open Real
namespace SpatialBarrier

theorem correctionBound {d E F M C A B t : ℝ} (dp : 0 < d) (ep : 0 < E)
    (small : F ≤ E/4) (mp : 0 ≤ M) (cp : 0 ≤ C) (bound : |deriv smoothTransition t| ≤ C)
    (mix : 0 < smoothTransition t → smoothTransition t < 1 →
      A = 0 ∨ B = 0 ∨ (|A| ≤ 2 ∧ |B| ≤ 2 ∧ d*M ≤ 9*E/4)) :
    M * |deriv smoothTransition t * (A / (E-F)) * B| ≤ 12*C/d := by
  have p : 0 ≤ 12*C/d := by positivity
  rcases (smoothTransition.nonneg t).eq_or_lt with z|l
  · simpa [inactiveSwitch (x := t) (.inl z.symm)] using p
  rcases (smoothTransition.le_one t).eq_or_lt with z|r
  · simpa [inactiveSwitch (x := t) (.inr z)] using p
  rcases mix l r with z|z|⟨a,b,m⟩
  · simpa [z] using p
  · simpa [z] using p
  have q : 0 < E-F := by linarith
  rw [abs_mul,abs_mul,abs_div,abs_of_pos q]
  have u := mul_le_mul bound (div_le_div_of_nonneg_right a q.le) (by positivity) cp
  have v := mul_le_mul u b (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left v mp).trans ?_
  have w : d*M ≤ 3*(E-F) := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left w cp]

theorem weightedMix {M H K r a b z : ℝ} (mp : 0 ≤ M) (lp : 0 ≤ r) (rp : r ≤ 1)
    (ah : r < 1 → M*|a| ≤ H) (bh : 0 < r → M*|b| ≤ H) (zh : M*|z| ≤ K) :
    M * |(1-r)*a + r*b - z| ≤ H + K := by
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) mp).trans ?_
  rw [mul_add]
  refine add_le_add ?_ zh
  rcases lp.eq_or_lt with h|l
  · subst r
    simpa using ah zero_lt_one
  rcases rp.eq_or_lt with h|u
  · subst r
    simpa using bh zero_lt_one
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) mp).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg lp,abs_of_nonneg (sub_nonneg.mpr rp)]
  linarith only [mul_le_mul_of_nonneg_left (ah u) (sub_nonneg.mpr rp),
    mul_le_mul_of_nonneg_left (bh l) lp]

end SpatialBarrier

end

/-! ### BranchHessian -/

section

open Filter
open scoped ContDiff
namespace SpatialBarrier.PriceTree
open SpatialBarrier.Frame
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v : X} {s : Set X} {T : PriceTree X} {t : List (Frame X)} {L : ℝ}
variable {Y : X →L[ℝ] ℝ} {c E : ℕ → ℝ} {l u : ℝ} {F : ℕ → PriceTree X}


variable {i j : ℕ}

theorem branchDistance (hs : IsOpen s) (p : x ∈ s) (ok : ∀ j, Valid s (F j))
    (sp : Spread x v (.node Y c E l u F)) (a : Eligible c E (Y x) i) (b : Eligible c E (Y x) j) :
    |fderiv ℝ (branch Y c F i) x v - fderiv ℝ (branch Y c F j) x v| ≤ 2 := by
  have cmp (m n) (hm : Eligible c E (Y x) m) (hn : Eligible c E (Y x) n) :
      fderiv ℝ (branch Y c F m) x v - fderiv ℝ (branch Y c F n) x v ≤ 2 := by
    obtain ⟨r,hr,lr⟩ := branchLeaf hs p ok hm l u v
    obtain ⟨t,ht,lt⟩ := branchLeaf hs p ok hn l u (-v)
    rw [map_neg] at lt
    linarith only [lr,lt,sp r t hr ht]
  exact abs_sub_le_iff.mpr ⟨cmp i j a b,cmp j i b a⟩

theorem silentBranch (hs : IsOpen s) (p : x ∈ s) (ok : ∀ j, Valid s (F j))
    (geom : Geometry L t (.node Y c E l u F)) (z : ∀ f ∈ t, f.total v = 0)
    (a : Eligible c E (Y x) i) :
    fderiv ℝ (branch Y c F i) x v = 0 := by
  obtain ⟨r,hr,lr⟩ := branchLeaf hs p ok a l u v
  obtain ⟨b,hb,lb⟩ := branchLeaf hs p ok a l u (-v)
  rw [map_neg] at lb
  have nz : ∀ f ∈ t, f.total (-v) = 0 := fun f hf => by rw [map_neg,z f hf,neg_zero]
  linarith only [lr,lb,silent geom z hr,silent geom nz hb]

theorem branchHessian (hs : IsOpen s) (p : x ∈ s) (ok : ∀ j, Valid s (F j))
    (Y : X →L[ℝ] ℝ) (c : ℕ → ℝ) (j : ℕ) :
    fderiv ℝ (fderiv ℝ (branch Y c F j)) x = fderiv ℝ (fderiv ℝ (value (F j))) x := by
  have eq : fderiv ℝ (branch Y c F j) =ᶠ[nhds x]
      fun y => c j • Y + fderiv ℝ (value (F j)) y := by
    filter_upwards [hs.mem_nhds p] with y hy
    exact ContinuousLinearMap.ext (branchSlope hs hy ok Y c j)
  have h : ContDiffAt ℝ 1 (fderiv ℝ (value (F j))) x :=
    (smooth hs _ (ok j) p).fderiv_right (by decide)
  exact eq.fderiv_eq.trans (((h.differentiableAt (by decide)).hasFDerivAt.const_add _).fderiv)

end SpatialBarrier.PriceTree

end

/-! ### TreeHessian -/

section

open Filter Real
open scoped ContDiff
namespace SpatialBarrier.PriceTree
open SpatialBarrier.Frame
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v w : X} {s : Set X} {T : PriceTree X} {t : List (Frame X)} {L M C : ℝ}

theorem treeHessian (hs : IsOpen s) (p : x ∈ s) (cp : 0 ≤ C)
    (cb : ∀ z, |deriv smoothTransition z| ≤ C) (mp : 0 ≤ M)
    (geom : Geometry L t T) (ok : T.Valid s) (sh : Sheltered x v w M t)
    (sv : Spread x v T) (sw : Spread x w T) :
    M * |fderiv ℝ (fderiv ℝ T.value) x v w| ≤ (t.length : ℝ) * (12*C/exp (-L)) := by
  induction geom with
  | leaf => simp [value]
  | @node a t c E l u F gap next ih =>
    rw [Valid] at ok
    obtain ⟨g,_,pos,sc,hF⟩ := ok
    rw [Sheltered] at sh
    let Y := a.total
    let R := fun y j => value (F j) y
    have b (y) (hy : y ∈ s) (j) : 0 ≤ R y j ∧ R y j ≤ E j/4 := by
      have h := bounds _ (hF j) hy
      exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_right (sc j) (by norm_num))⟩
    obtain ⟨k,act⟩ := g.active (pos x p)
    have eq : value (.node Y c E l u F) =ᶠ[nhds x]
        fun y => nodeBlend (branch Y c F k y) (branch Y c F (k+1) y) (E k) (E (k+1)) := by
      rw [value]
      exact g.localPair Y R x (pos x p) Y.continuous.continuousAt
        (Eventually.mono (hs.mem_nhds p) b) act
    have sm (j) : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ (branch Y c F j) y := by
      filter_upwards [hs.mem_nhds p] with y hy
      exact (contDiffAt_const.mul Y.contDiff.contDiffAt).add (smooth hs _ (hF j) hy)
    have he : fderiv ℝ (fderiv ℝ (value (.node Y c E l u F))) x =
        fderiv ℝ (fderiv ℝ (fun y => nodeBlend (branch Y c F k y)
          (branch Y c F (k+1) y) (E k) (E (k+1)))) x := eq.fderiv.fderiv_eq
    rw [he,blendHessian (sm k) (sm (k+1)) (g.decay k),branchHessian hs p hF,
      branchHessian hs p hF,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    obtain ⟨left,right⟩ := g.eligible (fun i => (b x p i).1) (fun i => (b x p i).2) act
    refine weightedMix mp (smoothTransition.nonneg _) (smoothTransition.le_one _)
      (fun r => ih k (hF k) sh.2 (sv.child (left r)) (sw.child (left r)))
      (fun r => ih (k+1) (hF _) sh.2 (sv.child (right r)) (sw.child (right r))) ?_
    refine correctionBound (exp_pos _) (g.pos k) (g.small k) mp cp (cb _) ?_
    intro r q
    have A := left q
    have B := right r
    have G : Geometry L (a::t) (.node a.total c E l u F) := .node gap next
    rcases sh.1 with h|z|z
    · refine .inr (.inr ⟨branchDistance hs p hF sv A B,branchDistance hs p hF sw A B,?_⟩)
      exact (mul_le_mul (gap.trans (g.lower k)) h mp (g.lp.le.trans (g.lower k))).trans
        (B.2 k (Nat.lt_succ_self _))
    · exact .inl (sub_eq_zero.mpr ((silentBranch hs p hF G z A).trans (silentBranch hs p hF G z B).symm))
    exact .inr (.inl (sub_eq_zero.mpr ((silentBranch hs p hF G z A).trans
      (silentBranch hs p hF G z B).symm)))

end SpatialBarrier.PriceTree

end

/-! ### LeafComparison -/

section

open Real Filter
namespace SpatialBarrier.Frame

variable {S J : Type*} [Fintype S] [DecidableEq S] [Finite J]

theorem leafComparison (l : List S) (nd : l.Nodup) (all : l.toFinset = Finset.univ)
    (v : J → S → ℤ) (B : ℝ) :
    ∃ (L : ℝ) (T : PriceTree (S → ℝ)), 0 < L ∧ T.Valid (positiveCone S) ∧ Geometry L (suffixes l) T ∧
      ∀ x ∈ positiveCone S, (∀ i, x i ≤ 1) → l.Pairwise (fun i j => x j ≤ x i) →
      ∀ i y, PriceTree.LeafSlope x (castDirection (v i)) T y → (0 < y → B < logScore x (v i)) ∧
        L * y ≤ logScore x (v i) + L := by
  have r := realizeGeometry (positiveCone S) (fun i => castDirection (v i))
    (Fintype.card S) (by positivity) (suffixes l)
    (fun f h x hx => suffixPositive l f h x hx) (fun f h i => suffixInteger l f h (v i)) 0
  obtain ⟨ε,γ,ep,gp,ev⟩ := r
  obtain ⟨L,ok,lp,b⟩ := (ev.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (B/γ)))).exists
  obtain ⟨T,h,geo⟩ := ok 0
  refine ⟨L,T,lp,h.1,geo,?_⟩
  intro x p u ord i y hy
  have rule := h.2.2 x p (suffixOrdered l x p ord) (aboveRoot p u lp ep l) i y hy
  have eq : L * score x (castDirection (v i)) L (suffixes l) 0 = logScore x (v i) := by
    rw [suffixScore l nd,all,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [sub_zero,← mul_assoc,mul_div_cancel₀ _ lp.ne']
      rfl
  simp only [Pi.zero_apply,zero_add] at rule
  constructor
  · intro pos
    have k := rule 0 (by simpa only [Int.cast_zero] using pos)
    rw [Int.cast_zero,zero_add] at k
    exact ((div_lt_iff₀ gp).mp b).trans_le ((mul_le_mul_of_nonneg_left k lp.le).trans_eq eq)
  have lt : ((⌈y⌉-1 : ℤ) : ℝ) < y := by
    rw [Int.cast_sub,Int.cast_one]
    linarith [Int.ceil_lt_add_one y]
  have k := rule _ lt
  rw [Int.cast_sub,Int.cast_one] at k
  have a : y ≤ score x (castDirection (v i)) L (suffixes l) 0 + 1 := by
    linarith only [k,gp,Int.le_ceil y]
  rw [← eq]
  nlinarith only [mul_le_mul_of_nonneg_left a lp.le]

end SpatialBarrier.Frame

end
