module

/- Adapted from spatial-global-attractor, Spatial/Part03.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SpatialRelaxation.SelectorJets

@[expose] public section

/-! ### CountSpeed -/

section

open MeasureTheory Filter Set Topology
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

theorem countSpeed {r : ℝ → ι → ℝ≥0} {d : ℝ → ι → ℝ}
    {F H : ℝ → (ι → ℕ) → ℝ} {a C B : ℝ}
    (cd : ∀ i, ContinuousAt (fun z => d z i) a)
    (ev : ∀ᶠ y in 𝓝 a,
      (∀ i, HasDerivAt (fun z => (r z i : ℝ)) (d y i) y) ∧
      (∀ m, HasDerivAt (fun z => F z m) (H y m) y) ∧
      (∀ m, |F y m| ≤ C) ∧ (∀ m, |H y m| ≤ B)) :
    DifferentiableAt ℝ (fun y => ∫ m, F y m ∂countsLaw (r y)) a ∧
    |deriv (fun y => ∫ m, F y m ∂countsLaw (r y)) a| ≤
      (∑ i, |d a i| * (C+C)) + B := by
  classical
  have step {f : ℝ → ℝ} (c : ContinuousAt f a) : ∀ᶠ y in 𝓝 a, f y ≤ f a + 1 :=
    (c.eventually_lt continuousAt_const (lt_add_one (f a))).mono fun _ l => l.le
  have e : ∀ᶠ y in 𝓝 a, ∀ i, r y i ≤ r a i + 1 ∧ |d y i| ≤ |d a i|+1 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [step (ev.self_of_nhds.1 i).continuousAt,step (cd i).abs] with y hy hd
    exact ⟨by exact_mod_cast hy,hd⟩
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp (ev.and e)
  have z (y) (hy : y ∈ Metric.ball a ε) := sub hy
  obtain ⟨_,_,f,h⟩ := ev.self_of_nhds
  have der := varyingCounts (r := r) (A := F) (B := H) (d := d)
    (R := fun i => r a i + 1) (M := fun i => |d a i|+1)
    (W := fun _ => B) Metric.isOpen_ball (convex_ball a ε).isPreconnected
    (Metric.mem_ball_self ep) (fun y hy => (z y hy).1.1) (fun y hy => (z y hy).1.2.1)
    (fun y hy i => ((z y hy).2 i).1) (fun y hy i => ((z y hy).2 i).2)
    (fun y hy => (z y hy).1.2.2.1) (fun y hy => (z y hy).1.2.2.2)
    (integrable_const _) (countBounded h)
  have avg {P : (ι → ℕ) → ℝ} {U : ℝ} (b : ∀ m, |P m| ≤ U) :
      |∫ m, P m ∂countsLaw (r a)| ≤ U := by
    apply abs_integral_le_integral_abs.trans
    simpa using! integral_mono (countBounded (r := r a) b).abs (integrable_const U) b
  refine ⟨der.differentiableAt,?_⟩
  rw [der.deriv]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (avg h))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (avg (fun m => f (m + Pi.single i 1))) (avg f))) (abs_nonneg _)

end SpatialBarrier

end

/-! ### SumSpeed -/

section

open Filter Topology
namespace SpatialBarrier

theorem sumSpeed {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {B : ι → ℝ} {t : ℝ}
    (f : ∀ i, DifferentiableAt ℝ (F i) t ∧ |deriv (F i) t| ≤ B i) :
    DifferentiableAt ℝ (fun r => ∑ i, F i r) t ∧
    |deriv (fun r => ∑ i, F i r) t| ≤ ∑ i, B i := by
  have z := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (f i).1.hasDerivAt
  refine ⟨z.differentiableAt,?_⟩
  rw [z.deriv]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (f i).2)

theorem productSpeed {f g : ℝ → ℝ} {t B C : ℝ}
    (d : DifferentiableAt ℝ f t) (h : DifferentiableAt ℝ g t ∧ |deriv g t| ≤ B)
    (b : |g t| ≤ C) :
    DifferentiableAt ℝ (fun r => f r*g r) t ∧
    |deriv (fun r => f r*g r) t| ≤ |deriv f t| * C + |f t| * B := by
  have a := d.hasDerivAt.mul h.1.hasDerivAt
  refine ⟨a.differentiableAt,?_⟩
  erw [a.deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left b (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))

end SpatialBarrier

end

/-! ### FlatPrice -/

section

open Real Filter
namespace SpatialBarrier.Frame

variable {n : ℕ} {a : ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def clampBox (a : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  min (max (x i) 0) (3*a)

noncomputable def stopPrice (a s : ℝ) :=
  nodeBlend s (3*a) a 0 - (1+switchPlus 1)*a

noncomputable def flatPrice (a : ℝ) (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  stopPrice a (G (clampBox a x))

theorem stopIdentity (ap : 0 < a) {s : ℝ} (h : s ≤ a) : stopPrice a s = s := by
  rw [stopPrice,blendLeft ap (by linarith),add_sub_cancel_right]

theorem stopConstant (ap : 0 < a) {s : ℝ} (h : 2*a ≤ s) :
    stopPrice a s = 3*a - (1+switchPlus 1)*a := by
  rw [stopPrice,blendRight ap (by linarith),mul_zero,add_zero]

theorem flatContinuous (c : Continuous G) (a : ℝ) : Continuous (flatPrice a G) := by
  have b : Continuous (clampBox (n := n) a) := by unfold clampBox; fun_prop
  have h : Continuous switchPlus := switchSmooth.continuous
  unfold flatPrice stopPrice nodeBlend switchArg
  fun_prop

theorem flatFar (ap : 0 < a)
    (low : ∀ y, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 3*a) → (∑ i, y i) ≤ G y)
    {x : Fin n → ℝ} (j : Fin n) (h : 2*a < x j) :
    flatPrice a G =ᶠ[nhds x] (fun _ => 3*a - (1+switchPlus 1)*a) := by
  have e : ∀ᶠ y in nhds x, 2*a < y j := continuousAt_const.eventually_lt
    (continuous_apply j).continuousAt h
  filter_upwards [e] with y hy
  apply stopConstant ap
  have p (i) : 0 ≤ clampBox a y i := le_min (le_max_right _ _) (by positivity)
  refine le_trans ?_ (low (clampBox a y) p (fun i => min_le_right _ _))
  exact (le_min (hy.le.trans (le_max_left _ _)) (by linarith : 2*a ≤ 3*a)).trans
    (Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ j))

theorem flatNear {x : Fin n → ℝ} (p : x ∈ positiveCone (Fin n)) (b : ∀ i, x i < 3*a) :
    flatPrice a G =ᶠ[nhds x] (fun y => stopPrice a (G y)) := by
  have e : ∀ᶠ y in nhds x, ∀ i, y i < 3*a := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually_lt continuousAt_const (b i)
  filter_upwards [e,openCone.mem_nhds p] with y h q
  have eq : clampBox a y = y := funext fun i => by
    rw [clampBox,max_eq_left (q i).le,min_eq_left (h i).le]
  rw [flatPrice,eq]

end SpatialBarrier.Frame

end

/-! ### StopJet -/

section

open Filter Real
open scoped ContDiff
namespace SpatialBarrier.Frame
variable {n : ℕ} {a C : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}

theorem stopJet (ap : 0 < a) (cb : ∀ z, |deriv smoothTransition z| ≤ C)
    (p : x ∈ positiveCone (Fin n)) (b : ∀ i, x i < 3*a)
    (c : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ G y) :
    ContDiffAt ℝ ∞ (flatPrice a G) x ∧
    ∃ r d : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ |d| ≤ C/a ∧
      (∀ v, fderiv ℝ (flatPrice a G) x v = r * fderiv ℝ G x v) ∧
      (∀ v w, fderiv ℝ (fderiv ℝ (flatPrice a G)) x v w =
        r * fderiv ℝ (fderiv ℝ G) x v w - d * fderiv ℝ G x v * fderiv ℝ G x w) := by
  let t := switchArg (G x) (3*a) a 0
  let F := fun y => nodeBlend (G y) (3*a) a 0
  have f : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ F y := by
    have hs := switchSmooth
    filter_upwards [c] with y cy
    unfold F nodeBlend switchArg
    fun_prop
  have e := flatNear (G := G) p b
  have eq : fderiv ℝ (flatPrice a G) =ᶠ[nhds x] fderiv ℝ F := by
    refine e.fderiv.trans ?_
    filter_upwards [f] with y hy
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.sub_const ((1+switchPlus 1)*a)).fderiv
  refine ⟨(f.self_of_nhds.sub contDiffAt_const).congr_of_eventuallyEq e,
    1-smoothTransition t,deriv smoothTransition t/a,sub_nonneg.mpr (smoothTransition.le_one _),
    sub_le_self _ (smoothTransition.nonneg _),?_,?_,?_⟩
  · rw [abs_div,abs_of_pos ap]
    exact div_le_div_of_nonneg_right (cb t) ap.le
  · intro v
    rw [eq.self_of_nhds]
    unfold F t
    rw [blendSlope (b := fun _ => 3*a) c.self_of_nhds contDiffAt_const ap]
    simp only [fderiv_const_apply,zero_apply]
    ring
  intro v w
  rw [eq.fderiv_eq]
  unfold F t
  rw [blendHessian (b := fun _ => 3*a) c (Eventually.of_forall fun _ => contDiffAt_const) ap]
  simp
  ring_nf
  simp

end SpatialBarrier.Frame

end

/-! ### StopBounds -/

section

open Real Filter
open scoped ContDiff
namespace SpatialBarrier.Frame

theorem jetBound {r d g h m u v H D P : ℝ}
    (rl : 0 ≤ r) (ru : r ≤ 1) (db : |d| ≤ D) (up : 0 ≤ u) (vp : 0 ≤ v)
    (gu : u * |g| ≤ P) (hv : v * |h| ≤ P) (mb : u*v*|m| ≤ H) :
    u*v*|r*m - d*g*h| ≤ H + D*P*P := by
  have dp := (abs_nonneg _).trans db
  have pp := (mul_nonneg up (abs_nonneg _)).trans gu
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_nonneg up vp)).trans ?_
  rw [mul_add,abs_mul,abs_of_nonneg rl,abs_mul,abs_mul]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg m) ru) (mul_nonneg up vp)) mb) ?_
  rw [show u*v*(|d| * |g| * |h|) = |d| * (u*|g|)*(v*|h|) by ring]
  exact mul_le_mul (mul_le_mul db gu (by positivity) dp) hv (by positivity) (by positivity)

variable {n : ℕ} {a C L H : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}

def RootBounds (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (L H : ℝ) :=
  (∀ i, 0 ≤ partialPrice (fderiv ℝ G x) i ∧
    partialPrice (fderiv ℝ G x) i ≤ L + |log (x i)| ∧
    √(x i) * |partialPrice (fderiv ℝ G x) i| ≤ L + 2) ∧
  ∀ i j, √(x i) * √(x j) * |fderiv ℝ (fderiv ℝ G) x (Pi.single i 1) (Pi.single j 1)| ≤ H

theorem stopBounds (ap : 0 < a) (cb : ∀ z, |deriv smoothTransition z| ≤ C)
    (p : x ∈ positiveCone (Fin n)) (b : ∀ i, x i < 3*a)
    (c : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ G y)
    (lp : 0 ≤ L) (cut : 3*a ≤ exp (-L))
    (h : WeightedHessian G x H) (e : ∀ i, |partialPrice (fderiv ℝ G x) i + log (x i)| ≤ L) :
    ContDiffAt ℝ ∞ (flatPrice a G) x ∧ RootBounds (flatPrice a G) x L (H + C/a*(L+2)*(L+2)) := by
  obtain ⟨s,r,d,rl,ru,db,f,k⟩ := stopJet ap cb p b c
  have q (i) := priceRoot (p i) lp ((b i).le.trans cut) (e i)
  refine ⟨s,?_,?_⟩
  · intro i
    rw [partialPrice,f,abs_mul,abs_of_nonneg rl]
    obtain ⟨low,high,root⟩ := q i
    refine ⟨mul_nonneg rl low,?_,?_⟩
    · exact (mul_le_of_le_one_left low ru).trans (high.trans (by linarith [neg_le_abs (log (x i))]))
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ru)
      (sqrt_nonneg _)).trans root
  intro i j
  rw [k]
  exact jetBound rl ru db (sqrt_nonneg _) (sqrt_nonneg _) (q i).2.2 (q j).2.2
    (rootCurvature (p i).le (h i j))

end SpatialBarrier.Frame

end

/-! ### ContinuousSelector -/

section

open Filter Real
open scoped NNReal ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {J : Type*} [Finite J]

theorem continuousSelector (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L H : ℝ) (G : (Fin n → ℝ) → ℝ), 0 < L ∧ Continuous G ∧ G 0 = 0 ∧
      (∀ x, |G x - ideal x| ≤ n*L*‖x‖) ∧
      (∀ x, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ exp (-(n*L))) → (∑ i, x i) ≤ G x) ∧
      (∀ x, SmallPoint x → ∀ σ : Equiv.Perm (Fin n), G (x ∘ σ) = G x) ∧
      ConcaveOn ℝ {x | SmallPoint x} G ∧
      ∀ x, SmallPoint x → ContDiffAt ℝ ∞ G x ∧ WeightedHessian G x H ∧
      (∀ i, |partialPrice (fderiv ℝ G x) i + log (x i)| ≤ L) ∧
      (∀ i, (0 < fderiv ℝ G x (castDirection (v i)) → B < logScore x (v i)) ∧
        |fderiv ℝ G x (castDirection (v i)) - logScore x (v i)| ≤ L) := by
  obtain ⟨L,H,G,lp,sym,conc,info⟩ := logarithmicSelector v B
  have d (x) (p : SmallPoint x) := (info x p).2.1.differentiableAt (by simp)
  obtain ⟨R,r,e⟩ := extendPrices lp.le d (fun x p => (info x p).2.2.2.1)
  have eq (x) (p : SmallPoint x) : normalized R x = G x - R 0 :=
    (normalizedLocal e p).self_of_nhds
  refine ⟨L,H,normalized R,lp,normalizedContinuous r,by simp [normalized,ideal],
    normalizedError r,fun _ lo hi => normalizedLower r lo hi,?_,?_,?_⟩
  · intro x p σ
    rw [eq x p,eq _ (show SmallPoint (x ∘ σ) from
      ⟨fun i => p.1 (σ i),fun i => p.2 (σ i)⟩),sym]
  · refine ⟨convexSmall,?_⟩
    intro x px y py a b ha hb h
    rw [eq _ (convexSmall px py ha hb h),eq _ px,eq _ py,smul_eq_mul,smul_eq_mul]
    have u := conc.2 px py ha hb h
    rw [smul_eq_mul,smul_eq_mul] at u
    linarith only [u,congrArg (fun t => t * R 0) h]
  intro x p
  obtain ⟨_,c,k,q,l⟩ := info x p
  have f := normalizedDeriv e p d
  rw [f.self_of_nhds]
  refine ⟨(c.sub contDiffAt_const).congr_of_eventuallyEq (normalizedLocal e p),?_,q,l⟩
  intro i j
  rw [f.fderiv_eq]
  exact k i j

end SpatialBarrier.Frame

end

/-! ### FlatBounds -/

section

open Real Filter
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {a C L H : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}

theorem stopRange (ap : 0 < a) {s : ℝ} (sp : 0 ≤ s) : 0 ≤ stopPrice a s ∧ stopPrice a s ≤ 3*a := by
  rcases le_total s a with h|h
  · rw [stopIdentity ap h]
    exact ⟨sp,by linarith⟩
  have b := (blendBounds s (3*a) ap le_rfl).1
  have u := (blendCeilings s (3*a) ap).2
  have l : 2*a ≤ min (s+a) (3*a+0) := le_min (by linarith) (by linarith)
  unfold stopPrice
  obtain ⟨p,q⟩ := switchMass
  constructor <;> nlinarith [l.trans b]

theorem flatRange (ap : 0 < a)
    (low : ∀ y, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 3*a) → (∑ i, y i) ≤ G y)
    (x : Fin n → ℝ) : 0 ≤ flatPrice a G x ∧ flatPrice a G x ≤ 3*a := by
  have p (i) : 0 ≤ clampBox a x i := le_min (le_max_right _ _) (by positivity)
  exact stopRange ap ((Finset.sum_nonneg fun i _ => p i).trans
    (low _ p (fun _ => min_le_right _ _)))

theorem flatBounds (ap : 0 < a) (lp : 0 ≤ L) (cut : 3*a ≤ exp (-L))
    (cb : ∀ z, |deriv smoothTransition z| ≤ C)
    (low : ∀ y, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 3*a) → (∑ i, y i) ≤ G y)
    (smooth : ∀ y, SmallPoint y → ContDiffAt ℝ ∞ G y)
    (h : ∀ y, SmallPoint y → WeightedHessian G y H)
    (e : ∀ y, SmallPoint y → ∀ i, |partialPrice (fderiv ℝ G y) i + log (y i)| ≤ L)
    (p : x ∈ positiveCone (Fin n)) :
    ContDiffAt ℝ ∞ (flatPrice a G) x ∧ RootBounds (flatPrice a G) x L
      (max 0 (H + C/a*(L+2)*(L+2))) := by
  by_cases b : ∀ i, x i < 3*a
  · have q : SmallPoint x := ⟨p,fun i => (b i).trans_le
      (cut.trans (exp_le_one_iff.mpr (neg_nonpos.mpr lp)))⟩
    obtain ⟨s,u,v⟩ := stopBounds ap cb p b (q.near.mono smooth) lp cut (h x q) (e x q)
    exact ⟨s,u,fun i j => (v i j).trans (le_max_right _ _)⟩
  push Not at b
  obtain ⟨i,hi⟩ := b
  have eq := flatFar ap low i (by linarith : 2*a < x i)
  refine ⟨contDiffAt_const.congr_of_eventuallyEq eq,?_,?_⟩
  · intro j
    rw [eq.fderiv_eq]
    simp only [partialPrice,fderiv_const_apply,zero_apply,abs_zero,mul_zero]
    exact ⟨le_rfl,by positivity,by positivity⟩
  intro i j
  rw [eq.fderiv.fderiv_eq]
  simp

end SpatialBarrier.Frame

end

/-! ### BoundedSelector -/

section

open Filter Real
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {J : Type*} [Finite J]

theorem boundedSelector (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L H D A : ℝ) (G : (Fin n → ℝ) → ℝ), 0 < L ∧ Continuous G ∧ G 0 = 0 ∧
      (∀ x, 0 ≤ G x ∧ G x ≤ A) ∧
      (∀ x ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G x ∧ RootBounds G x L D) ∧
      ∀ᶠ x in nhds 0, x ∈ positiveCone (Fin n) →
        (∑ i, x i) ≤ G x ∧ |G x - ideal x| ≤ n*L*‖x‖ ∧ WeightedHessian G x H ∧
        (∀ i, |partialPrice (fderiv ℝ G x) i + log (x i)| ≤ L) ∧
        (∀ i, (0 < fderiv ℝ G x (castDirection (v i)) → B < logScore x (v i)) ∧
          |fderiv ℝ G x (castDirection (v i)) - logScore x (v i)| ≤ L) := by
  obtain ⟨L,H,G,lp,c,z,err,low,_,_,info⟩ := continuousSelector v B
  obtain ⟨C,_,cb⟩ := transitionBound
  let a := min (exp (-L)) (exp (-(n*L)))/3
  have ap : 0 < a := by unfold a; positivity
  have left : 3*a ≤ exp (-L) := by unfold a; linarith [min_le_left (exp (-L)) (exp (-(n*L)))]
  have right : 3*a ≤ exp (-(n*L)) := by unfold a; linarith [min_le_right (exp (-L)) (exp (-(n*L)))]
  have lo (y) (p : ∀ i, 0 ≤ y i) (b : ∀ i, y i ≤ 3*a) :=
    low y p (fun i => (b i).trans right)
  refine ⟨L,H,max 0 (H + C/a*(L+2)*(L+2)),3*a,flatPrice a G,lp,flatContinuous c a,?_,
    flatRange ap lo,fun x p => flatBounds ap lp.le left cb lo (fun y h => (info y h).1)
      (fun y h => (info y h).2.1) (fun y h => (info y h).2.2.1) p,?_⟩
  · have e : clampBox a (0 : Fin n → ℝ) = 0 := by
      ext i
      simp [clampBox,show 0 ≤ 3*a by positivity]
    rw [flatPrice,e,z,stopIdentity ap ap.le]
  have small : ∀ᶠ x : Fin n → ℝ in nhds 0, ∀ i, x i < 3*a :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_lt
      continuousAt_const (show (0 : Fin n → ℝ) i < 3*a from by simp; positivity)
  have sg : ∀ᶠ x in nhds 0, G x < a := c.continuousAt.eventually_lt continuousAt_const (z.trans_lt ap)
  filter_upwards [small,sg] with x b u
  intro p
  have e : flatPrice a G =ᶠ[nhds x] G := by
    refine (flatNear p b).trans ?_
    filter_upwards [c.continuousAt.eventually_lt continuousAt_const u] with y hy
    exact stopIdentity ap hy.le
  have q : SmallPoint x := ⟨p,fun i => (b i).trans_le (left.trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr lp.le)))⟩
  rw [e.self_of_nhds,e.fderiv_eq]
  refine ⟨lo x (fun i => (p i).le) (fun i => (b i).le),err x,?_,(info x q).2.2⟩
  intro i j
  rw [e.fderiv.fderiv_eq]
  exact (info x q).2.1 i j

end SpatialBarrier.Frame

end

/-! ### BoxTangent -/

section

open Real Filter Set
open scoped Topology
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ}

theorem boxTangent (h : ConcaveOn ℝ {x | SmallPoint x} G) (p : SmallPoint x)
    (q : SmallPoint y) (d : DifferentiableAt ℝ G x) :
    G y ≤ G x + fderiv ℝ G x (y-x) := by
  have l := (along x (y-x) d).tendsto_slope_zero_right
  suffices G y - G x ≤ fderiv ℝ G x (y-x) by linarith
  apply le_of_tendsto_of_tendsto tendsto_const_nhds l
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds zero_lt_one : ∀ᶠ t : ℝ in 𝓝 0, t < 1).filter_mono nhdsWithin_le_nhds]
    with t tp tu
  change 0 < t at tp
  have b := h.2 p q (sub_nonneg.mpr tu.le) tp.le (sub_add_cancel 1 t)
  have eq : (1-t) • x + t • y = x + t • (y-x) := by module
  rw [eq,smul_eq_mul,smul_eq_mul] at b
  rw [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ tp]
  linarith only [b]

end SpatialBarrier.Frame

end

/-! ### FlatTangent -/

section

open Filter Real
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {L a : ℝ}

theorem flatTangent (ap : 0 < a) (lp : 0 < L) (cut : 3*a ≤ exp (-L))
    (low : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, z i ≤ 3*a) → (∑ i, z i) ≤ G z)
    (h : ConcaveOn ℝ {x | SmallPoint x} G)
    (c : ∀ z, SmallPoint z → ContDiffAt ℝ ∞ G z)
    (e : ∀ z, SmallPoint z → ∀ i, |partialPrice (fderiv ℝ G z) i + log (z i)| ≤ L)
    (p : x ∈ positiveCone (Fin n)) (q : y ∈ positiveCone (Fin n)) :
    flatPrice a G y ≤ flatPrice a G x + fderiv ℝ (flatPrice a G) x (y-x) := by
  by_cases b : ∀ i, x i < 3*a
  · have t := cut.trans_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr lp))
    have sx : SmallPoint x := ⟨p,fun i => (b i).trans t⟩
    let z := clampBox a y
    have sz : SmallPoint z := ⟨fun i => lt_min ((q i).trans_le (le_max_left _ _))
      (by positivity),fun i => (min_le_right _ _).trans_lt t⟩
    have l := boxTangent h sx sz ((c x sx).differentiableAt (by simp))
    have u : fderiv ℝ G x (z-x) ≤ fderiv ℝ G x (y-x) := by
      rw [sumPrice,sumPrice _ (y-x)]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
        (priceRoot (p i) lp.le ((b i).le.trans cut) (e x sx i)).1
      have le : z i ≤ y i := (min_le_left _ _).trans_eq (max_eq_left (q i).le)
      exact sub_le_sub le le_rfl
    let F := fun z => nodeBlend (G z) (3*a) a 0
    have cf : ContDiffAt ℝ ∞ F x := by
      have hs := switchSmooth
      have d := c x sx
      unfold F nodeBlend switchArg
      fun_prop
    have eq := flatNear (G := G) p b
    have der : fderiv ℝ (flatPrice a G) x = fderiv ℝ F x :=
      eq.fderiv_eq.trans (((cf.differentiableAt (by simp)).hasFDerivAt.sub_const _).fderiv)
    rw [der,eq.self_of_nhds]
    change F z - (1+switchPlus 1)*a ≤ F x - (1+switchPlus 1)*a + fderiv ℝ F x (y-x)
    unfold F
    rw [blendSlope (b := fun _ => 3*a) (c x sx) contDiffAt_const ap,
      fderiv_const_apply,zero_apply]
    have sb := blendSupport (G x) (3*a) (G z) (3*a) ap
    have v := mul_le_mul_of_nonneg_left (l.trans (add_le_add le_rfl u))
      (sub_nonneg.mpr (smoothTransition.le_one (switchArg (G x) (3*a) a 0)))
    linarith only [sb,v]
  push Not at b
  obtain ⟨i,hi⟩ := b
  have eq := flatFar ap low i (by linarith : 2*a < x i)
  rw [eq.fderiv_eq,eq.self_of_nhds,fderiv_const_apply,zero_apply,add_zero]
  have u := (blendCeilings (G (clampBox a y)) (3*a) ap).2
  rw [mul_zero,add_zero] at u
  exact sub_le_sub u le_rfl

end SpatialBarrier.Frame

end

/-! ### SupportedSelector -/

section

open Filter Real
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {J : Type*} [Finite J]

def SupportsCone (G : (Fin n → ℝ) → ℝ) :=
  ∀ x ∈ positiveCone (Fin n), ∀ y ∈ positiveCone (Fin n),
    G y ≤ G x + fderiv ℝ G x (y-x)

theorem supportedSelector (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L H D A : ℝ) (G : (Fin n → ℝ) → ℝ), 0 < L ∧ Continuous G ∧ G 0 = 0 ∧ SupportsCone G ∧
      (∀ x, 0 ≤ G x ∧ G x ≤ A) ∧
      (∀ x ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G x ∧ RootBounds G x L D) ∧
      ∀ᶠ x in nhds 0, x ∈ positiveCone (Fin n) →
        (∑ i, x i) ≤ G x ∧ |G x - ideal x| ≤ n*L*‖x‖ ∧ WeightedHessian G x H ∧
        (∀ i, |partialPrice (fderiv ℝ G x) i + log (x i)| ≤ L) ∧
        (∀ i, (0 < fderiv ℝ G x (castDirection (v i)) → B < logScore x (v i)) ∧
          |fderiv ℝ G x (castDirection (v i)) - logScore x (v i)| ≤ L) := by
  obtain ⟨L,H,G,lp,c,z,err,low,_,h,info⟩ := continuousSelector v B
  obtain ⟨C,_,cb⟩ := transitionBound
  let a := min (exp (-L)) (exp (-(n*L)))/3
  have ap : 0 < a := by unfold a; positivity
  have left : 3*a ≤ exp (-L) := by unfold a; linarith [min_le_left (exp (-L)) (exp (-(n*L)))]
  have right : 3*a ≤ exp (-(n*L)) := by unfold a; linarith [min_le_right (exp (-L)) (exp (-(n*L)))]
  have lo (y) (p : ∀ i, 0 ≤ y i) (b : ∀ i, y i ≤ 3*a) :=
    low y p (fun i => (b i).trans right)
  refine ⟨L,H,max 0 (H + C/a*(L+2)*(L+2)),3*a,flatPrice a G,lp,flatContinuous c a,?_,
    fun _ p _ q => flatTangent ap lp left lo h (fun y h => (info y h).1)
      (fun y h => (info y h).2.2.1) p q,
    flatRange ap lo,fun x p => flatBounds ap lp.le left cb lo (fun y h => (info y h).1)
      (fun y h => (info y h).2.1) (fun y h => (info y h).2.2.1) p,?_⟩
  · have e : clampBox a (0 : Fin n → ℝ) = 0 := by
      ext i
      simp [clampBox,show 0 ≤ 3*a by positivity]
    rw [flatPrice,e,z,stopIdentity ap ap.le]
  have small : ∀ᶠ x : Fin n → ℝ in nhds 0, ∀ i, x i < 3*a :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_lt
      continuousAt_const (show (0 : Fin n → ℝ) i < 3*a from by simp; positivity)
  have sg : ∀ᶠ x in nhds 0, G x < a := c.continuousAt.eventually_lt continuousAt_const (z.trans_lt ap)
  filter_upwards [small,sg] with x b u
  intro p
  have e : flatPrice a G =ᶠ[nhds x] G := by
    refine (flatNear p b).trans ?_
    filter_upwards [c.continuousAt.eventually_lt continuousAt_const u] with y hy
    exact stopIdentity ap hy.le
  have q : SmallPoint x := ⟨p,fun i => (b i).trans_le (left.trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr lp.le)))⟩
  rw [e.self_of_nhds,e.fderiv_eq]
  refine ⟨lo x (fun i => (p i).le) (fun i => (b i).le),err x,?_,(info x q).2.2⟩
  intro i j
  rw [e.fderiv.fderiv_eq]
  exact (info x q).2.1 i j

end SpatialBarrier.Frame

end

/-! ### StepSlope -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {t : ℝ}

noncomputable def stepPoint (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :=
  x + t • (Pi.single i 1 : Fin n → ℝ)

theorem stepPos (p : x ∈ positiveCone (Fin n)) (i : Fin n) (tp : 0 ≤ t) :
    stepPoint x i t ∈ positiveCone (Fin n) := by
  intro j
  change 0 < x j + t * (Pi.single i 1 : Fin n → ℝ) j
  exact add_pos_of_pos_of_nonneg (p j) (mul_nonneg tp (by simp [Pi.single_apply]; split <;> norm_num))

theorem stepDiag (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : stepPoint x i t i = x i + t := by
  simp [stepPoint]

theorem stepSlope (p : x ∈ positiveCone (Fin n)) (i : Fin n) (tp : 0 ≤ t)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y) :
    HasDerivAt (fun r => G (stepPoint x i r)) (partialPrice (fderiv ℝ G (stepPoint x i t)) i) t ∧
    HasDerivAt (fun r => partialPrice (fderiv ℝ G (stepPoint x i r)) i)
      (fderiv ℝ (fderiv ℝ G) (stepPoint x i t) (Pi.single i 1) (Pi.single i 1)) t := by
  let v : Fin n → ℝ := Pi.single i 1
  have l : HasDerivAt (stepPoint x i) v t := by
    change HasDerivAt (fun r : ℝ => x + r • v) v t
    simpa using! (((hasDerivAt_id' t).smul_const v).const_add x)
  have a := c _ (stepPos p i tp)
  have b : ContDiffAt ℝ 1 (fderiv ℝ G) (stepPoint x i t) := a.fderiv_right (by decide)
  exact ⟨(a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t l,
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      ((b.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t l)⟩

theorem SupportsCone.step (s : SupportsCone G) (p : x ∈ positiveCone (Fin n))
    (i : Fin n) (tp : 0 ≤ t) :
    0 ≤ G (stepPoint x i t) - G x - t * partialPrice (fderiv ℝ G (stepPoint x i t)) i ∧
    partialPrice (fderiv ℝ G (stepPoint x i t)) i ≤ partialPrice (fderiv ℝ G x) i := by
  have a := s _ p _ (stepPos p i tp)
  have b := s _ (stepPos p i tp) _ p
  rw [show stepPoint x i t - x = t • Pi.single i 1 from add_sub_cancel_left _ _,map_smul,
    smul_eq_mul] at a
  rw [show x - stepPoint x i t = -(t • (Pi.single i 1 : Fin n → ℝ)) by
    unfold stepPoint; abel,map_neg,map_smul,smul_eq_mul] at b
  unfold partialPrice
  refine ⟨by linarith,?_⟩
  rcases tp.eq_or_lt with z|l
  · simp [← z,stepPoint]
  exact le_of_mul_le_mul_left (by linarith only [a,b]) l

end SpatialBarrier.Frame

end

/-! ### StepBound -/

section

open Set Real
open scoped ContDiff
namespace SpatialBarrier.Frame

theorem gainBound {f d : ℝ → ℝ} {t C : ℝ} (tp : 0 ≤ t)
    (diff : ∀ r, 0 ≤ r → HasDerivAt f (d r) r) (b : ∀ r, 0 ≤ r → d r ≤ C) :
    f t - f 0 ≤ C*t := by
  rcases tp.eq_or_lt with z|l
  · simp [← z]
  have c : ContinuousOn f (Icc 0 t) := fun r h => (diff r h.1).continuousAt.continuousWithinAt
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope f d l c (fun r h => diff r h.1.le)
  rw [sub_zero] at e
  exact (div_le_iff₀ l).mp (e.symm.trans_le (b r hr.1.le))

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {t L D : ℝ}

theorem stepBound (p : x ∈ positiveCone (Fin n)) (i : Fin n) (tp : 0 ≤ t)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (b : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D) :
    G (stepPoint x i t) - G x - t * partialPrice (fderiv ℝ G (stepPoint x i t)) i +
    x i * (partialPrice (fderiv ℝ G x) i - partialPrice (fderiv ℝ G (stepPoint x i t)) i) ≤ D*t := by
  let f := fun r => G (stepPoint x i r)
  let g := fun r => partialPrice (fderiv ℝ G (stepPoint x i r)) i
  let h := fun r => fderiv ℝ (fderiv ℝ G) (stepPoint x i r) (Pi.single i 1) (Pi.single i 1)
  have l (r) (rp : 0 ≤ r) : HasDerivAt f (g r) r ∧ HasDerivAt g (h r) r := stepSlope p i rp c
  have u (r) (rp : 0 ≤ r) : (x i + r) * |h r| ≤ D := by
    have q := stepPos p i rp
    have z := (b _ q).2 i i
    rw [mul_self_sqrt (q i).le,stepDiag] at z
    exact z
  have a := gainBound (f := fun r => f r - (x i+r)*g r)
    (d := fun r => g r - (1*g r + (x i+r)*h r)) (C := D) tp
    (fun r rp => (l r rp).1.sub (((hasDerivAt_id' r).const_add (x i)).mul (l r rp).2))
    (fun r rp => by
      have v := mul_le_mul_of_nonneg_left (neg_le_abs (h r)) (add_nonneg (p i).le rp)
      linarith only [u r rp,v])
  have zero : stepPoint x i 0 = x := by simp [stepPoint]
  simp only [f,g,zero,add_zero] at a
  linarith only [a]

end SpatialBarrier.Frame

end

/-! ### RayControl -/

section

open Set Real
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D : ℝ} {x y : Fin n → ℝ}

def RayControl (G : (Fin n → ℝ) → ℝ) (L D : ℝ) :=
  Continuous G ∧ ∀ x ∈ positiveCone (Fin n), DifferentiableAt ℝ G x ∧ RootBounds G x L D

theorem RayControl.alongRay (g : RayControl G L D) (p : x ∈ positiveCone (Fin n))
    (w : Fin n → ℝ) (h : 0 ≤ w) {r : ℝ} (rp : 0 ≤ r) :
    HasDerivAt (fun t : ℝ => G (x + t • w))
      (∑ i, partialPrice (fderiv ℝ G (x + r • w)) i * w i) r := by
  have b (i) : 0 ≤ w i := h i
  have q : x + r • w ∈ positiveCone (Fin n) := fun i =>
    add_pos_of_pos_of_nonneg (p i) (mul_nonneg rp (b i))
  have d : HasDerivAt (fun t : ℝ => x + t • w) w r := by
    simpa using! (((hasDerivAt_id' r).smul_const w).const_add x)
  rw [← sumPrice]
  exact (g.2 _ q).1.hasFDerivAt.comp_hasDerivAt r d

theorem RayControl.mono (g : RayControl G L D) (p : x ∈ positiveCone (Fin n))
    (h : x ≤ y) : G x ≤ G y := by
  let w := y-x
  have wp : 0 ≤ w := sub_nonneg.mpr h
  have c := g.1
  have e : Continuous (fun t : ℝ => G (x+t • w)) := by fun_prop
  obtain ⟨r,hr,eq⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one e.continuousOn
    (fun t ht => g.alongRay p w wp ht.1.le)
  have q : x + r • w ∈ positiveCone (Fin n) := fun i =>
    add_pos_of_pos_of_nonneg (p i) (mul_nonneg hr.1.le (wp i))
  have l := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    mul_nonneg ((g.2 _ q).2.1 i).1 (show 0 ≤ w i from wp i)
  rw [eq] at l
  simpa [w,sub_nonneg] using! l

theorem RootBounds.above {τ : ℝ} (g : RootBounds G x L D)
    (tp : 0 < τ) (tu : τ ≤ 1) (i : Fin n) (b : τ ≤ x i) :
    partialPrice (fderiv ℝ G x) i ≤ L + 2 - log τ := by
  obtain ⟨lo,hi,k⟩ := g.1 i
  rcases le_total (x i) 1 with l|l
  · rw [abs_of_nonpos (log_nonpos (tp.le.trans b) l)] at hi
    linarith [log_le_log tp b]
  have r := sqrt_le_sqrt l
  rw [sqrt_one] at r
  rw [abs_of_nonneg lo] at k
  linarith only [k,log_nonpos tp.le tu,mul_le_mul_of_nonneg_right r lo]

end SpatialBarrier.Frame

end

/-! ### ScalePayment -/

section

open Real
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {L D : ℝ}

noncomputable def scaleGain (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n)
    (j d h k : ℝ) :=
  d * (G (stepPoint x i j) - G x) + (h * partialPrice (fderiv ℝ G x) i +
    k * partialPrice (fderiv ℝ G (stepPoint x i j)) i)

theorem scalePayment (s : SupportsCone G) (p : x ∈ positiveCone (Fin n)) (i : Fin n)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (b : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D)
    {j d h k M Q : ℝ} (jp : 0 ≤ j) (dp : 0 ≤ d) (dm : d ≤ M) (hp : 0 ≤ h)
    (hm : j = 0 ∨ h ≤ M*x i) (bal : h + d*j + k = Q) :
    0 ≤ scaleGain G x i j d h k - Q * partialPrice (fderiv ℝ G (stepPoint x i j)) i ∧
    scaleGain G x i j d h k - Q * partialPrice (fderiv ℝ G (stepPoint x i j)) i ≤ M*(D*j) := by
  rcases hm with z|hm
  · subst j
    simp [scaleGain,stepPoint,← bal,add_mul]
  obtain ⟨a,u⟩ := s.step p i jp
  have e := stepBound p i jp c b
  have z := sub_nonneg.mpr u
  unfold scaleGain
  rw [← bal]
  constructor
  · linarith only [mul_nonneg dp a,mul_nonneg hp z]
  linarith only [mul_le_mul_of_nonneg_right dm a,mul_le_mul_of_nonneg_right hm z,
    mul_le_mul_of_nonneg_left e (dp.trans dm)]

end SpatialBarrier.Frame

end

/-! ### DriftShift -/

section

open MeasureTheory Filter
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def driftTerm (P : ι → (ι → ℕ) → ℝ) (h j : ι → ℝ) (n : ι → ℕ) :=
  ∑ i, (h i * P i n + j i * ((n i : ℝ) * P i n))

omit [DecidableEq ι] in
theorem driftInt {P : ι → (ι → ℕ) → ℝ} {U : ℝ} (h j : ι → ℝ)
    (p : ∀ i n, |P i n| ≤ U) (r : ι → ℝ≥0) (i : ι) :
    Integrable (fun n => (n i : ℝ) * P i n) (countsLaw r) ∧
    Integrable (fun n => h i * P i n + j i * ((n i : ℝ) * P i n)) (countsLaw r) := by
  have a : Integrable (fun n => (n i : ℝ) * P i n) (countsLaw r) := by
    refine ((countInt r i).mul_const U).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n => ?_)
    rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (p i n) (Nat.cast_nonneg _)
  exact ⟨a,((countBounded (p i)).const_mul _).add (a.const_mul _)⟩

theorem driftShift {P : ι → (ι → ℕ) → ℝ} {U : ℝ} (h j : ι → ℝ)
    (p : ∀ i n, |P i n| ≤ U) (r : ι → ℝ≥0) :
    (∫ n, driftTerm P h j n ∂countsLaw r) =
      ∑ i, (h i * (∫ n, P i n ∂countsLaw r) +
        j i * (r i : ℝ) * ∫ n, P i (n + Pi.single i 1) ∂countsLaw r) := by
  unfold driftTerm
  rw [integral_finsetSum _ (fun i _ => (driftInt h j p r i).2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add ((countBounded (r := r) (p i)).const_mul _)
    ((driftInt h j p r i).1.const_mul _),integral_const_mul,integral_const_mul]
  have a := jointShift r i (P i) (driftInt h j p r i).1
    (countBounded (r := r) (fun n => p i (n + Pi.single i 1)))
  unfold countsLaw
  rw [a,mul_assoc]

end SpatialBarrier

end

/-! ### DriftCounts -/

section

open MeasureTheory Set
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem driftDom {P : ι → (ι → ℕ) → ℝ} {h j H J : ι → ℝ} {U : ℝ}
    (p : ∀ i n, |P i n| ≤ U) (a : ∀ i, |h i| ≤ H i) (b : ∀ i, |j i| ≤ J i) (n : ι → ℕ) :
    |driftTerm P h j n| ≤ driftTerm (fun _ _ => U) H J n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (a i) (p i n) (abs_nonneg _) ((abs_nonneg _).trans (a i))
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (n i : ℝ) from Nat.cast_nonneg _)]
  exact mul_le_mul (b i) (mul_le_mul_of_nonneg_left (p i n) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (b i))

omit [DecidableEq ι] in
theorem driftIntegrable {P : ι → (ι → ℕ) → ℝ} {U : ℝ} (h j : ι → ℝ)
    (p : ∀ i n, |P i n| ≤ U) (r : ι → ℝ≥0) : Integrable (driftTerm P h j) (countsLaw r) :=
  integrable_finsetSum _ (fun i _ => (driftInt h j p r i).2)

theorem driftCounts {r : ℝ → ι → ℝ≥0} {d h j : ℝ → ι → ℝ}
    {A : ℝ → (ι → ℕ) → ℝ} {P : ℝ → ι → (ι → ℕ) → ℝ}
    {x C U : ℝ} {R : ι → ℝ≥0} {M H J : ι → ℝ} {s : Set ℝ}
    (op : IsOpen s) (conn : IsPreconnected s) (p : x ∈ s)
    (dr : ∀ y ∈ s, ∀ i, HasDerivAt (fun z => (r z i : ℝ)) (d y i) y)
    (da : ∀ y ∈ s, ∀ n, HasDerivAt (fun z => A z n) (driftTerm (P y) (h y) (j y) n) y)
    (le : ∀ y ∈ s, r y ≤ R) (dd : ∀ y ∈ s, ∀ i, |d y i| ≤ M i)
    (a : ∀ y ∈ s, ∀ n, |A y n| ≤ C) (b : ∀ y ∈ s, ∀ i n, |P y i n| ≤ U)
    (dh : ∀ y ∈ s, ∀ i, |h y i| ≤ H i) (dj : ∀ y ∈ s, ∀ i, |j y i| ≤ J i) :
    HasDerivAt (fun y => ∫ n, A y n ∂countsLaw (r y))
      (∑ i, (d x i * ((∫ n, A x (n + Pi.single i 1) ∂countsLaw (r x)) -
        ∫ n, A x n ∂countsLaw (r x)) + (h x i * (∫ n, P x i n ∂countsLaw (r x)) +
        j x i * (r x i : ℝ) * ∫ n, P x i (n + Pi.single i 1) ∂countsLaw (r x)))) x := by
  have z := varyingCounts (r := r) (A := A) (B := fun y => driftTerm (P y) (h y) (j y))
    op conn p dr da le dd a (fun y hy => driftDom (b y hy) (dh y hy) (dj y hy))
    (driftIntegrable H J (P := fun _ _ => U) (U := |U|) (fun _ _ => le_rfl) R)
    (driftIntegrable _ _ (b x p) _)
  rw [driftShift _ _ (b x p),← Finset.sum_add_distrib] at z
  exact z

end SpatialBarrier

end

/-! ### JumpPoint -/

section

namespace SpatialBarrier.Frame
variable {n : ℕ} {ι : Type*} [Fintype ι]

noncomputable def jumpPoint (x : Fin n → ℝ) (slot : ι → Fin n)
    (h j : ι → ℝ) (m : ι → ℕ) :=
  x + ∑ i, (h i + m i * j i) • (Pi.single (slot i) 1 : Fin n → ℝ)

theorem jumpLower (x : Fin n → ℝ) (slot : ι → Fin n) {h j : ι → ℝ}
    (hp : ∀ i, 0 ≤ h i) (jp : ∀ i, 0 ≤ j i) (m : ι → ℕ) :
    x ≤ jumpPoint x slot h j m := by
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun i _ => smul_nonneg (add_nonneg (hp i)
    (mul_nonneg (Nat.cast_nonneg _) (jp i))) ?_
  intro k
  simp [Pi.single_apply]
  split <;> norm_num

theorem jumpShift [DecidableEq ι] (x : Fin n → ℝ) (slot : ι → Fin n)
    (h j : ι → ℝ) (m : ι → ℕ) (i : ι) :
    jumpPoint x slot h j (m + Pi.single i 1) = stepPoint (jumpPoint x slot h j m) (slot i) (j i) := by
  unfold stepPoint jumpPoint
  rw [add_assoc,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun k => (h k + (m k : ℝ) * j k) •
      (Pi.single (slot k) 1 : Fin n → ℝ)) (Finset.mem_univ i),add_assoc]
  congr 2
  · exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
  simp only [Pi.add_apply,Pi.single_eq_same,Nat.cast_add,Nat.cast_one,← add_smul]
  ring_nf

theorem jumpDerivative (x : Fin n → ℝ) (slot : ι → Fin n)
    {h j : ℝ → ι → ℝ} {dh dj : ι → ℝ} {a : ℝ} (m : ι → ℕ)
    (u : ∀ i, HasDerivAt (fun t => h t i) (dh i) a)
    (v : ∀ i, HasDerivAt (fun t => j t i) (dj i) a)
    {G : (Fin n → ℝ) → ℝ} (c : DifferentiableAt ℝ G (jumpPoint x slot (h a) (j a) m)) :
    HasDerivAt (fun t => G (jumpPoint x slot (h t) (j t) m))
      (driftTerm (fun i k => partialPrice (fderiv ℝ G (jumpPoint x slot (h a) (j a) k))
        (slot i)) dh dj m) a := by
  have d (i) (_ : i ∈ Finset.univ) := ((u i).add ((v i).const_mul (m i : ℝ))).smul_const
    (Pi.single (slot i) 1 : Fin n → ℝ)
  have r := (HasDerivAt.fun_sum d).const_add x
  convert! c.hasFDerivAt.comp_hasDerivAt a r using 1
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]; unfold partialPrice; ring

end SpatialBarrier.Frame

end

/-! ### IntegratedGain -/

section

open MeasureTheory
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : (Fin n → ℝ) → ℝ} {A U : ℝ} {x : Fin n → ℝ}

theorem integratedGain (slot : ι → Fin n) (h j : ι → ℝ) (r : ι → ℝ≥0)
    (c : ∀ y, |G y| ≤ A) (i : ι)
    (b : ∀ m, |partialPrice (fderiv ℝ G (jumpPoint x slot h j m)) (slot i)| ≤ U)
    (d u v : ℝ) :
    Integrable (fun m => scaleGain G (jumpPoint x slot h j m) (slot i) (j i) d u v) (countsLaw r) ∧
    (∫ m, scaleGain G (jumpPoint x slot h j m) (slot i) (j i) d u v ∂countsLaw r) =
    d * ((∫ m, G (jumpPoint x slot h j (m + Pi.single i 1)) ∂countsLaw r) -
      ∫ m, G (jumpPoint x slot h j m) ∂countsLaw r) +
    (u * (∫ m, partialPrice (fderiv ℝ G (jumpPoint x slot h j m)) (slot i) ∂countsLaw r) +
     v * ∫ m, partialPrice (fderiv ℝ G (jumpPoint x slot h j (m + Pi.single i 1))) (slot i)
        ∂countsLaw r) := by
  let Y := jumpPoint x slot h j
  let T : (ι → ℕ) → (ι → ℕ) := fun m => m + Pi.single i 1
  have a := countBounded (r := r) (fun m => c (Y m))
  have z := countBounded (r := r) (fun m => c (Y (T m)))
  have l := countBounded (r := r) b
  have k := countBounded (r := r) (fun m => b (T m))
  unfold scaleGain
  simp only [← jumpShift]
  refine ⟨((z.sub a).const_mul d).add ((l.const_mul u).add (k.const_mul v)),?_⟩
  refine (integral_add ((z.sub a).const_mul d) ((l.const_mul u).add (k.const_mul v))).trans ?_
  rw [integral_add' (l.const_mul u) (k.const_mul v),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_sub' z a]

end SpatialBarrier.Frame

end

/-! ### JumpAverageDerivative -/

section

open MeasureTheory Set Real
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : (Fin n → ℝ) → ℝ} {A L D : ℝ} {x : Fin n → ℝ}

def JumpCeiling (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (slot : ι → Fin n) (U : ℝ) :=
  ∀ h j : ι → ℝ, (∀ i, 0 ≤ h i) → (∀ i, 0 ≤ j i) → ∀ i m,
      |partialPrice (fderiv ℝ G (jumpPoint x slot h j m)) (slot i)| ≤ U

omit [DecidableEq ι] in
theorem jumpPrices (g : RayControl G L D) (p : x ∈ positiveCone (Fin n))
    (slot : ι → Fin n) :
    ∃ U : ℝ, JumpCeiling G x slot U := by
  obtain ⟨τ,tp,low⟩ := commonSmall x p
  refine ⟨L+2-log (min τ 1),?_⟩
  intro h j hp jp i m
  have le := jumpLower x slot hp jp m
  have q : jumpPoint x slot h j m ∈ positiveCone (Fin n) := fun k => (p k).trans_le (le k)
  have b := (g.2 _ q).2
  rw [abs_of_nonneg (b.1 _).1]
  exact b.above (lt_min tp one_pos) (min_le_right _ _) _
    ((min_le_left _ _).trans ((low _).le.trans (le _)))

theorem jumpAverageDerivative (g : RayControl G L D) (bound : ∀ y, |G y| ≤ A)
    (p : x ∈ positiveCone (Fin n)) (slot : ι → Fin n)
    {r : ℝ → ι → ℝ≥0} {d h j u v : ℝ → ι → ℝ}
    {a : ℝ} {R : ι → ℝ≥0} {M H J : ι → ℝ} {s : Set ℝ}
    (op : IsOpen s) (conn : IsPreconnected s) (ha : a ∈ s)
    (dr : ∀ y ∈ s, ∀ i, HasDerivAt (fun z => (r z i : ℝ)) (d y i) y)
    (dh : ∀ y ∈ s, ∀ i, HasDerivAt (fun z => h z i) (u y i) y)
    (dj : ∀ y ∈ s, ∀ i, HasDerivAt (fun z => j z i) (v y i) y)
    (hp : ∀ y ∈ s, ∀ i, 0 ≤ h y i) (jp : ∀ y ∈ s, ∀ i, 0 ≤ j y i)
    (le : ∀ y ∈ s, r y ≤ R) (dd : ∀ y ∈ s, ∀ i, |d y i| ≤ M i)
    (du : ∀ y ∈ s, ∀ i, |u y i| ≤ H i) (dv : ∀ y ∈ s, ∀ i, |v y i| ≤ J i) :
    HasDerivAt (fun y => ∫ m, G (jumpPoint x slot (h y) (j y) m) ∂countsLaw (r y))
      (∑ i, ∫ m, scaleGain G (jumpPoint x slot (h a) (j a) m) (slot i) (j a i) (d a i)
        (u a i) (v a i * (r a i : ℝ)) ∂countsLaw (r a)) a := by
  obtain ⟨U,b⟩ := jumpPrices g p slot
  let Y := fun y => jumpPoint x slot (h y) (j y)
  have q (y) (hy : y ∈ s) (m) : Y y m ∈ positiveCone (Fin n) :=
    fun i => (p i).trans_le (jumpLower x slot (hp y hy) (jp y hy) m i)
  have z := driftCounts (r := r) (A := fun y m => G (Y y m))
    (P := fun y i m => partialPrice (fderiv ℝ G (Y y m)) (slot i)) (h := u) (j := v)
    op conn ha dr (fun y hy m => jumpDerivative x slot m (dh y hy) (dj y hy) (g.2 _ (q y hy m)).1)
    le dd (fun y _ m => bound (Y y m)) (fun y hy => b _ _ (hp y hy) (jp y hy)) du dv
  convert! z using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integratedGain slot _ _ (r a) bound i (b _ _ (hp a ha) (jp a ha) i) _ _ _).2

end SpatialBarrier.Frame

end

/-! ### LocalJumpDerivative -/

section

open Filter Set
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : (Fin n → ℝ) → ℝ} {A L D : ℝ} {x : Fin n → ℝ}

def RegularJump (r : ℝ → ℝ≥0) (d h j u v : ℝ → ℝ) (a : ℝ) :=
  ContinuousAt d a ∧ ContinuousAt u a ∧ ContinuousAt v a ∧
  ∀ᶠ y in nhds a, HasDerivAt (fun z => (r z : ℝ)) (d y) y ∧
    HasDerivAt h (u y) y ∧ HasDerivAt j (v y) y ∧ 0 ≤ h y ∧ 0 ≤ j y

theorem localJumpDerivative (g : RayControl G L D) (bound : ∀ y, |G y| ≤ A)
    (p : x ∈ positiveCone (Fin n)) (slot : ι → Fin n)
    {r : ℝ → ι → ℝ≥0} {d h j u v : ℝ → ι → ℝ}
    {a : ℝ} (reg : ∀ i, RegularJump (fun z => r z i) (fun z => d z i) (fun z => h z i)
      (fun z => j z i) (fun z => u z i) (fun z => v z i) a) :
    HasDerivAt (fun y => ∫ m, G (jumpPoint x slot (h y) (j y) m) ∂countsLaw (r y))
      (∑ i, ∫ m, scaleGain G (jumpPoint x slot (h a) (j a) m) (slot i) (j a i) (d a i)
        (u a i) (v a i * (r a i : ℝ)) ∂countsLaw (r a)) a := by
  have ev : ∀ᶠ y in nhds a, ∀ i,
      (HasDerivAt (fun z => (r z i : ℝ)) (d y i) y ∧ HasDerivAt (fun z => h z i) (u y i) y ∧
        HasDerivAt (fun z => j z i) (v y i) y ∧ 0 ≤ h y i ∧ 0 ≤ j y i) ∧
      r y i ≤ r a i + 1 ∧ |d y i| ≤ |d a i|+1 ∧ |u y i| ≤ |u a i|+1 ∧ |v y i| ≤ |v a i|+1 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨cd,cu,cv,e⟩ := reg i
    have cr := e.self_of_nhds.1.continuousAt
    have step {f : ℝ → ℝ} (c : ContinuousAt f a) : ∀ᶠ y in nhds a, f y ≤ f a + 1 :=
      (c.eventually_lt continuousAt_const (lt_add_one (f a))).mono fun _ l => l.le
    filter_upwards [e,step cr,step cd.abs,step cu.abs,step cv.abs] with y hy hr hd hu hv
    exact ⟨hy,by exact_mod_cast hr,hd,hu,hv⟩
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp ev
  have z (y) (hy : y ∈ Metric.ball a ε) := sub hy
  exact jumpAverageDerivative (r := r) (h := h) (j := j) (d := d) (u := u) (v := v)
    (R := fun i => r a i + 1) (M := fun i => |d a i|+1)
    (H := fun i => |u a i|+1) (J := fun i => |v a i|+1)
    g bound p slot Metric.isOpen_ball (convex_ball a ε).isPreconnected (Metric.mem_ball_self ep)
    (fun y hy i => (z y hy i).1.1) (fun y hy i => (z y hy i).1.2.1)
    (fun y hy i => (z y hy i).1.2.2.1) (fun y hy i => (z y hy i).1.2.2.2.1)
    (fun y hy i => (z y hy i).1.2.2.2.2) (fun y hy i => (z y hy i).2.1)
    (fun y hy i => (z y hy i).2.2.1) (fun y hy i => (z y hy i).2.2.2.1)
    (fun y hy i => (z y hy i).2.2.2.2)

end SpatialBarrier.Frame

end

/-! ### CapJump -/

section

open Filter
open scoped ContDiff NNReal
namespace SpatialBarrier.Frame

noncomputable def fullCap (B b a : ℝ) := min b (B*a^2)
noncomputable def shortCap (B b K y a : ℝ) := min (fullCap B b a) (K*y*a)
noncomputable def basePart (B b K y w a : ℝ) := w * shortCap B b K y a
noncomputable def jumpSize (B b K y P a : ℝ) :=
  (fullCap B b a - shortCap B b K y a)/(P*a)
noncomputable def jumpRate (w P a : ℝ) := (w*P*a).toNNReal

variable {B b K y a P w : ℝ}

theorem capRegular {f g : ℝ → ℝ} (c : ContDiffAt ℝ 1 f a) (d : ContDiffAt ℝ 1 g a)
    (ne : f a ≠ g a) : ContDiffAt ℝ 1 (fun z => min (f z) (g z)) a ∧
      deriv (fun z => min (f z) (g z)) a =
        if f a < g a then deriv f a else deriv g a := by
  rcases ne.lt_or_gt with l|l
  · have h : (fun z => min (f z) (g z)) =ᶠ[nhds a] f :=
      (c.continuousAt.eventually_lt d.continuousAt l).mono fun _ h => min_eq_left h.le
    rw [ite_eq_left l]
    exact ⟨c.congr_of_eventuallyEq h,h.deriv_eq⟩
  have h : (fun z => min (f z) (g z)) =ᶠ[nhds a] g :=
    (d.continuousAt.eventually_lt c.continuousAt l).mono fun _ h => min_eq_right h.le
  rw [ite_eq_right l.not_gt]
  exact ⟨d.congr_of_eventuallyEq h,h.deriv_eq⟩

theorem fullCapRegular (ne : b ≠ B*a^2) :
    ContDiffAt ℝ 1 (fullCap B b) a ∧ deriv (fullCap B b) a = if b < B*a^2 then 0 else 2*B*a := by
  have h := capRegular (f := fun _ => b) (g := fun t => B*t^2)
    contDiffAt_const (by fun_prop) ne
  have d : HasDerivAt (fun t => B*t^2) (2*B*a) a := by
    convert! ((hasDerivAt_id' a).pow 2).const_mul B using 1
    norm_num
    ring
  rw [d.deriv,deriv_const'] at h
  exact h

theorem shortCapRegular (ne : b ≠ B*a^2) (l : fullCap B b a ≠ K*y*a) :
    ContDiffAt ℝ 1 (shortCap B b K y) a ∧ deriv (shortCap B b K y) a =
      if fullCap B b a < K*y*a then deriv (fullCap B b) a else K*y := by
  have h := capRegular (g := fun t => K*y*t) (fullCapRegular ne).1 (by fun_prop) l
  have d : HasDerivAt (fun t => K*y*t) (K*y) a := by simpa using! (hasDerivAt_id' a).const_mul (K*y)
  rw [d.deriv] at h
  exact h

theorem capJumpRegular (ap : 0 < a) (bp : 0 ≤ b) (big : 0 ≤ B) (kp : 0 ≤ K)
    (yp : 0 ≤ y) (pp : 0 < P) (wp : 0 ≤ w)
    (ne : b ≠ B*a^2) (l : fullCap B b a ≠ K*y*a) :
    RegularJump (jumpRate w P) (fun _ => w*P) (basePart B b K y w) (jumpSize B b K y P)
      (deriv (basePart B b K y w)) (deriv (jumpSize B b K y P)) a := by
  have c := (fullCapRegular ne).1
  have d := (shortCapRegular ne l).1
  have u : ContDiffAt ℝ 1 (basePart B b K y w) a := contDiffAt_const.mul d
  have v : ContDiffAt ℝ 1 (jumpSize B b K y P) a :=
    (c.sub d).div (by fun_prop) (mul_pos pp ap).ne'
  have dc {f : ℝ → ℝ} (h : ContDiffAt ℝ 1 f a) : ContinuousAt (deriv f) a :=
    (show ContDiffAt ℝ 0 (deriv f) a from h.derivWithin (by decide)).continuousAt
  refine ⟨continuousAt_const,dc u,dc v,?_⟩
  filter_upwards [u.eventually (by decide),v.eventually (by decide),lt_mem_nhds ap]
    with z uz vz zp
  refine ⟨?_,(uz.differentiableAt (by decide)).hasDerivAt,
    (vz.differentiableAt (by decide)).hasDerivAt,?_,?_⟩
  · have r : HasDerivAt (fun t => w*P*t) (w*P) z := by simpa using! (hasDerivAt_id' z).const_mul (w*P)
    apply r.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds zp] with t tp
    exact Real.coe_toNNReal _ (by positivity)
  · exact mul_nonneg wp (le_min (le_min bp (by positivity)) (by positivity))
  exact div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by positivity)

end SpatialBarrier.Frame

end

/-! ### CapBalance -/

section

open Filter
namespace SpatialBarrier.Frame

variable {B b K y a P w : ℝ}

theorem capConservation (ap : 0 < a) (pp : 0 < P) (wp : 0 ≤ w) :
    basePart B b K y w a + (jumpRate w P a : ℝ) * jumpSize B b K y P a = w * fullCap B b a := by
  unfold basePart jumpRate jumpSize
  rw [Real.coe_toNNReal _ (by positivity),mul_assoc w P,mul_assoc,mul_div_cancel₀ _ (mul_pos pp ap).ne']
  ring

theorem capBalance (ap : 0 < a) (bp : 0 ≤ b) (big : 0 ≤ B) (kp : 0 ≤ K)
    (yp : 0 ≤ y) (pp : 0 < P) (wp : 0 ≤ w)
    (ne : b ≠ B*a^2) (l : fullCap B b a ≠ K*y*a) :
    deriv (basePart B b K y w) a + w*P*jumpSize B b K y P a +
      deriv (jumpSize B b K y P) a * (jumpRate w P a : ℝ) = w * deriv (fullCap B b) a := by
  have reg := capJumpRegular ap bp big kp yp pp wp ne l
  obtain ⟨r,u,v,_⟩ := reg.2.2.2.self_of_nhds
  have h := ((fullCapRegular ne).1.differentiableAt (by decide)).hasDerivAt.const_mul w
  have d := u.add (r.mul v)
  have eq := d.unique (h.congr_of_eventuallyEq (f₁ := basePart B b K y w +
    (fun z => (jumpRate w P z : ℝ)) * jumpSize B b K y P)
    (Eventually.mono (lt_mem_nhds ap) fun _ q => capConservation (B := B) (b := b) (K := K) (y := y) q pp wp))
  simpa only [add_assoc,mul_comm (deriv (jumpSize B b K y P) a)] using! eq

theorem capSigns (ap : 0 < a) (big : 0 ≤ B) (kp : 0 ≤ K)
    (yp : 0 ≤ y) (wp : 0 ≤ w)
    (ne : b ≠ B*a^2) (l : fullCap B b a ≠ K*y*a) (pp : 0 < P) :
    0 ≤ w * deriv (fullCap B b) a ∧ 0 ≤ deriv (basePart B b K y w) a ∧
    (jumpSize B b K y P a = 0 ∨ deriv (basePart B b K y w) a ≤ w*(P+K)*y) := by
  have f : 0 ≤ deriv (fullCap B b) a := by
    rw [(fullCapRegular ne).2]
    split <;> positivity
  have e : deriv (basePart B b K y w) a = w * deriv (shortCap B b K y) a :=
    (((shortCapRegular ne l).1.differentiableAt (by decide)).hasDerivAt.const_mul w).deriv
  rw [e,(shortCapRegular ne l).2]
  refine ⟨mul_nonneg wp f,?_,?_⟩
  · split <;> exact mul_nonneg wp (by positivity)
  split
  next h =>
    left
    rw [jumpSize,shortCap,min_eq_left h.le,sub_self,zero_div]
  next =>
    right
    linarith only [mul_nonneg (mul_nonneg wp pp.le) yp]

theorem capFloor (ap : 0 < a) (kp : 0 ≤ K) (ya : y ≤ a) (pp : 0 < P)
    (ne : b ≠ B*a^2) (w : ℝ) :
    w * deriv (fullCap B b) a = 0 ∨ (B-K)*a/P ≤ jumpSize B b K y P a := by
  rw [(fullCapRegular ne).2]
  split
  next => exact .inl (mul_zero _)
  next h =>
    right
    have z : fullCap B b a = B*a^2 := min_eq_right (le_of_not_gt h)
    rw [jumpSize,z,div_le_div_iff₀ pp (mul_pos pp ap)]
    have k : shortCap B b K y a ≤ K*y*a := min_le_right _ _
    have t := k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ya kp) ap.le)
    linarith only [mul_le_mul_of_nonneg_right t pp.le]

end SpatialBarrier.Frame

end

/-! ### ScaleBounds -/

section

open Real MeasureTheory
open scoped NNReal ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {L D : ℝ}

theorem scaleBounds (s : SupportsCone G) (p : x ∈ positiveCone (Fin n)) (i : Fin n)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (b : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D)
    {j d h k M Q τ : ℝ} (jp : 0 ≤ j) (dp : 0 ≤ d) (dm : d ≤ M) (hp : 0 ≤ h)
    (hm : j = 0 ∨ h ≤ M*x i) (bal : h + d*j + k = Q)
    (qp : 0 ≤ Q) (tp : 0 < τ) (tu : τ ≤ 1) (qu : Q = 0 ∨ τ ≤ x i + j) :
    0 ≤ scaleGain G x i j d h k ∧ scaleGain G x i j d h k ≤ M*(D*j) + Q*(L+2-log τ) := by
  have a := scalePayment s p i c b jp dp dm hp hm bal
  have u := b _ (stepPos p i jp)
  constructor
  · exact (mul_nonneg qp (u.1 i).1).trans (sub_nonneg.mp a.1)
  rcases qu with z|l
  · rw [z] at a ⊢
    simpa using! a.2
  rw [← stepDiag] at l
  exact (sub_le_iff_le_add.mp a.2).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (u.above tp tu i l) qp))


theorem expectedScaleBounds {ι : Type*} [Fintype ι] (s : SupportsCone G)
    (p : x ∈ positiveCone (Fin n)) (slot : ι → Fin n)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (b : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D)
    (r : ι → ℝ≥0) {z j d h k M Q : ι → ℝ} {τ : ℝ}
    (zp : ∀ i, 0 ≤ z i) (jp : ∀ i, 0 ≤ j i) (dp : ∀ i, 0 ≤ d i)
    (dm : ∀ i, d i ≤ M i) (hp : ∀ i, 0 ≤ h i)
    (hm : ∀ i, j i = 0 ∨ h i ≤ M i*x (slot i))
    (bal : ∀ i, h i + d i*j i + k i = Q i)
    (qp : ∀ i, 0 ≤ Q i) (tp : 0 < τ) (tu : τ ≤ 1)
    (qu : ∀ i, Q i = 0 ∨ τ ≤ x (slot i) + j i) :
    (∑ i, ∫ m, scaleGain G (jumpPoint x slot z j m) (slot i) (j i) (d i) (h i) (k i)
      ∂countsLaw r) ∈ Set.Icc 0 (∑ i, (M i*(D*j i) + Q i*(L+2-log τ))) := by
  let F := fun i m => scaleGain G (jumpPoint x slot z j m) (slot i) (j i) (d i) (h i) (k i)
  let U := fun i => M i*(D*j i) + Q i*(L+2-log τ)
  have aux (i m) : 0 ≤ F i m ∧ F i m ≤ U i := by
    have low := jumpLower x slot zp jp m
    have q : jumpPoint x slot z j m ∈ positiveCone (Fin n) := fun l => (p l).trans_le (low l)
    exact scaleBounds s q _ c b (jp i) (dp i) (dm i) (hp i)
      ((hm i).imp_right fun u => u.trans (mul_le_mul_of_nonneg_left (low _) ((dp i).trans (dm i))))
      (bal i) (qp i) tp tu ((qu i).imp_right fun u => u.trans (add_le_add (low _) le_rfl))
  refine ⟨Finset.sum_nonneg (fun i _ => integral_nonneg fun m => (aux i m).1),?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := countBounded (r := r) (A := F i) (C := U i) (fun m =>
    (abs_of_nonneg (aux i m).1).trans_le (aux i m).2)
  have hle := integral_mono hi (integrable_const (U i)) (fun m => (aux i m).2)
  simpa using! hle

end SpatialBarrier.Frame

end

/-! ### ScaleData -/

section

open MeasureTheory Real
open scoped ContDiff NNReal
namespace SpatialBarrier.Frame

structure ScaleData (n : ℕ) (ι : Type*) where
  x : Fin n → ℝ
  slot : ι → Fin n
  B : ι → ℝ
  b : ι → ℝ
  K : ι → ℝ
  P : ι → ℝ
  w : ι → ℝ
  pos : x ∈ positiveCone (Fin n)
  big : ∀ i, K i < B i
  bp : ∀ i, 0 ≤ b i
  kp : ∀ i, 0 ≤ K i
  pp : ∀ i, 0 < P i
  wp : ∀ i, 0 ≤ w i

namespace ScaleData
variable {n : ℕ} {ι : Type*} (S : ScaleData n ι)

noncomputable def z (a : ℝ) (i : ι) := basePart (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) (S.w i) a
noncomputable def j (a : ℝ) (i : ι) := jumpSize (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) (S.P i) a
noncomputable def r (a : ℝ) (i : ι) := jumpRate (S.w i) (S.P i) a
noncomputable def dz (a : ℝ) (i : ι) := deriv (fun t => S.z t i) a
noncomputable def dj (a : ℝ) (i : ι) := deriv (fun t => S.j t i) a
noncomputable def dr (_ : ℝ) (i : ι) := S.w i * S.P i
noncomputable def factor (i : ι) := S.w i * (S.P i + S.K i)
noncomputable def activeCost (a : ℝ) (i : ι) := S.w i * deriv (fullCap (S.B i) (S.b i)) a

structure OffWall (a : ℝ) : Prop where
  ap : 0 < a
  upper : ∀ i, S.b i ≠ S.B i*a^2
  lower : ∀ i, fullCap (S.B i) (S.b i) a ≠ S.K i * S.x (S.slot i)*a

variable {S} {a : ℝ}

theorem OffWall.regular (h : S.OffWall a) (i : ι) :
    RegularJump (fun t => S.r t i) (fun t => S.dr t i) (fun t => S.z t i) (fun t => S.j t i)
      (fun t => S.dz t i) (fun t => S.dj t i) a :=
  capJumpRegular h.ap (S.bp i) ((S.kp i).trans (S.big i).le) (S.kp i) (S.pos _).le
    (S.pp i) (S.wp i) (h.upper i) (h.lower i)

variable [Fintype ι] {G : (Fin n → ℝ) → ℝ} {A L D : ℝ}
noncomputable def average (S : ScaleData n ι) (G : (Fin n → ℝ) → ℝ) (a : ℝ) :=
  ∫ m, G (jumpPoint S.x S.slot (S.z a) (S.j a) m) ∂countsLaw (S.r a)

noncomputable def velocity (S : ScaleData n ι) (G : (Fin n → ℝ) → ℝ) (a : ℝ) :=
  ∑ i, ∫ m, scaleGain G (jumpPoint S.x S.slot (S.z a) (S.j a) m) (S.slot i)
    (S.j a i) (S.dr a i) (S.dz a i) (S.dj a i * (S.r a i : ℝ)) ∂countsLaw (S.r a)

theorem OffWall.derivative (h : S.OffWall a) (g : RayControl G L D) (bound : ∀ y, |G y| ≤ A) :
    HasDerivAt (S.average G) (S.velocity G a) a := by
  classical
  exact localJumpDerivative (r := S.r) (d := S.dr) (h := S.z) (j := S.j) (u := S.dz) (v := S.dj)
    g bound S.pos S.slot h.regular

end ScaleData
end SpatialBarrier.Frame

end

/-! ### ScaleVelocity -/

section

open Real
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {a τ L D : ℝ}

theorem OffWall.velocityBounds (h : S.OffWall a)
    (s : SupportsCone G)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (b : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D)
    (ya : ∀ i, S.x (S.slot i) ≤ a) (tp : 0 < τ) (tu : τ ≤ 1)
    (floor : ∀ i, τ ≤ (S.B i-S.K i)*a/S.P i) :
    S.velocity G a ∈ Set.Icc 0 (∑ i, (S.factor i*(D*S.j a i) + S.activeCost a i*(L+2-log τ))) := by
  have sg (i) := capSigns h.ap ((S.kp i).trans (S.big i).le) (S.kp i)
    (S.pos (S.slot i)).le (S.wp i) (h.upper i) (h.lower i) (S.pp i)
  have pn (i) := (h.regular i).2.2.2.self_of_nhds.2.2.2
  refine expectedScaleBounds (z := S.z a) (j := S.j a) (d := S.dr a) (h := S.dz a)
    (k := fun i => S.dj a i*(S.r a i : ℝ)) (M := S.factor) (Q := S.activeCost a)
    s S.pos S.slot c b (S.r a) (fun i => (pn i).1) (fun i => (pn i).2)
    (fun i => mul_nonneg (S.wp i) (S.pp i).le)
    (fun i => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (S.kp i)) (S.wp i))
    (fun i => (sg i).2.1) (fun i => (sg i).2.2) ?_ (fun i => (sg i).1) tp tu ?_
  · intro i
    exact capBalance h.ap (S.bp i) ((S.kp i).trans (S.big i).le) (S.kp i)
      (S.pos (S.slot i)).le (S.pp i) (S.wp i) (h.upper i) (h.lower i)
  intro i
  exact (capFloor h.ap (S.kp i) (ya i) (S.pp i) (h.upper i) (S.w i)).imp_right fun l =>
    ((floor i).trans l).trans (le_add_of_nonneg_left (S.pos _).le)

end SpatialBarrier.Frame.ScaleData

end

/-! ### ScaleContinuity -/

section

open Set
namespace SpatialBarrier

theorem gainsOffFinite (s : Finset ℝ) (f : ℝ → ℝ) (d : ℝ → ℝ) (C : ℝ) {a b : ℝ}
    (le : a ≤ b) (c : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, x ∉ s → HasDerivAt f (d x) x ∧ d x ∈ Icc 0 C) :
    f b - f a ∈ Icc 0 (C*(b-a)) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    rcases le.eq_or_lt with rfl|l
    · simp
    have g (x : ℝ) (hx : x ∈ Ioo a b) := h x hx (Finset.notMem_empty _)
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f d l c (fun z hz => (g z hz).1)
    rw [eq_div_iff (sub_pos.mpr l).ne'] at e
    rw [← e]
    exact ⟨mul_nonneg (g x hx).2.1 (sub_nonneg.mpr le),
      mul_le_mul_of_nonneg_right (g x hx).2.2 (sub_nonneg.mpr le)⟩
  | @insert u s _ ih =>
    by_cases inside : u ∈ Ioo a b
    · have l := ih inside.1.le (c.mono (Icc_subset_Icc le_rfl inside.2.le))
        (fun x hx nx => h x ⟨hx.1,hx.2.trans inside.2⟩ (by simp [hx.2.ne,nx]))
      have r := ih inside.2.le (c.mono (Icc_subset_Icc inside.1.le le_rfl))
        (fun x hx nx => h x ⟨inside.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',nx]))
      exact ⟨by linarith only [l.1,r.1],by linarith only [l.2,r.2]⟩
    apply ih le c
    intro x hx nx
    have ne : x ≠ u := fun eq => inside (eq ▸ hx)
    exact h x hx (by simp [ne,nx])

end SpatialBarrier

open MeasureTheory Real Set
open scoped NNReal
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {a b A : ℝ}

theorem continuousScale (S : ScaleData n ι) (p : 0 < a)
    (c : Continuous G) (bound : ∀ y, |G y| ≤ A) :
    ContinuousOn (S.average G) (Icc a b) := by
  let Y := fun t => jumpPoint S.x S.slot (S.z t) (S.j t)
  let F := fun m t => jointMass (S.r t) m * G (Y t m)
  have mass (m) : Continuous (fun t => jointMass (S.r t) m) := by
    unfold jointMass
    apply continuous_finsetProd
    intro i _
    simp only [countMass,ProbabilityTheory.poissonMeasure_real_singleton,r,jumpRate]
    fun_prop
  have obs (m) : ContinuousOn (fun t => Y t m) (Icc a b) := by
    unfold Y jumpPoint z j basePart jumpSize shortCap fullCap
    have nz (i : ι) (t) (h : t ∈ Icc a b) : S.P i*t ≠ 0 :=
      (mul_pos (S.pp i) (p.trans_le h.1)).ne'
    fun_prop (disch := exact nz _)
  have h (m) : ContinuousOn (F m) (Icc a b) :=
    (mass m).continuousOn.mul (c.comp_continuousOn (obs m))
  have u : Summable (fun m => massFactor (S.r b) * jointMass (S.r b) m * A) :=
    (((countsOne (S.r b)).mul_left (massFactor (S.r b))).mul_right A).summable
  have le (m t) (ht : t ∈ Icc a b) : ‖F m t‖ ≤ massFactor (S.r b) * jointMass (S.r b) m * A := by
    have l : S.r t ≤ S.r b := fun i => Real.toNNReal_mono
      (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (S.wp i) (S.pp i).le))
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (jointNonneg _ _)]
    exact mul_le_mul (jointDom l m) (bound _) (abs_nonneg _)
      ((jointNonneg _ _).trans (jointDom l m))
  apply (continuousOn_tsum h u le).congr
  intro t _
  exact (jointSum (r := S.r t) (countBounded (fun m => bound (Y t m)))).tsum_eq.symm

end SpatialBarrier.Frame.ScaleData

end

/-! ### ScaleWalls -/

section

open Real Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S : ScaleData n ι} {a b : ℝ}

noncomputable def walls (S : ScaleData n ι) : Finset ℝ :=
  (Finset.univ.image fun i => √(S.b i / S.B i)) ∪
    (Finset.univ.image fun i => S.b i / (S.K i * S.x (S.slot i)))

theorem away (p : 0 < a) (ya : ∀ i, S.x (S.slot i) ≤ a)
    (k : ∀ i, 0 < S.K i) (ne : a ∉ S.walls) : S.OffWall a := by
  have big (i) := (k i).trans (S.big i)
  constructor
  · exact p
  · intro i eq
    apply ne
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩)
    rw [eq,mul_div_cancel_left₀ _ (big i).ne',sqrt_sq p.le]
  intro i eq
  unfold fullCap at eq
  rcases le_total (S.b i) (S.B i*a^2) with h|h
  · rw [min_eq_left h] at eq
    apply ne
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩)
    rw [eq,mul_div_cancel_left₀ _ (mul_pos (k i) (S.pos _)).ne']
  rw [min_eq_right h] at eq
  have lt := mul_lt_mul_of_pos_right (S.big i) (sq_pos_of_pos p)
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ya i) (S.kp i)) p.le
  linarith only [lt,le,eq]

omit [Fintype ι] in
theorem OffWall.jumpBound (h : S.OffWall a) (le : a ≤ b) (i : ι) :
    S.j a i ≤ S.B i*b/S.P i := by
  have big := (S.kp i).trans (S.big i).le
  have pos : 0 ≤ shortCap (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) a :=
    le_min (le_min (S.bp i) (mul_nonneg big (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (S.kp i) (S.pos _).le) h.ap.le)
  unfold j jumpSize
  rw [div_le_div_iff₀ (mul_pos (S.pp i) h.ap) (S.pp i)]
  have u : fullCap (S.B i) (S.b i) a ≤ S.B i*a^2 := min_le_right _ _
  have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le big) h.ap.le
  linarith only [mul_le_mul_of_nonneg_right ((sub_le_self _ pos).trans u) (S.pp i).le,
    mul_le_mul_of_nonneg_right v (S.pp i).le]

variable {t : ℝ}

noncomputable def jumpBudget (S : ScaleData n ι) (a : ℝ) (i : ι) :=
  if S.K i*S.x (S.slot i)*a ≤ S.b i then S.b i/(S.P i*a) else 0

noncomputable def upperBudget (S : ScaleData n ι) (a b : ℝ) (i : ι) :=
  if S.B i*a^2 ≤ S.b i then S.w i*(2*S.B i*b) else 0

omit [Fintype ι] in
theorem OffWall.jumpBudget_le (h : S.OffWall t) (p : 0 < a) (l : a ≤ t) (i : ι) :
    S.j t i ≤ S.jumpBudget a i := by
  have q := h.ap
  have bp := (S.kp i).trans (S.big i).le
  have u : 0 ≤ shortCap (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) t :=
    le_min (le_min (S.bp i) (mul_nonneg bp (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (S.kp i) (S.pos _).le) q.le)
  unfold jumpBudget j jumpSize
  split
  next =>
    exact div_le_div₀ (S.bp i) ((sub_le_self _ u).trans (min_le_left _ _))
      (mul_pos (S.pp i) p) (mul_le_mul_of_nonneg_left l (S.pp i).le)
  next z =>
    have v : fullCap (S.B i) (S.b i) t ≤ S.K i*S.x (S.slot i)*t :=
      (min_le_left _ _).trans ((le_of_not_ge z).trans
        (mul_le_mul_of_nonneg_left l (mul_nonneg (S.kp i) (S.pos _).le)))
    rw [shortCap,min_eq_left v,sub_self,zero_div]

omit [Fintype ι] in
theorem OffWall.upperBudget_le (h : S.OffWall t) (p : 0 < a) (l : a ≤ t) (u : t ≤ b)
    (i : ι) : S.activeCost t i ≤ S.upperBudget a b i := by
  have big := (S.kp i).trans (S.big i).le
  have bp := p.trans_le (l.trans u)
  have lb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le l 2) big
  unfold activeCost upperBudget
  rw [(fullCapRegular (h.upper i)).2]
  split
  next =>
    rw [mul_zero]
    split
    · exact mul_nonneg (S.wp i) (by positivity)
    exact le_rfl
  next z =>
    rw [ite_eq_left (lb.trans (le_of_not_gt z))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (by positivity)) (S.wp i)

end SpatialBarrier.Frame.ScaleData

end

/-! ### ScaleInterval -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {a b τ L D A : ℝ}

noncomputable def scaleBudget (S : ScaleData n ι) (a b τ L D : ℝ) :=
  ∑ i, (S.factor i * (D*S.jumpBudget a i) + S.upperBudget a b i * (L+2-log τ))

theorem scaleInterval {x y : ℝ} (p : 0 < a) (xa : a ≤ x) (le : x ≤ y) (yb : y ≤ b) (ya : ∀ i, S.x (S.slot i) ≤ a)
    (kp : ∀ i, 0 < S.K i) (tp : 0 < τ) (tu : τ ≤ 1)
    (floor : ∀ i, τ ≤ (S.B i-S.K i)*a/S.P i)
    (s : SupportsCone G) (g : Continuous G) (bound : ∀ y, |G y| ≤ A)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (root : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D)
    (lp : 0 ≤ L) (dp : 0 ≤ D) :
    S.average G y - S.average G x ∈ Icc 0 (S.scaleBudget a b τ L D*(y-x)) := by
  refine gainsOffFinite S.walls _ (S.velocity G) _ le (S.continuousScale (p.trans_le xa) g bound) ?_
  intro t ht ne
  have ht : t ∈ Ioo a b := ⟨xa.trans_lt ht.1,ht.2.trans_le yb⟩
  have h := away (p.trans ht.1) (fun i => (ya i).trans ht.1.le) kp ne
  have r : RayControl G L D :=
    ⟨g,fun y q => ⟨(c y q).differentiableAt (by simp),root y q⟩⟩
  have v := h.velocityBounds s c root (fun i => (ya i).trans ht.1.le) tp tu
    (fun i => (floor i).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.1.le (sub_nonneg.mpr (S.big i).le)) (S.pp i).le))
  refine ⟨h.derivative r bound,v.1,v.2.trans ?_⟩
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.jumpBudget_le p ht.1.le i) dp)
      (mul_nonneg (S.wp i) (add_nonneg (S.pp i).le (S.kp i)))
  exact mul_le_mul_of_nonneg_right (h.upperBudget_le p ht.1.le ht.2.le i)
    (by linarith [log_nonpos tp.le tu])

end SpatialBarrier.Frame.ScaleData

end

/-! ### ScaleWindow -/

section

open Real Set Filter MeasureTheory
open scoped Topology
namespace SpatialBarrier

def scaleWindow := Icc (5/4:ℝ) (7/4)
def scaleBand (t : ℝ) := Ioo (9*t/10) (11*t/10)

variable {t r x C : ℝ} {f : ℝ → ℝ}

theorem bandMem (p : 0 < t) : scaleBand t ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)

theorem windowScale (p : 0 < t) (h : r ∈ scaleWindow) (q : x ∈ scaleBand t) :
    r*x ∈ Ioo t (2*t) := by
  have xp : 0 < x := by linarith [q.1]
  exact ⟨by linarith only [q.1,p,mul_le_mul_of_nonneg_right h.1 xp.le],
    by linarith only [q.2,p,mul_le_mul_of_nonneg_right h.2 xp.le]⟩

theorem windowLip (p : 0 < t) (h : r ∈ scaleWindow)
    (b : ∀ x y, t ≤ x → x ≤ y → y ≤ 2*t → f y - f x ∈ Icc 0 (C*(y-x))) :
    LipschitzOnWith (Real.nnabs (2*C)) (fun x => f (r*x)) (scaleBand t) := by
  have e (x y) (u : x ∈ scaleBand t) (v : y ∈ scaleBand t) (l : x ≤ y) :
      dist (f (r*y)) (f (r*x)) ≤ (Real.nnabs (2*C) : ℝ) * dist y x := by
    have rp : 0 ≤ r := by linarith [h.1]
    have a := b _ _ (windowScale p h u).1.le (mul_le_mul_of_nonneg_left l rp) (windowScale p h v).2.le
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg a.1,abs_of_nonneg (sub_nonneg.mpr l)]
    refine a.2.trans ?_
    rw [← mul_sub,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr l)
    change C*r ≤ |2*C|
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_comm (2:ℝ)]
    exact mul_le_mul (le_abs_self _) (by linarith [h.2]) rp (abs_nonneg _)
  apply LipschitzOnWith.of_dist_le_mul
  intro x u y v
  rcases le_total y x with l|l
  · exact e y x v u l
  rw [dist_comm,dist_comm x y]
  exact e x y u v l

theorem windowInt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow) (p : 0 < t)
    (c : ContinuousOn f (Icc t (2*t))) (q : x ∈ scaleBand t) :
    Integrable (fun r => f (r*x)) ν := by
  have a : ContinuousOn (fun r => f (r*x)) scaleWindow :=
    c.comp (continuousOn_id.mul continuousOn_const)
      (fun _ h => Ioo_subset_Icc_self (windowScale p h q))
  have u : IntegrableOn (fun r => f (r*x)) scaleWindow ν := a.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem supp] at u

end SpatialBarrier

end

/-! ### WindowDerivative -/

section

open Set Filter MeasureTheory
open scoped Topology
namespace SpatialBarrier

variable {t C : ℝ} {f : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem avoidWalls [NullSingletonClass ν] (s : Finset ℝ) (p : 0 < t) :
    ∀ᵐ r ∂ν, r*t ∉ s := by
  have e : {r : ℝ | r*t ∈ s}.Finite :=
    s.finite_toSet.preimage (f := fun r => r*t) (fun _ _ _ _ h => mul_right_cancel₀ p.ne' h)
  simpa [ae_iff] using! e.measure_zero ν

theorem slopeOnWindow {z : ℝ} (u : z ∈ Ioo t (2*t))
    (b : ∀ x y, t ≤ x → x ≤ y → y ≤ 2*t → f y - f x ∈ Icc 0 (C*(y-x)))
    (d : DifferentiableAt ℝ f z) : deriv f z ∈ Icc 0 C := by
  refine isClosed_Icc.mem_of_tendsto d.hasDerivAt.tendsto_slope_zero_right ?_
  have l : ∀ᶠ h : ℝ in 𝓝 0, z+h < 2*t :=
    (continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const (by simpa using! u.2)
  filter_upwards [self_mem_nhdsWithin,l.filter_mono nhdsWithin_le_nhds] with h p le
  change 0 < h at p
  have w := b z (z+h) u.1.le (le_add_of_nonneg_right p.le) le.le
  rw [add_sub_cancel_left] at w
  rw [smul_eq_mul,inv_mul_eq_div]
  exact ⟨div_nonneg w.1 p.le,(div_le_iff₀ p).mpr w.2⟩

theorem windowDerivative [NullSingletonClass ν] (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow)
    (p : 0 < t) (c : ContinuousOn f (Icc t (2*t)))
    (b : ∀ x y, t ≤ x → x ≤ y → y ≤ 2*t → f y - f x ∈ Icc 0 (C*(y-x)))
    (s : Finset ℝ) (d : ∀ x ∈ Ioo t (2*t), x ∉ s → DifferentiableAt ℝ f x) :
    HasDerivAt (fun y => ∫ r, f (r*y) ∂ν) (∫ r, r * deriv f (r*t) ∂ν) t ∧
      (∫ r, r * deriv f (r*t) ∂ν) ∈ Icc 0 (2*C) := by
  have m := bandMem p
  have h : ∀ᵐ r ∂ν, HasDerivAt (fun y => f (r*y)) (r*deriv f (r*t)) t ∧
      r*deriv f (r*t) ∈ Icc 0 (2*C) := by
    filter_upwards [supp,avoidWalls s p] with r hr ne
    have z := windowScale p hr (mem_of_mem_nhds m)
    have a := d _ z ne
    have w := slopeOnWindow z b a
    have rp : 0 ≤ r := by linarith [hr.1]
    have e : HasDerivAt (fun y => r*y) r t := by simpa using! (hasDerivAt_id' t).const_mul r
    refine ⟨?_,mul_nonneg rp w.1,mul_le_mul (by linarith [hr.2]) w.2 w.1 (by norm_num)⟩
    rw [mul_comm r (deriv f _)]
    exact a.hasDerivAt.comp t e
  have meas : Measurable (fun r => r*deriv f (r*t)) :=
    measurable_id.mul ((measurable_deriv f).comp (measurable_id.mul measurable_const))
  obtain ⟨i,der⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun y r => f (r*y)) (bound := fun _ => 2*C) m
    (Eventually.mono m fun y hy => (windowInt supp p c hy).aestronglyMeasurable)
    (windowInt supp p c (mem_of_mem_nhds m)) meas.aestronglyMeasurable
    (supp.mono fun _ hr => windowLip p hr b) (integrable_const _) (h.mono fun _ hr => hr.1)
  refine ⟨der,integral_nonneg_of_ae (h.mono fun _ hr => hr.2.1),?_⟩
  simpa using! integral_mono_ae i (integrable_const (2*C)) (h.mono fun _ hr => hr.2.2)

end SpatialBarrier

end

/-! ### ScaleSeven -/

section

open Real Set MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {a τ L D A : ℝ}

noncomputable def averagedPrice (S : ScaleData n ι) (G : (Fin n → ℝ) → ℝ)
    (ν : Measure ℝ) (t : ℝ) := ∫ r, S.average G (r*t) ∂ν

theorem scaleSeven {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow)
    (p : 0 < a) (ya : ∀ i, S.x (S.slot i) ≤ a)
    (kp : ∀ i, 0 < S.K i) (tp : 0 < τ) (tu : τ ≤ 1)
    (floor : ∀ i, τ ≤ (S.B i-S.K i)*a/S.P i)
    (s : SupportsCone G) (g : Continuous G) (bound : ∀ y, |G y| ≤ A)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (root : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D)
    (lp : 0 ≤ L) (dp : 0 ≤ D) :
    DifferentiableAt ℝ (S.averagedPrice G ν) a ∧
    deriv (S.averagedPrice G ν) a ∈ Icc 0 (2*S.scaleBudget a (2*a) τ L D) := by
  have z := windowDerivative supp p (S.continuousScale p g bound (b := 2*a))
    (fun _ _ hx hxy hy => scaleInterval p hx hxy hy ya kp tp tu floor s g bound c root lp dp)
    S.walls (fun t ht ne =>
      ((away (p.trans ht.1) (fun i => (ya i).trans ht.1.le) kp ne).derivative
        (G := G) (L := L) (D := D) ⟨g,fun y q =>
          ⟨(c y q).differentiableAt (by simp),root y q⟩⟩ bound).differentiableAt)
  exact ⟨z.1.differentiableAt,z.1.deriv.symm ▸ z.2⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### CapAverage -/

section

open MeasureTheory Real Set
namespace SpatialBarrier.Frame

noncomputable def capAverage (ν : Measure ℝ) (B b t : ℝ) := ∫ r, fullCap B b (r*t) ∂ν

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem capAverageDeriv (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow)
    {t B b : ℝ} (p : 0 < t) (bp : 0 < B) :
    DifferentiableAt ℝ (capAverage ν B b) t ∧
    deriv (capAverage ν B b) t ∈ Icc 0 (if B*t^2 ≤ b then 8*B*t else 0) := by
  let C := if B*t^2 ≤ b then 4*B*t else 0
  have c : Continuous (fullCap B b) := by unfold fullCap; fun_prop
  have g (x y) (hx : t ≤ x) (h : x ≤ y) (hy : y ≤ 2*t) :
      fullCap B b y - fullCap B b x ∈ Icc 0 (C*(y-x)) := by
    have xp := p.trans_le hx
    have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le h 2) bp.le
    unfold fullCap C
    refine ⟨sub_nonneg.mpr (min_le_min le_rfl le),?_⟩
    split
    next =>
      refine (show min b (B*y^2) - min b (B*x^2) ≤ B*y^2-B*x^2 from ?_).trans ?_
      · rcases le_total b (B*x^2) with l|l
        · rw [min_eq_left l,min_eq_left (l.trans le)]
          linarith
        rw [min_eq_right l]
        exact sub_le_sub (min_le_right _ _) le_rfl
      have u : x+y ≤ 4*t := by linarith
      linarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)) bp.le]
    next ne =>
      have e := (le_of_not_ge ne).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le hx 2) bp.le)
      rw [min_eq_left e,min_eq_left (e.trans le),sub_self,zero_mul]
  have a := windowDerivative supp p c.continuousOn g {√(b/B)} (by
    intro x hx ne
    have e : b ≠ B*x^2 := by
      intro l
      apply ne
      rw [Finset.mem_singleton,l,mul_div_cancel_left₀ _ bp.ne',sqrt_sq (p.trans hx.1).le]
    exact (fullCapRegular e).1.differentiableAt (by decide))
  have d : HasDerivAt (capAverage ν B b) _ t := a.1
  refine ⟨d.differentiableAt,?_⟩
  rw [d.deriv,show (if B*t^2 ≤ b then 8*B*t else 0) = 2*C by unfold C; split <;> ring]
  exact a.2

end SpatialBarrier.Frame

end

/-! ### ControlledDerivative -/

section

open MeasureTheory Real Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S : ScaleData n ι}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] {t : ℝ}

noncomputable def controlled (S : ScaleData n ι) (I : Finset (Fin n)) (ν : Measure ℝ) (t : ℝ) :=
  (∑ k ∈ I, S.x k) + ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I),
    S.w i * capAverage ν (S.B i) (S.b i) t

theorem controlledDerivative (S : ScaleData n ι) (I : Finset (Fin n))
    (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow) (p : 0 < t) :
    DifferentiableAt ℝ (S.controlled I ν) t ∧
    deriv (S.controlled I ν) t ∈ Icc 0
      (∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I), 2*S.upperBudget t (2*t) i) := by
  let T := Finset.univ.filter (fun i => S.slot i ∈ I)
  have h (i) := capAverageDeriv (b := S.b i) supp p ((S.kp i).trans_lt (S.big i))
  have d (i) (_ : i ∈ T) := (h i).1.hasDerivAt.const_mul (S.w i)
  have g : HasDerivAt (S.controlled I ν) _ t :=
    (HasDerivAt.fun_sum d).const_add (∑ k ∈ I, S.x k)
  refine ⟨g.differentiableAt,?_⟩
  rw [g.deriv]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (S.wp i) (h i).2.1,
    Finset.sum_le_sum fun i _ => ?_⟩
  refine (mul_le_mul_of_nonneg_left (h i).2.2 (S.wp i)).trans_eq ?_
  unfold upperBudget
  split <;> ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### NumeratorDerivative -/

section

open Real Set MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {a τ L D A : ℝ}

noncomputable def numerator (S : ScaleData n ι) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (ν : Measure ℝ) (t : ℝ) :=
  S.averagedPrice G ν t + 4*(-log t)*S.controlled I ν t

theorem numeratorDerivative (I : Finset (Fin n)) {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow)
    (p : 0 < a) (small : a ≤ 1) (ya : ∀ i, S.x (S.slot i) ≤ a)
    (kp : ∀ i, 0 < S.K i) (tp : 0 < τ) (tu : τ ≤ 1)
    (floor : ∀ i, τ ≤ (S.B i-S.K i)*a/S.P i)
    (s : SupportsCone G) (g : Continuous G) (bound : ∀ y, |G y| ≤ A)
    (c : ∀ y ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G y)
    (root : ∀ y ∈ positiveCone (Fin n), RootBounds G y L D)
    (lp : 0 ≤ L) (dp : 0 ≤ D) :
    DifferentiableAt ℝ (S.numerator G I ν) a ∧
    deriv (S.numerator G I ν) a + 4*S.controlled I ν a/a ∈ Icc 0
      (2*S.scaleBudget a (2*a) τ L D + 4*(-log a)*
        ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I), 2*S.upperBudget a (2*a) i) := by
  obtain ⟨f,h⟩ := scaleSeven supp p ya kp tp tu floor s g bound c root lp dp
  obtain ⟨z,k⟩ := S.controlledDerivative I supp p
  have der : HasDerivAt (S.numerator G I ν) _ a :=
    f.hasDerivAt.add ((((hasDerivAt_log p.ne').neg).const_mul 4).mul z.hasDerivAt)
  have e : deriv (S.numerator G I ν) a + 4*S.controlled I ν a/a =
      deriv (S.averagedPrice G ν) a + 4*(-log a)*deriv (S.controlled I ν) a := by
    rw [der.deriv,Pi.neg_apply]
    ring
  have l := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (neg_nonneg.mpr (log_nonpos p.le small))
  rw [e]
  exact ⟨der.differentiableAt,add_nonneg h.1 (mul_nonneg l k.1),
    add_le_add h.2 (mul_le_mul_of_nonneg_left k.2 l)⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### JumpTangent -/

section

open MeasureTheory Real
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} {a A U : ℝ}

theorem jumpTangent [DecidableEq ι] (s : SupportsCone G) (k : Fin n)
    (e : y - x = a • Pi.single k 1) (slot : ι → Fin n)
    (z j u v : ι → ℝ) (r : ι → ℝ≥0)
    (X Y : (ι → ℕ) → Fin n → ℝ)
    (ex : X = jumpPoint x slot z j) (ey : Y = jumpPoint y slot u v)
    (p : ∀ m, X m ∈ positiveCone (Fin n)) (q : ∀ m, Y m ∈ positiveCone (Fin n))
    (b : ∀ w, |G w| ≤ A) (g : Fin n → (ι → ℕ) → ℝ)
    (eg : ∀ i m, g i m = partialPrice (fderiv ℝ G (X m)) i)
    (bg : ∀ i m, |g i m| ≤ U) :
    (∫ m, G (Y m) ∂countsLaw r) - (∫ m, G (X m) ∂countsLaw r) ≤
      a * (∫ m, g k m ∂countsLaw r) +
      ∑ i, ((u i-z i) * (∫ m, g (slot i) m ∂countsLaw r) +
        (v i-j i) * (r i : ℝ) * ∫ m, g (slot i) (m + Pi.single i 1) ∂countsLaw r) := by
  let P := fun i => g (slot i)
  have bp : ∀ i m, |P i m| ≤ U := fun i => bg _
  have sh := driftShift (u-z) (v-j) bp r
  simp only [Pi.sub_apply,P] at sh
  have hi : Integrable (driftTerm (fun i => g (slot i)) (u-z) (v-j)) (countsLaw r) :=
    integrable_finsetSum _ fun i _ => (driftInt (u-z) (v-j) bp r i).2
  rw [← sh,← integral_const_mul,
    ← integral_add ((countBounded (bg k)).const_mul _)
      hi,
    ← integral_sub (countBounded (fun m => b (Y m))) (countBounded (fun m => b (X m)))]
  refine integral_mono
    ((countBounded (fun m => b (Y m))).sub (countBounded (fun m => b (X m))))
    (((countBounded (bg k)).const_mul _).add
      hi) ?_
  intro m
  simp only [Pi.sub_apply,driftTerm]
  have d : Y m - X m = a • Pi.single k 1 +
      ∑ i, ((u i + m i*v i)-(z i + m i*j i)) • (Pi.single (slot i) 1 : Fin n → ℝ) := by
    rw [ey,ex,jumpPoint,jumpPoint,add_sub_add_comm,e,← Finset.sum_sub_distrib]
    simp only [sub_smul]
  have h := s _ (p m) _ (q m)
  rw [d,map_add,map_sum,map_smul,smul_eq_mul] at h
  apply le_trans (show G (Y m) - G (X m) ≤ _ from sub_le_iff_le_add'.mpr h)
  rw [eg]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  simp only [eg,partialPrice,map_smul,smul_eq_mul]
  exact le_of_eq (by ring)

end SpatialBarrier.Frame

end

/-! ### CapTangent -/

section

open MeasureTheory Real
namespace SpatialBarrier.Frame

theorem capTangent {B b d K x y w a P g h : ℝ}
    (ap : 0 < a) (pp : 0 < P) (wp : 0 ≤ w)
    (gh : h ≤ g) (hp : 0 ≤ h)
    (tie : jumpSize B b K x P a = 0 → h = g) :
    (basePart B d K y w a - basePart B b K x w a)*g +
      (jumpSize B d K y P a - jumpSize B b K x P a)*(jumpRate w P a : ℝ)*h ≤
      (y-x)*(w*K*a*(g-h)) + (d-b)*(if b ≤ B*a^2 then w*h else 0) := by
  have bal := capConservation (B := B) (b := d) (K := K) (y := y) ap pp wp
  have old := capConservation (B := B) (b := b) (K := K) (y := x) ap pp wp
  have low : (basePart B d K y w a - basePart B b K x w a)*(g-h) ≤
      (y-x)*(w*K*a*(g-h)) := by
    rcases le_total (fullCap B b a) (K*x*a) with e|e
    · rw [tie (by rw [jumpSize,shortCap,min_eq_left e,sub_self,zero_div])]
      simp
    have u : shortCap B d K y a ≤ K*y*a := min_le_right _ _
    have l : shortCap B b K x a = K*x*a := min_eq_right e
    rw [basePart,basePart,l]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u wp) (sub_nonneg.mpr gh)]
  have high : (w*fullCap B d a - w*fullCap B b a)*h ≤
      (d-b)*(if b ≤ B*a^2 then w*h else 0) := by
    split
    next e =>
      rw [show fullCap B b a = b from min_eq_left e]
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show fullCap B d a ≤ d from min_le_left _ _) wp) hp]
    next e =>
      rw [show fullCap B b a = B*a^2 from min_eq_right (le_of_not_ge e)]
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show fullCap B d a ≤ B*a^2 from min_le_right _ _) wp) hp]
  linarith only [low,high,congrArg (fun z : ℝ => z*h) bal,congrArg (fun z : ℝ => z*h) old]

end SpatialBarrier.Frame

end

/-! ### Cloud -/

section

open MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι)

noncomputable def baseAt (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ) (i : ι) :=
  basePart (S.B i) (b i) (S.K i) (x (S.slot i)) (S.w i) a

noncomputable def sizeAt (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ) (i : ι) :=
  jumpSize (S.B i) (b i) (S.K i) (x (S.slot i)) (S.P i) a

variable [Fintype ι]

noncomputable def cloud (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ) :=
  jumpPoint x S.slot (S.baseAt a x b) (S.sizeAt a x b)

noncomputable def valueAt (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ) :=
  ∫ m, G (S.cloud a x b m) ∂countsLaw (S.r a)

noncomputable def priceAt (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ)
    (k : Fin n) (m : ι → ℕ) :=
  partialPrice (fderiv ℝ G (S.cloud a x b m)) k

variable {a L D : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : ι → ℝ}

omit [Fintype ι] in
theorem partsPos (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i) (i : ι) :
    0 ≤ S.baseAt a x b i ∧ 0 ≤ S.sizeAt a x b i := by
  have big := (S.kp i).trans (S.big i).le
  have kp := S.kp i
  have xp := q (S.slot i)
  have bp := u i
  refine ⟨mul_nonneg (S.wp i) ?_,div_nonneg (sub_nonneg.mpr (min_le_left _ _))
    (mul_pos (S.pp i) p).le⟩
  unfold shortCap fullCap
  positivity

theorem cloudPos (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i) (m : ι → ℕ) :
    x ≤ S.cloud a x b m ∧ S.cloud a x b m ∈ positiveCone (Fin n) := by
  have h := jumpLower x S.slot (fun i => (S.partsPos p q u i).1) (fun i =>
    (S.partsPos p q u i).2) m
  exact ⟨h,fun i => (q i).trans_le (h i)⟩

theorem priceRange (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (k : Fin n) (m : ι → ℕ) :
    S.priceAt G a x b k m ∈ Set.Icc 0 (L+2-log (min (x k) 1)) := by
  have c := S.cloudPos p q u m
  have r := (g.2 _ c.2).2
  exact ⟨(r.1 k).1,r.above (lt_min (q k) one_pos) (min_le_right _ _) k
    ((min_le_left _ _).trans (c.1 k))⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### CapDelta -/

section

open Real Set
namespace SpatialBarrier.Frame

theorem capDelta {B b K x y w a P t : ℝ} (ap : 0 < a) (pp : 0 < P) (wp : 0 ≤ w)
    (kp : 0 ≤ K) (e : y-x ∈ Icc 0 t) (m : ℕ) :
    |(basePart B b K y w a + m*jumpSize B b K y P a) -
      (basePart B b K x w a + m*jumpSize B b K x P a)| ≤
        (w*K*a + m*(K/P))*t := by
  have l : K*x*a ≤ K*y*a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_nonneg.mp e.1) kp) ap.le
  have u : K*y*a - K*x*a ≤ K*t*a := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e.2 kp) ap.le]
  have low : 0 ≤ shortCap B b K y a - shortCap B b K x a :=
    sub_nonneg.mpr (min_le_min le_rfl l)
  have high : shortCap B b K y a - shortCap B b K x a ≤ K*t*a := by
    unfold shortCap
    rcases le_total (fullCap B b a) (K*x*a) with h|h
    · rw [min_eq_left (h.trans l),min_eq_left h,sub_self]
      exact (sub_nonneg.mpr l).trans u
    rw [min_eq_right h]
    exact (sub_le_sub (min_le_right _ _) le_rfl).trans u
  have j : jumpSize B b K x P a - jumpSize B b K y P a ∈ Icc 0 (K/P*t) := by
    rw [jumpSize,jumpSize,← sub_div,sub_sub_sub_cancel_left]
    refine ⟨div_nonneg low (mul_pos pp ap).le, (div_le_iff₀ (mul_pos pp ap)).mpr ?_⟩
    exact high.trans_eq (by field_simp)
  have mp : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  unfold basePart
  apply abs_le.mpr
  constructor <;> linarith only [mul_nonneg wp low,mul_le_mul_of_nonneg_left high wp,
    mul_nonneg mp j.1,mul_le_mul_of_nonneg_left j.2 mp]

end SpatialBarrier.Frame

end

/-! ### MovedPrice -/

section

open MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : ι → ℝ}

noncomputable def meanPrice (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ)
    (k : Fin n) :=
  ∫ m, S.priceAt G a x b k m ∂countsLaw (S.r a)

noncomputable def movedPrice (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ)
    (i : ι) :=
  ∫ m, S.priceAt G a x b (S.slot i) (m + Pi.single i 1) ∂countsLaw (S.r a)

theorem movedRange (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (s : SupportsCone G) (i : ι) :
    0 ≤ S.movedPrice G a x b i ∧ S.movedPrice G a x b i ≤ S.meanPrice G a x b (S.slot i) ∧
    (S.sizeAt a x b i = 0 → S.movedPrice G a x b i = S.meanPrice G a x b (S.slot i)) := by
  have h := S.priceRange p q u g (S.slot i)
  have B (m) := (abs_of_nonneg (h m).1).trans_le (h m).2
  have e (m : ι → ℕ) : S.cloud a x b (m + Pi.single i 1) =
      stepPoint (S.cloud a x b m) (S.slot i) (S.sizeAt a x b i) := jumpShift _ _ _ _ _ _
  refine ⟨integral_nonneg (fun _ => (h _).1),integral_mono
    (countBounded (fun m => B (m + Pi.single i 1))) (countBounded B) ?_,?_⟩
  · intro m
    unfold priceAt
    simp only [e]
    exact (s.step (S.cloudPos p q u m).2 _ (S.partsPos p q u i).2).2
  intro z
  unfold movedPrice meanPrice priceAt
  simp only [e,z,stepPoint,zero_smul,add_zero]

end SpatialBarrier.Frame.ScaleData

end

/-! ### CloudTangent -/

section

open MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : ι → ℝ}


noncomputable def ownSlope (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ)
    (k : Fin n) :=
  S.meanPrice G a x b k + ∑ i, (Pi.single k 1 : Fin n → ℝ) (S.slot i) *
    (S.w i*S.K i*a*(S.meanPrice G a x b (S.slot i)-S.movedPrice G a x b i))

noncomputable def donorSlope (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ)
    (i : ι) :=
  if b i ≤ S.B i*a^2 then S.w i*S.movedPrice G a x b i else 0

theorem cloudTangent {A t : ℝ} (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (s : SupportsCone G) (bound : ∀ v, |G v| ≤ A)
    (k : Fin n) {y : Fin n → ℝ} {d : ι → ℝ} (h : y ∈ positiveCone (Fin n)) (w : ∀ i, 0 ≤ d i)
    (e : y-x = t • Pi.single k 1) :
    S.valueAt G a y d - S.valueAt G a x b ≤
      t*S.ownSlope G a x b k + ∑ i, (d i-b i)*S.donorSlope G a x b i := by
  obtain ⟨τ,tp,low⟩ := commonSmall x q
  have bg (l m) : |S.priceAt G a x b l m| ≤ L+2-log (min τ 1) := by
    have c := S.cloudPos p q u m
    have r := (g.2 _ c.2).2
    rw [abs_of_nonneg (S.priceRange p q u g l m).1]
    exact r.above (lt_min tp one_pos) (min_le_right _ _) l
      ((min_le_left _ _).trans ((low _).le.trans (c.1 _)))
  apply (jumpTangent s k e S.slot (S.baseAt a x b) (S.sizeAt a x b) (S.baseAt a y d)
    (S.sizeAt a y d) (S.r a) (S.cloud a x b) (S.cloud a y d) rfl rfl
    (fun m => (S.cloudPos p q u m).2) (fun m => (S.cloudPos p h w m).2)
    bound (S.priceAt G a x b) (fun _ _ => rfl) bg).trans
  rw [ownSlope,mul_add,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨hp,gh,tie⟩ := S.movedRange p q u g s i
  have z := capTangent (B := S.B i) (b := b i) (d := d i) (K := S.K i)
    (x := x (S.slot i)) (y := y (S.slot i)) p (S.pp i) (S.wp i) gh hp tie
  have f := congrFun e (S.slot i)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at f
  rw [f,mul_assoc t] at z
  exact z

end SpatialBarrier.Frame.ScaleData

end

/-! ### PriceContinuous -/

section

open MeasureTheory Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a L D t : ℝ} {G : (Fin n → ℝ) → ℝ} {x : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

theorem priceContinuous (p : 0 < a) (q : x t ∈ positiveCone (Fin n))
    (u : ∀ᶠ r in 𝓝 t, ∀ i, 0 ≤ b r i) (cx : ContinuousAt x t) (cb : ContinuousAt b t)
    (g : RayControl G L D) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (k : Fin n) (M : (ι → ℕ) → ι → ℕ) :
    ContinuousAt (fun r => ∫ m, S.priceAt G a (x r) (b r) k (M m) ∂countsLaw (S.r a)) t := by
  let τ := min (x t k/2) 1
  have tp : 0 < τ := lt_min (half_pos (q k)) one_pos
  have low : ∀ᶠ r in 𝓝 t, ∀ j, x t j/2 < x r j := by
    rw [eventually_all]
    exact fun j => ((continuous_apply j).continuousAt.comp cx).eventually
      (lt_mem_nhds (half_lt_self (q j)))
  unfold ContinuousAt
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r m => S.priceAt G a (x r) (b r) k (M m)) (fun _ => L+2-log τ)
    (Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [low,u] with r hr ur
    refine Eventually.of_forall fun m => ?_
    have qr : x r ∈ positiveCone (Fin n) := fun j => (half_pos (q j)).trans (hr j)
    have z := S.cloudPos p qr ur (M m)
    rw [Real.norm_eq_abs,abs_of_nonneg (S.priceRange p qr ur g k (M m)).1]
    exact (g.2 _ z.2).2.above tp (min_le_right _ _) k
      ((min_le_left _ _).trans ((hr _).le.trans (z.1 _)))
  refine Eventually.of_forall fun m => ?_
  have z := S.cloudPos p q u.self_of_nhds (M m)
  have f : ContinuousAt (fun r => S.cloud a (x r) (b r) (M m)) t := by
    have cc : Continuous (fun v : (Fin n → ℝ) × (ι → ℝ) => S.cloud a v.1 v.2 (M m)) := by
      unfold cloud jumpPoint baseAt sizeAt basePart jumpSize shortCap fullCap
      fun_prop
    exact cc.continuousAt.comp (cx.prodMk cb)
  have h : ContDiffAt ℝ 1 (fderiv ℝ G) (S.cloud a (x t) (b t) (M m)) :=
    (c _ z.2).fderiv_right (by decide)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : Fin n → ℝ)).continuous.continuousAt.tendsto.comp
    (h.continuousAt.tendsto.comp f.tendsto))

end SpatialBarrier.Frame.ScaleData

end

/-! ### SupportingDerivative -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame

theorem supportingDerivative {F g : ℝ → ℝ} {a : ℝ} (c : ContinuousAt g a)
    (h : ∀ᶠ t in 𝓝 a, F t - F a ≤ (t-a)*g a ∧ F a - F t ≤ (a-t)*g t) :
    HasDerivAt F (g a) a := by
  have tg := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have lo := tg.min (tendsto_const_nhds (x := g a))
  have hi := tg.max (tendsto_const_nhds (x := g a))
  rw [min_self] at lo
  rw [max_self] at hi
  apply hasDerivAt_iff_tendsto_slope.mpr
  have he : ∀ᶠ t in 𝓝[≠] a, min (g t) (g a) ≤ slope F a t ∧
      slope F a t ≤ max (g t) (g a) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht nt
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show t ≠ a from nt) with l|l
    · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr l)).mpr
        (by linarith only [ht.1])),((div_le_iff_of_neg (sub_neg.mpr l)).mpr
          (by linarith only [ht.2])).trans (le_max_left _ _)⟩
    exact ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr l)).mpr
      (by linarith only [ht.2])),((div_le_iff₀ (sub_pos.mpr l)).mpr
        (by linarith only [ht.1])).trans (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (he.mono fun _ => And.left)
    (he.mono fun _ => And.right)

end SpatialBarrier.Frame

end

/-! ### OwnDerivative -/

section

open MeasureTheory Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D A : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : ι → ℝ}

theorem ownDerivative (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (s : SupportsCone G) (bound : ∀ v, |G v| ≤ A)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (k : Fin n) :
    HasDerivAt (fun r => S.valueAt G a (stepPoint x k r) b) (S.ownSlope G a x b k) 0 := by
  let y := stepPoint x k
  have cx : ContinuousAt y 0 := by unfold y stepPoint; fun_prop
  have eq : y 0 = x := by simp [y,stepPoint]
  have q0 : y 0 ∈ positiveCone (Fin n) := eq.symm ▸ q
  have pc := S.priceContinuous (b := fun _ => b) p q0 (Eventually.of_forall fun _ => u)
    cx continuousAt_const g c
  have h : ContinuousAt (fun r => S.ownSlope G a (y r) b k) 0 := by
    unfold ownSlope
    apply ContinuousAt.add (pc k id)
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => ?_
    exact continuousAt_const.mul (continuousAt_const.mul
      ((pc (S.slot i) id).sub (pc (S.slot i) (fun m => m + Pi.single i 1))))
  have good : ∀ᶠ r in 𝓝 (0 : ℝ), y r ∈ positiveCone (Fin n) := by
    change ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, 0 < y r j
    rw [eventually_all]
    exact fun j => ((continuous_apply j).continuousAt.comp cx).eventually (lt_mem_nhds (q0 j))
  have e (r t : ℝ) : y r - y t = (r-t) • Pi.single k 1 := by
    simp only [y,stepPoint,sub_smul,add_sub_add_left_eq_sub]
  have z : HasDerivAt (fun r => S.valueAt G a (y r) b) (S.ownSlope G a (y 0) b k) 0 := by
    apply supportingDerivative h
    filter_upwards [good] with r hr
    constructor
    · simpa only [sub_self,zero_mul,Finset.sum_const_zero,add_zero] using!
        S.cloudTangent p q0 u g s bound k hr u (e r 0)
    simpa only [sub_self,zero_mul,Finset.sum_const_zero,add_zero] using!
      S.cloudTangent p hr u g s bound k q0 u (e 0 r)
  rw [eq] at z
  exact z

end SpatialBarrier.Frame.ScaleData

end

/-! ### OwnRange -/

section

open MeasureTheory Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : ι → ℝ}

theorem ownRange (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (s : SupportsCone G) (k : Fin n) :
    S.ownSlope G a x b k ∈ Set.Icc
      (jointMass (S.r a) 0 * S.priceAt G a x b k 0)
      ((1+∑ i, S.w i*S.K i*a)*(L+2-log (min (x k) 1))) := by
  let U := L+2-log (min (x k) 1)
  have h := S.priceRange p q u g k
  have hi : Integrable (S.priceAt G a x b k) (countsLaw (S.r a)) :=
    countBounded fun m => (abs_of_nonneg (h m).1).trans_le (h m).2
  have le : S.meanPrice G a x b k ≤ U := by
    simpa [meanPrice] using! integral_mono hi (integrable_const U) (fun m => (h m).2)
  have lo : jointMass (S.r a) 0 * S.priceAt G a x b k 0 ≤ S.meanPrice G a x b k :=
    ((jointSum hi).summable.le_tsum 0 (fun m _ => mul_nonneg (jointNonneg _ _) (h m).1)).trans_eq
      (jointSum hi).tsum_eq
  unfold ownSlope
  constructor
  · refine lo.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_))
    have e := S.movedRange p q u g s i
    exact mul_nonneg (by simp [Pi.single_apply]; split <;> norm_num)
      (mul_nonneg (mul_nonneg (mul_nonneg (S.wp _) (S.kp _)) p.le) (sub_nonneg.mpr e.2.1))
  rw [add_mul,one_mul,Finset.sum_mul]
  refine add_le_add le (Finset.sum_le_sum fun i _ => ?_)
  have z := mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) p.le
  by_cases e : S.slot i = k
  · rw [e,Pi.single_eq_same,one_mul]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (S.movedRange p q u g s i).1).trans le) z
  rw [Pi.single_eq_of_ne e,zero_mul]
  exact mul_nonneg z ((h 0).1.trans (h 0).2)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PriceRise -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {a L D δ : ℝ}

theorem priceRise (p : x ∈ positiveCone (Fin n)) (i k : Fin n) (ap : 0 ≤ a)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D) :
    √(x i)*√(x k)*|partialPrice (fderiv ℝ G (stepPoint x i a)) k -
      partialPrice (fderiv ℝ G x) k| ≤ D*a := by
  rcases ap.eq_or_lt with e|e
  · simp [← e,stepPoint]
  let v : Fin n → ℝ := Pi.single i 1
  let g := fun t => partialPrice (fderiv ℝ G (stepPoint x i t)) k
  let h := fun t => fderiv ℝ (fderiv ℝ G) (stepPoint x i t) v (Pi.single k 1)
  have f (t) (ht : 0 ≤ t) : HasDerivAt g (h t) t := by
    have d : HasDerivAt (stepPoint x i) v t := by
      change HasDerivAt (fun r : ℝ => x + r • v) v t
      simpa using! (((hasDerivAt_id' t).smul_const v).const_add x)
    have l : ContDiffAt ℝ 1 (fderiv ℝ G) (stepPoint x i t) :=
      (c _ (stepPos p i ht)).fderiv_right (by decide)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((l.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t d)
  obtain ⟨t,ht,z⟩ := exists_hasDerivAt_eq_slope g h e
    (fun r hr => (f r hr.1).continuousAt.continuousWithinAt) (fun r hr => f r hr.1.le)
  rw [sub_zero,eq_div_iff e.ne'] at z
  have le (j) : x j ≤ stepPoint x i t j := by
    change x j ≤ x j + t*(Pi.single i 1 : Fin n → ℝ) j
    exact le_add_of_nonneg_right (mul_nonneg ht.1.le (by simp [Pi.single_apply]; split <;> norm_num))
  have h0 : g 0 = partialPrice (fderiv ℝ G x) k := by simp [g,stepPoint]
  change _ * |g a - _| ≤ _
  rw [← h0,← z,abs_mul,abs_of_pos e,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ e.le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (sqrt_le_sqrt (le i))
    (sqrt_le_sqrt (le k)) (sqrt_nonneg _) (sqrt_nonneg _)) (abs_nonneg _)).trans
      ((b _ (stepPos p i ht.1.le)).2 i k)

end SpatialBarrier.Frame

end

/-! ### PriceSpace -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {a L D δ : ℝ}

theorem priceSpace {z : Fin n → ℝ} (p : x ∈ positiveCone (Fin n)) (q : y ∈ positiveCone (Fin n))
    (i k : Fin n) (e : y-x = a • Pi.single i 1) (l : z ≤ x) (u : z ≤ y)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D) :
    √(z i)*√(z k)*|partialPrice (fderiv ℝ G y) k -
      partialPrice (fderiv ℝ G x) k| ≤ D*|a| := by
  rcases le_total 0 a with ap|an
  · have h := priceRise p i k ap c b
    rw [show stepPoint x i a = y by rw [stepPoint,← e]; abel] at h
    rw [abs_of_nonneg ap]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (sqrt_le_sqrt (l i))
      (sqrt_le_sqrt (l k)) (sqrt_nonneg _) (sqrt_nonneg _)) (abs_nonneg _)).trans h
  have h := priceRise q i k (neg_nonneg.mpr an) c b
  rw [show stepPoint y i (-a) = x by rw [stepPoint,neg_smul,← e]; abel] at h
  rw [abs_of_nonpos an,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (sqrt_le_sqrt (u i))
    (sqrt_le_sqrt (u k)) (sqrt_nonneg _) (sqrt_nonneg _)) (abs_nonneg _)).trans h

end SpatialBarrier.Frame

end

/-! ### CloudDelta -/

section

open Set Real MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t : ℝ} {x y : Fin n → ℝ} {b : ι → ℝ}

noncomputable def loadAt (a : ℝ) (m : ι → ℕ) :=
  1 + ∑ i, (S.w i*S.K i*a + m i*(S.K i/S.P i))

theorem cloudDelta (p : 0 < a) (k : Fin n) (tp : 0 ≤ t)
    (e : y - x = t • Pi.single k 1) (b : ι → ℝ) (m : ι → ℕ) :
    ∃ r : ℝ, S.cloud a y b m - S.cloud a x b m = r • Pi.single k 1 ∧
      |r| ≤ S.loadAt a m*t := by
  let d := fun i => (S.baseAt a y b i + m i*S.sizeAt a y b i) -
    (S.baseAt a x b i + m i*S.sizeAt a x b i)
  have inc (l) : y l - x l = t*(Pi.single k 1 : Fin n → ℝ) l := congrFun e l
  refine ⟨t + ∑ i, d i,?_,?_⟩
  · unfold cloud jumpPoint
    rw [add_sub_add_comm,e,← Finset.sum_sub_distrib,add_smul,Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    by_cases h : S.slot i = k
    · unfold d
      rw [h]
    have f := inc (S.slot i)
    rw [Pi.single_eq_of_ne h,mul_zero] at f
    simp [d,baseAt,sizeAt,sub_eq_zero.mp f]
  rw [loadAt,add_mul,one_mul,Finset.sum_mul]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg tp]
  refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_))
  apply capDelta p (S.pp i) (S.wp i) (S.kp i)
  rw [inc]
  simp only [Pi.single_apply]
  split <;> simp [tp]

end SpatialBarrier.Frame.ScaleData

end

/-! ### CountInput -/

section

namespace SpatialBarrier

/-- At the intermediate member value the added jump dominates the
largest possible increase at fixed scale, uniformly in the counts. -/
theorem extraJump (y u p t a L P K c : ℝ) (hy : 0 ≤ y) (yu : y ≤ u)
    (alt : u = y ∨ u ≤ c * p / t) (hp : 0 ≤ p) (ht : 0 < t)
    (ha : 0 < a) (atwo : a ≤ 2*t) (hl : 0 < L) (hP : 0 < P) (hk : 0 ≤ K)
    (small : 2*L*(K+2*P)*c ≤ 1) :
    2*(u-y) ≤ max (p/L-K*a*y) 0 / (P*a) := by
  rcases alt with rfl|alt
  · rw [sub_self, mul_zero]
    exact div_nonneg (le_max_right _ _) (by positivity)
  have up := (le_div_iff₀ ht).mp alt
  have h1 : L * a * (K+2*P) * u ≤ p := by
    have hu := hy.trans yu
    have h := mul_le_mul_of_nonneg_left atwo
      (show 0 ≤ L * (K+2*P) * u by positivity)
    have h' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2*L*(K+2*P) by positivity)
    linarith only [h, h', mul_le_mul_of_nonneg_right small hp]
  apply (le_div_iff₀ (by positivity : 0 < P*a)).mpr
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le, le_div_iff₀ hl]
  linarith only [h1, mul_le_mul_of_nonneg_left yu
    (show 0 ≤ L*K*a by positivity), show 0 ≤ P*a*y*L by positivity]

variable {ι : Type*} [Fintype ι]

noncomputable def countInput (cap slope denom weight : ι → ℝ) (n : ι → ℕ) (y : ℝ) : ℝ :=
  y + ∑ i, (weight i * min (cap i) (slope i * y) +
    (n i : ℝ) * ((cap i - min (cap i) (slope i * y)) / denom i))

theorem countInputGrowth (cap slope denom weight : ι → ℝ) (n : ι → ℕ)
    (hs : ∀ i, 0 ≤ slope i) (hd : ∀ i, 0 ≤ denom i) (hw : ∀ i, 0 ≤ weight i)
    (short : ∑ i, weight i * slope i ≤ 1) (y u : ℝ) (yu : y ≤ u) :
    countInput cap slope denom weight n u ≤ countInput cap slope denom weight n y + 2*(u-y) := by
  let F := fun i z => weight i * min (cap i) (slope i * z) +
    (n i : ℝ) * ((cap i - min (cap i) (slope i * z)) / denom i)
  have step (i : ι) : F i u - F i y ≤ weight i * slope i * (u-y) := by
    have le := mul_le_mul_of_nonneg_left yu (hs i)
    have mx := min_le_min (le_refl (cap i)) le
    have j := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_sub (le_refl (cap i)) mx) (hd i))
      (Nat.cast_nonneg (α := ℝ) (n i))
    have h : min (cap i) (slope i * u) - min (cap i) (slope i * y) ≤
        slope i * (u-y) := by
      rw [mul_sub]
      rcases le_total (cap i) (slope i * y) with h|h
      · rw [min_eq_left h, min_eq_left (h.trans le)]
        linarith
      · rw [min_eq_right h]
        exact sub_le_sub (min_le_right _ _) le_rfl
    unfold F
    linarith only [j, mul_le_mul_of_nonneg_left h (hw i)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  change u + (∑ i, F i u) ≤ y + (∑ i, F i y) + 2*(u-y)
  linarith [mul_le_mul_of_nonneg_right short (sub_nonneg.mpr yu)]

end SpatialBarrier

end

/-! ### CountMean -/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

theorem countMean (r : ι → ℝ≥0) (i : ι) :
    (∫ n : ι → ℕ, (n i : ℝ) ∂Measure.pi (fun j => poissonMeasure (r j))) = r i := by
  classical
  have h := jointShift r i (fun _ => 1) (by simpa using! countInt r i) (integrable_const _)
  simpa using! h

theorem countInputLower (cap slope denom weight : ι → ℝ)
    (hc : ∀ i, 0 ≤ cap i) (hs : ∀ i, 0 ≤ slope i) (hd : ∀ i, 0 < denom i)
    (hw : ∀ i, 0 ≤ weight i) (n : ι → ℕ) {y : ℝ} (p : 0 ≤ y) :
    y ≤ countInput cap slope denom weight n y := by
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  exact add_nonneg (mul_nonneg (hw i) (le_min (hc i) (mul_nonneg (hs i) p)))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (hd i).le))

theorem countInputMean (cap slope denom weight : ι → ℝ) (r : ι → ℝ≥0)
    (hd : ∀ i, 0 < denom i) (rate : ∀ i, (r i : ℝ) = weight i * denom i) (y : ℝ) :
    Integrable (fun n => countInput cap slope denom weight n y)
      (Measure.pi (fun j => poissonMeasure (r j))) ∧
    (∫ n, countInput cap slope denom weight n y ∂Measure.pi (fun j => poissonMeasure (r j))) =
      y + ∑ i, weight i * cap i := by
  let μ := Measure.pi (fun j => poissonMeasure (r j))
  let h := fun i => min (cap i) (slope i * y)
  let d := fun i => (cap i - h i) / denom i
  have term (i) (_ : i ∈ Finset.univ) :
      Integrable (fun n : ι → ℕ => weight i * h i + n i * d i) μ :=
    (integrable_const _).add ((countInt r i).mul_const _)
  have s := integrable_finsetSum _ term
  refine ⟨(integrable_const _).add s,?_⟩
  change (∫ n : ι → ℕ, y + ∑ i, (weight i * h i + n i * d i) ∂μ) = _
  rw [integral_add (integrable_const _) s,integral_finsetSum _ term]
  simp only [integral_const,probReal_univ,one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold μ
  rw [integral_add (integrable_const _) ((countInt r i).mul_const (d i)),integral_const,
    probReal_univ,one_smul,integral_mul_const,countMean,rate]
  unfold d
  rw [mul_assoc,mul_div_cancel₀ _ (hd i).ne']
  ring

end SpatialBarrier

end

/-! ### LoadMean -/

section

open MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι) {a : ℝ}

noncomputable def loadBound (a : ℝ) :=
  1 + ∑ i, (2*(S.w i*S.K i*a) + S.K i/S.P i)

theorem loadMono (m l : ι → ℕ) (h : m ≤ l) : S.loadAt a m ≤ S.loadAt a l := by
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (div_nonneg (S.kp i) (S.pp i).le)))

theorem loadMean (p : 0 < a) :
    Integrable (fun m => S.loadAt a (m+1)) (countsLaw (S.r a)) ∧
    (∫ m, S.loadAt a (m+1) ∂countsLaw (S.r a)) = S.loadBound a := by
  let μ := countsLaw (S.r a)
  have term (i) (_ : i ∈ Finset.univ) :
      Integrable (fun m : ι → ℕ => S.w i*S.K i*a + ((m i : ℝ)+1)*(S.K i/S.P i)) μ :=
    (integrable_const _).add (((countInt (S.r a) i).add (integrable_const 1)).mul_const _)
  have s := integrable_finsetSum _ term
  simp only [loadAt,Pi.add_apply,Pi.one_apply,Nat.cast_add,Nat.cast_one]
  refine ⟨(integrable_const _).add s,?_⟩
  rw [integral_add (integrable_const _) s,integral_finsetSum _ term,integral_const,
    probReal_univ,one_smul,loadBound]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := countInt (S.r a) i
  have hj : Integrable (fun m : ι → ℕ => (m i : ℝ)+1)
      (Measure.pi fun j => ProbabilityTheory.poissonMeasure (S.r a j)) := hi.add (integrable_const 1)
  unfold μ countsLaw
  rw [integral_add (integrable_const _) (hj.mul_const _),
    integral_const,integral_mul_const,integral_add hi (integrable_const 1),countMean]
  have w := S.wp i
  have pp := S.pp i
  simp only [integral_const,probReal_univ,one_smul,r,jumpRate,Real.coe_toNNReal _ (show 0 ≤ S.w i*S.P i*a by positivity)]
  field_simp
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### ShiftLip -/

section

open MeasureTheory Real
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a L D t : ℝ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {b : ι → ℝ}

theorem shiftLip (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (dp : 0 ≤ D) (k l : Fin n) (tp : 0 ≤ t) (e : y-x = t • Pi.single k 1)
    (M : (ι → ℕ) → ι → ℕ) (h : ∀ m, M m ≤ m+1) :
    √(x k)*√(x l)*|(∫ m, S.priceAt G a y b l (M m) ∂countsLaw (S.r a)) -
      (∫ m, S.priceAt G a x b l (M m) ∂countsLaw (S.r a))| ≤ D*S.loadBound a*t := by
  have xy : x ≤ y := sub_nonneg.mp (e.symm ▸
    (show 0 ≤ t • (Pi.single k 1 : Fin n → ℝ) from smul_nonneg tp
      (fun j => by simp [Pi.single_apply]; split <;> norm_num)))
  have z : y ∈ positiveCone (Fin n) := fun j => (q j).trans_le (xy j)
  have hi (w) (hw : w ∈ positiveCone (Fin n)) :
      Integrable (fun m => S.priceAt G a w b l (M m)) (countsLaw (S.r a)) := by
    have bnd := S.priceRange p hw u g l
    exact countBounded fun m => (abs_of_nonneg (bnd (M m)).1).trans_le (bnd _).2
  obtain ⟨i,r⟩ := S.loadMean p
  rw [← integral_sub (hi y z) (hi x q),← r]
  apply le_trans (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  rw [← integral_const_mul,← integral_const_mul,← integral_mul_const]
  refine integral_mono (((hi y z).sub (hi x q)).abs.const_mul _) ((i.const_mul _).mul_const _) ?_
  intro m
  obtain ⟨v,f,w⟩ := S.cloudDelta p k tp e b (M m)
  have A := S.cloudPos p q u (M m)
  have B := S.cloudPos p z u (M m)
  apply (priceSpace A.2 B.2 k l f A.1 (xy.trans B.1) c (fun r hr => (g.2 r hr).2)).trans
  change D * |v| ≤ D * S.loadAt a (m + 1) * t
  rw [mul_assoc D]
  exact mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right (S.loadMono _ _ (h m)) tp)) dp

end SpatialBarrier.Frame.ScaleData

end

/-! ### OwnSpace -/

section

open MeasureTheory Real
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D t : ℝ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {b : ι → ℝ}

theorem ownSpace {A : ℝ} (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (s : SupportsCone G) (bound : ∀ v, |G v| ≤ A)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (dp : 0 ≤ D) (k : Fin n) (tp : 0 ≤ t) (e : y-x = t • Pi.single k 1) :
    x k * (S.ownSlope G a x b k - S.ownSlope G a y b k) ∈ Set.Icc 0
      ((1+∑ i, 2*(S.w i*S.K i*a))*(D*S.loadBound a*t)) := by
  have z : y ∈ positiveCone (Fin n) := by
    rw [show y = stepPoint x k t by rw [stepPoint,← e]; abel]
    exact stepPos q k tp
  have f := S.cloudTangent p q u g s bound k z u e
  have l := S.cloudTangent p z u g s bound k q u (t := -t) (by rw [neg_smul,← e]; abel)
  simp only [sub_self,zero_mul,Finset.sum_const_zero,add_zero] at f l
  constructor
  · apply mul_nonneg (q k).le
    rcases tp.eq_or_lt with h|h
    · rw [← h,zero_smul] at e
      rw [sub_eq_zero.mp e,sub_self]
    apply le_of_mul_le_mul_left _ h
    linarith only [f,l]
  let R := D*S.loadBound a*t
  have bnd := S.shiftLip p q u g c dp k k tp e
  have h : x k*|S.meanPrice G a x b k-S.meanPrice G a y b k| ≤ R := by
    rw [abs_sub_comm,← mul_self_sqrt (q k).le]
    exact bnd id (fun m => le_add_of_nonneg_right (by exact zero_le_one))
  have h0 := (mul_nonneg (q k).le (abs_nonneg _)).trans h
  rw [ownSlope,ownSlope,add_sub_add_comm,mul_add,add_mul,one_mul,← Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.sum_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self _) (q k).le).trans h)
    (Finset.sum_le_sum fun i _ => ?_)
  have w := mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) p.le
  by_cases eq : S.slot i = k
  · rw [eq,Pi.single_eq_same,one_mul,one_mul]
    have v : x k*|S.movedPrice G a y b i-S.movedPrice G a x b i| ≤ R := by
      unfold movedPrice
      rw [eq,← mul_self_sqrt (q k).le]
      exact bnd (fun m => m + Pi.single i 1) (fun m => add_le_add le_rfl
        (fun j => by simp [Pi.single_apply]; split <;> simp))
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self _) (q k).le).trans h
    have h2 := (mul_le_mul_of_nonneg_left (le_abs_self _) (q k).le).trans v
    change _ ≤ _ * R
    linarith only [mul_le_mul_of_nonneg_left h1 w,mul_le_mul_of_nonneg_left h2 w]
  rw [Pi.single_eq_of_ne eq,zero_mul,zero_mul,sub_zero,mul_zero]
  exact mul_nonneg (by positivity) h0

end SpatialBarrier.Frame.ScaleData

end

/-! ### WeightGain -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {L D : ℝ}

theorem weightGain (s : SupportsCone G) (p : x ∈ positiveCone (Fin n)) (i : Fin n)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D)
    {j d h M Q τ : ℝ} (jp : 0 ≤ j) (dp : 0 ≤ d) (dm : d ≤ M) (hp : 0 ≤ h)
    (hm : h ≤ M*x i) (bal : h + d*j = Q) (tp : 0 < τ) (tu : τ ≤ 1) :
    scaleGain G x i j d h 0 ∈ Icc 0 (M*(D*j) + Q*(L+2-log τ) + M*(D*τ)) := by
  have pay := scalePayment s p i c b jp dp dm hp (.inr hm) (k := 0) (Q := Q)
    (by rw [add_zero,bal])
  have z := stepPos p i jp
  have qp := (add_nonneg hp (mul_nonneg dp jp)).trans_eq bal
  have eq : Q ≤ M*stepPoint x i j i := by
    rw [stepDiag,mul_add,← bal]
    exact add_le_add hm (mul_le_mul_of_nonneg_right dm jp)
  have a := s.step z i tp.le
  have r := stepBound z i tp.le c b
  have k := (b _ (stepPos z i tp.le)).above tp tu i
    (by rw [stepDiag]; exact le_add_of_nonneg_left (z i).le)
  refine ⟨(mul_nonneg qp ((b _ z).1 i).1).trans (sub_nonneg.mp pay.1),?_⟩
  have v := mul_le_mul_of_nonneg_right eq (sub_nonneg.mpr a.2)
  have e := mul_le_mul_of_nonneg_left (show stepPoint x i j i *
    (partialPrice (fderiv ℝ G (stepPoint x i j)) i -
      partialPrice (fderiv ℝ G (stepPoint (stepPoint x i j) i τ)) i) ≤ D*τ by
        linarith only [r,a.1]) (dp.trans dm)
  linarith only [v,e,mul_le_mul_of_nonneg_left k qp,pay.2]

theorem capWeightGain (s : SupportsCone G) (p : x ∈ positiveCone (Fin n)) (i : Fin n)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (root : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D)
    {B b K y a P : ℝ} (ap : 0 < a) (au : a ≤ 1) (bp : 0 ≤ b) (big : 0 ≤ B)
    (kp : 0 ≤ K) (yp : 0 ≤ y) (le : y ≤ x i) (pp : 0 < P) (lp : 0 ≤ L) (dp : 0 ≤ D) :
    scaleGain G x i (jumpSize B b K y P a) (P*a) (shortCap B b K y a) 0 ∈
      Icc 0 (a^2*((P+K)*D*(B/P+1)+B*(L+2-log a))) := by
  have hp : 0 ≤ shortCap B b K y a := by unfold shortCap fullCap; positivity
  have jp : 0 ≤ jumpSize B b K y P a :=
    div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (mul_pos pp ap).le
  have dm := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right kp : P ≤ P+K) ap.le
  have hm : shortCap B b K y a ≤ (P+K)*a*x i := by
    apply (min_le_right _ _).trans
    have h := mul_le_mul (le_add_of_nonneg_left pp.le : K ≤ P+K) le yp (by positivity)
    exact (mul_le_mul_of_nonneg_right h ap.le).trans_eq (by ring)
  have bal : shortCap B b K y a + P*a*jumpSize B b K y P a = fullCap B b a := by
    rw [jumpSize,mul_div_cancel₀ _ (mul_pos pp ap).ne']
    ring
  have w := weightGain s p i c root jp (mul_pos pp ap).le dm hp hm bal ap au
  have ub : fullCap B b a ≤ B*a^2 := min_le_right _ _
  have j : jumpSize B b K y P a ≤ B/P*a := by
    rw [jumpSize,div_le_iff₀ (mul_pos pp ap)]
    exact ((sub_le_self _ hp).trans ub).trans_eq (by field_simp)
  refine ⟨w.1,w.2.trans ?_⟩
  have logp : 0 ≤ L+2-log a := by linarith [log_nonpos ap.le au]
  linarith only [mul_le_mul_of_nonneg_right ub logp,
    mul_le_mul_of_nonneg_left j (show 0 ≤ (P+K)*a*D by positivity)]

end SpatialBarrier.Frame

end

/-! ### WeightDerivative -/

section

open MeasureTheory Real Filter Topology
open scoped NNReal ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D A : ℝ}

noncomputable def rateAt (a : ℝ) (w : ι → ℝ) (i : ι) :=
  jumpRate (w i) (S.P i) a

noncomputable def baseW (a : ℝ) (w : ι → ℝ) (i : ι) :=
  basePart (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) (w i) a

noncomputable def short (a : ℝ) (i : ι) :=
  shortCap (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) a

theorem regularWeight (p : 0 < a) (i : ι) {w d : ℝ → ℝ}
    (cd : ContinuousAt d t) (hw : ∀ᶠ r in 𝓝 t, 0 ≤ w r ∧ HasDerivAt w (d r) r) :
    RegularJump (fun r => jumpRate (w r) (S.P i) a) (fun r => d r*S.P i*a)
      (fun r => w r*S.short a i) (fun _ => S.j a i) (fun r => d r*S.short a i) (fun _ => 0) t := by
  refine ⟨by fun_prop,by fun_prop,continuousAt_const,?_⟩
  have pp := S.pp i
  have hp : 0 ≤ S.short a i := by
    have z := (S.kp i).trans (S.big i).le
    have x := S.pos (S.slot i)
    have k := S.kp i
    have b := S.bp i
    unfold short shortCap fullCap
    positivity
  filter_upwards [hw.eventually_nhds] with r hr
  obtain ⟨wp,der⟩ := hr.self_of_nhds
  refine ⟨?_,der.mul_const _,hasDerivAt_const _ _,mul_nonneg wp hp,
    div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (mul_pos pp p).le⟩
  apply ((der.mul_const (S.P i)).mul_const a).congr_of_eventuallyEq
  filter_upwards [hr] with v hv
  exact Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hv.1 pp.le) p.le)

variable [Fintype ι]

noncomputable def weighted (G : (Fin n → ℝ) → ℝ) (a : ℝ) (w : ι → ℝ) :=
  ∫ m, G (jumpPoint S.x S.slot (S.baseW a w) (S.j a) m) ∂countsLaw (S.rateAt a w)

noncomputable def coefficient (G : (Fin n → ℝ) → ℝ) (a : ℝ) (i : ι) :=
  ∫ m, scaleGain G (S.cloud a S.x S.b m) (S.slot i) (S.j a i) (S.P i*a) (S.short a i) 0
    ∂countsLaw (S.r a)

theorem weightDerivative (p : 0 < a) (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A)
    {w d : ℝ → ι → ℝ} (e : w t = S.w)
    (cd : ∀ i, ContinuousAt (fun r => d r i) t)
    (hw : ∀ i, ∀ᶠ r in 𝓝 t, 0 ≤ w r i ∧ HasDerivAt (fun u => w u i) (d r i) r) :
    HasDerivAt (fun r => S.weighted G a (w r)) (∑ i, d t i*S.coefficient G a i) t := by
  classical
  have z := localJumpDerivative (r := fun r => S.rateAt a (w r))
    (d := fun r i => d r i*S.P i*a) (h := fun r => S.baseW a (w r)) (j := fun _ => S.j a)
    (u := fun r i => d r i*S.short a i) (v := fun _ _ => 0)
    g bound S.pos S.slot (a := t) (fun i => S.regularWeight p i (cd i) (hw i))
  simp only [e,zero_mul] at z
  convert! z using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coefficient
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun m => ?_
  change d t i * scaleGain G (S.cloud a S.x S.b m) _ _ _ _ _ =
    scaleGain G (S.cloud a S.x S.b m) _ _ _ _ _
  unfold scaleGain
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### WeightSpeed -/

section

open MeasureTheory Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D A : ℝ}

noncomputable def weightBudget (a L D : ℝ) (i : ι) :=
  a^2*((S.P i+S.K i)*D*(S.B i/S.P i+1)+S.B i*(L+2-log a))

theorem coefficientBounds (p : 0 < a) (au : a ≤ 1)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (root : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D)
    (lp : 0 ≤ L) (dp : 0 ≤ D) (i : ι) :
    S.coefficient G a i ∈ Set.Icc 0 (S.weightBudget a L D i) := by
  let F := fun m => scaleGain G (S.cloud a S.x S.b m) (S.slot i) (S.j a i) (S.P i*a)
    (S.short a i) 0
  have z (m) : F m ∈ Set.Icc 0 (S.weightBudget a L D i) := by
    have h := S.cloudPos p S.pos S.bp m
    exact capWeightGain s h.2 _ c root p au (S.bp i) ((S.kp i).trans (S.big i).le)
      (S.kp i) (S.pos _).le (h.1 _) (S.pp i) lp dp
  have hi := countBounded (r := S.r a) (fun m => (abs_of_nonneg (z m).1).trans_le (z m).2)
  refine ⟨integral_nonneg fun m => (z m).1,?_⟩
  simpa [coefficient,F] using! integral_mono hi (integrable_const _) (fun m => (z m).2)

theorem weightSpeed (p : 0 < a) (au : a ≤ 1) (g : RayControl G L D)
    (s : SupportsCone G) (bound : ∀ v, |G v| ≤ A)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (lp : 0 ≤ L) (dp : 0 ≤ D)
    {w d : ℝ → ι → ℝ} (e : w t = S.w)
    (cd : ∀ i, ContinuousAt (fun r => d r i) t)
    (hw : ∀ i, ∀ᶠ r in 𝓝 t, 0 ≤ w r i ∧ HasDerivAt (fun u => w u i) (d r i) r) :
    |deriv (fun r => S.weighted G a (w r)) t| ≤ ∑ i, |d t i| * S.weightBudget a L D i := by
  rw [(S.weightDerivative p g bound e cd hw).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have z := S.coefficientBounds p au s c (fun v h => (g.2 v h).2) lp dp i
  rw [abs_mul,abs_of_nonneg z.1]
  exact mul_le_mul_of_nonneg_left z.2 (abs_nonneg _)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PathPosition -/

section

open MeasureTheory Filter Real Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t : ℝ} {w d : ℝ → ι → ℝ}

noncomputable def position (a : ℝ) (w : ι → ℝ) :=
  jumpPoint S.x S.slot (S.baseW a w) (S.j a)

noncomputable def movement (a : ℝ) (d : ι → ℝ) :=
  ∑ i, d i*S.short a i

noncomputable def mobility (a : ℝ) (d : ι → ℝ) :=
  ∑ i, |d i| * S.K i*a

theorem pathPosition (p : 0 < a) (k : Fin n)
    (hw : ∀ i, 0 ≤ w t i ∧ HasDerivAt (fun r => w r i) (d t i) t)
    (fix : ∀ i, S.slot i ≠ k → d t i = 0) (m : ι → ℕ) :
    S.x ≤ S.position a (w t) m ∧
    HasDerivAt (fun r => S.position a (w r) m)
      (S.movement a (d t) • Pi.single k 1) t ∧
    |S.movement a (d t)| ≤ S.mobility a (d t)*S.x k := by
  have hp (i) : 0 ≤ S.short a i := by
    have z := (S.kp i).trans (S.big i).le
    have x := S.pos (S.slot i)
    have b := S.bp i
    have u := S.kp i
    unfold short shortCap fullCap
    positivity
  refine ⟨jumpLower S.x S.slot (h := S.baseW a (w t)) (j := S.j a)
    (fun i => mul_nonneg (hw i).1 (hp i)) (fun i => (S.partsPos p S.pos S.bp i).2) m,?_,?_⟩
  · have h (i) (_ : i ∈ Finset.univ) :=
      (((hw i).2.mul_const (S.short a i)).add_const (m i*S.j a i)).smul_const
        (Pi.single (S.slot i) 1 : Fin n → ℝ)
    convert! (HasDerivAt.fun_sum h).const_add S.x using 1
    rw [movement,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : S.slot i = k
    · rw [e]
    simp [fix i e]
  rw [movement,mobility,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases e : S.slot i = k
  · rw [abs_mul,abs_of_nonneg (hp i),← e]
    exact (mul_le_mul_of_nonneg_left (show S.short a i ≤ S.K i*S.x (S.slot i)*a from
      min_le_right _ _) (abs_nonneg _)).trans_eq (by ring)
  simp [fix i e]

end SpatialBarrier.Frame.ScaleData

end

/-! ### SlotSpeed -/

section

open MeasureTheory Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t C H : ℝ} {w d : ℝ → ι → ℝ} {F : (Fin n → ℝ) → ℝ}

def SlotControl (k : Fin n) (F : (Fin n → ℝ) → ℝ) (C H : ℝ) :=
  ∀ v, S.x ≤ v → |F v| ≤ C ∧ DifferentiableAt ℝ F v ∧
    S.x k * |partialPrice (fderiv ℝ F v) k| ≤ H

noncomputable def rateBudget (a : ℝ) (d : ι → ℝ) (C H : ℝ) :=
  (∑ i, |d i*S.P i*a| * (C+C)) + (S.mobility a d+a)*H

noncomputable def shifted (F : (Fin n → ℝ) → ℝ) (a : ℝ) (M : (ι → ℕ) → ι → ℕ)
    (w : ι → ℝ) :=
  ∫ m, F (S.position a w (M m)) ∂countsLaw (S.rateAt a w)

theorem slotSpeed (p : 0 < a) (k : Fin n) (ctrl : S.SlotControl k F C H)
    (cd : ∀ i, ContinuousAt (fun r => d r i) t)
    (hw : ∀ᶠ r in 𝓝 t, (∀ i, 0 ≤ w r i ∧ HasDerivAt (fun u => w u i) (d r i) r) ∧
      (∀ i, S.slot i ≠ k → d r i = 0)) (M : (ι → ℕ) → ι → ℕ) :
    DifferentiableAt ℝ (fun r => S.shifted F a M (w r)) t ∧
    |deriv (fun r => S.shifted F a M (w r)) t| ≤ S.rateBudget a (d t) C H := by
  have cm : ContinuousAt (fun r => S.mobility a (d r)) t := by
    unfold ContinuousAt mobility
    exact tendsto_finsetSum _ fun i _ =>
      (((cd i).abs.mul continuousAt_const).mul continuousAt_const).tendsto
  have l := cm.eventually_lt continuousAt_const (lt_add_of_pos_right (S.mobility a (d t)) p)
  have reg (i) := S.regularWeight p i (cd i) (w := fun r => w r i)
    (hw.mono fun _ h => h.1 i)
  have dr := eventually_all.mpr (fun i => (reg i).2.2.2.mono fun _ z => z.1)
  refine countSpeed (r := fun r => S.rateAt a (w r)) (d := fun r i => d r i*S.P i*a)
    (F := fun r m => F (S.position a (w r) (M m)))
    (H := fun r m => fderiv ℝ F (S.position a (w r) (M m))
      (S.movement a (d r) • Pi.single k 1))
    (C := C) (B := (S.mobility a (d t)+a)*H) (fun i => (reg i).1) ?_
  filter_upwards [hw,l,dr] with r h hr er
  have z (m) := S.pathPosition p k h.1 h.2 (M m)
  have b (m) := ctrl _ (z m).1
  refine ⟨er,fun m => (b m).2.1.hasFDerivAt.comp_hasDerivAt r (z m).2.1,
    fun m => (b m).1,?_⟩
  intro m
  rw [map_smul,smul_eq_mul,abs_mul]
  have mp : 0 ≤ S.mobility a (d r) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (S.kp i)) p.le
  apply (mul_le_mul_of_nonneg_right (z m).2.2 (abs_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul hr.le (b m).2.2 (mul_nonneg (S.pos _).le (abs_nonneg _)) (mp.trans hr.le)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PriceControl -/

section

open MeasureTheory Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D : ℝ}

noncomputable def slopeField (G : (Fin n → ℝ) → ℝ) (k : Fin n) (v : Fin n → ℝ) :=
  partialPrice (fderiv ℝ G v) k

theorem priceControl (k : Fin n) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D) :
    S.SlotControl k (slopeField G k) (L+2-log (min (S.x k) 1)) D := by
  intro v hv
  have q : v ∈ positiveCone (Fin n) := fun j => (S.pos j).trans_le (hv j)
  have z := b v q
  have d : ContDiffAt ℝ 1 (fderiv ℝ G) v := (c _ q).fderiv_right (by decide)
  let T := ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : Fin n → ℝ)
  have f := T.hasFDerivAt.comp v (d.differentiableAt (by decide)).hasFDerivAt
  have h : HasFDerivAt (slopeField G k) (T.comp (fderiv ℝ (fderiv ℝ G) v)) v := f
  refine ⟨(abs_of_nonneg (z.1 k).1).trans_le (z.above (lt_min (S.pos k) one_pos)
    (min_le_right _ _) k ((min_le_left _ _).trans (hv _))),h.differentiableAt,?_⟩
  rw [h.fderiv]
  have a := z.2 k k
  rw [mul_self_sqrt (q k).le] at a
  exact (mul_le_mul_of_nonneg_right (hv k) (abs_nonneg _)).trans a

end SpatialBarrier.Frame.ScaleData

end

/-! ### WeightControl -/

section

open MeasureTheory Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a L D : ℝ}

noncomputable def weightField (G : (Fin n → ℝ) → ℝ) (a : ℝ) (i : ι) (v : Fin n → ℝ) :=
  scaleGain G v (S.slot i) (S.j a i) (S.P i*a) (S.short a i) 0

theorem weightControl (p : 0 < a) (au : a ≤ 1) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D)
    (lp : 0 ≤ L) (dp : 0 ≤ D) (i : ι) :
    S.SlotControl (S.slot i) (S.weightField G a i) (S.weightBudget a L D i)
      (D*(S.B i*a^2)) := by
  intro v hv
  let k := S.slot i
  let j := S.j a i
  have jp : 0 ≤ j := (S.partsPos p S.pos S.bp i).2
  have q : v ∈ positiveCone (Fin n) := fun l => (S.pos l).trans_le (hv l)
  have z := capWeightGain s q k c b p au (S.bp i) ((S.kp i).trans (S.big i).le)
    (S.kp i) (S.pos k).le (hv k) (S.pp i) lp dp
  have g := (c v q).differentiableAt (by simp)
  have h := (S.priceControl k c b v hv)
  have d : HasFDerivAt (fun x => stepPoint x k j) (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v :=
    (hasFDerivAt_id v).add_const (j • (Pi.single k 1 : Fin n → ℝ))
  have f := ((c _ (stepPos q k jp)).differentiableAt (by simp)).hasFDerivAt.comp v d
  have t := ((f.sub g.hasFDerivAt).const_mul (S.P i*a)).add
    (h.2.1.hasFDerivAt.const_mul (S.short a i))
  have eq : S.weightField G a i = fun x =>
      S.P i*a*(G (stepPoint x k j)-G x) + S.short a i*slopeField G k x := by
    ext x
    simp [weightField,scaleGain,k,j,slopeField]
  refine ⟨(abs_of_nonneg z.1).trans_le z.2,?_,?_⟩
  · rw [eq]
    exact t.differentiableAt
  rw [eq]
  erw [t.fderiv]
  change S.x k * |S.P i*a*(slopeField G k (stepPoint v k j)-slopeField G k v) +
    S.short a i * partialPrice (fderiv ℝ (slopeField G k) v) k| ≤ _
  have l := s.step q k jp
  have e := stepBound q k jp c b
  have m : S.x k * |slopeField G k (stepPoint v k j)-slopeField G k v| ≤ D*j := by
    unfold slopeField
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l.2)]
    apply (mul_le_mul_of_nonneg_right (hv k) (sub_nonneg.mpr l.2)).trans
    linarith only [l.1,e]
  have big := (S.kp i).trans (S.big i).le
  have bp := S.bp i
  have kp := S.kp i
  have xp := S.pos k
  have hp : 0 ≤ S.short a i := by
    have xp' := S.pos (S.slot i)
    unfold short shortCap fullCap
    positivity
  have pp := mul_pos (S.pp i) p
  have bal : S.short a i + S.P i*a*j ≤ S.B i*a^2 := by
    unfold j ScaleData.j jumpSize
    rw [mul_div_cancel₀ _ pp.ne']
    change S.short a i + (fullCap _ _ _ - S.short a i) ≤ _
    rw [add_comm,sub_add_cancel]
    exact min_le_right _ _
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) xp.le).trans
  rw [abs_mul,abs_of_pos pp,abs_mul,abs_of_nonneg hp]
  linarith only [mul_le_mul_of_nonneg_left bal dp,mul_le_mul_of_nonneg_left m pp.le,
    mul_le_mul_of_nonneg_left h.2.2 hp]

end SpatialBarrier.Frame.ScaleData

end

/-! ### WeightSecond -/

section

open Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D A : ℝ} {w d : ℝ → ι → ℝ}

noncomputable def secondBudget (a L D : ℝ) (k : Fin n) (d : ℝ → ι → ℝ) (t : ℝ) (i : ι) :=
  if S.slot i = k then |deriv (fun z => d z i) t| * S.weightBudget a L D i +
    |d t i| * S.rateBudget a (d t) (S.weightBudget a L D i) (D*(S.B i*a^2)) else 0

theorem weightSecond (p : 0 < a) (au : a ≤ 1) (k : Fin n)
    (s : SupportsCone G) (bound : ∀ v, |G v| ≤ A)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (lp : 0 ≤ L) (dp : 0 ≤ D) (e : w t = S.w)
    (hw : ∀ᶠ r in 𝓝 t, (∀ i, 0 ≤ w r i ∧ HasDerivAt (fun u => w u i) (d r i) r) ∧
      (∀ i, S.slot i ≠ k → d r i = 0) ∧ ∀ i, DifferentiableAt ℝ (fun z => d z i) r) :
    DifferentiableAt ℝ (deriv (fun r => S.weighted G a (w r))) t ∧
    |deriv (deriv (fun r => S.weighted G a (w r))) t| ≤ ∑ i, S.secondBudget a L D k d t i := by
  let F := fun i r => d r i*S.shifted (S.weightField G a i) a id (w r)
  have eq : deriv (fun r => S.weighted G a (w r)) =ᶠ[𝓝 t] fun r => ∑ i, F i r := by
    filter_upwards [hw.eventually_nhds] with r hr
    let T : ScaleData n ι := {S with w := w r, wp := fun i => (hr.self_of_nhds.1 i).1}
    exact (T.weightDerivative p g bound (w := w) (d := d) (t := r) rfl
      (fun i => (hr.self_of_nhds.2.2 i).continuousAt)
      (fun i => hr.mono fun _ h => h.1 i)).deriv
  have z (i) : DifferentiableAt ℝ (F i) t ∧ |deriv (F i) t| ≤ S.secondBudget a L D k d t i := by
    rw [secondBudget]
    split
    next l =>
      have b := S.weightControl p au s c (fun v hv => (g.2 v hv).2) lp dp i
      rw [l] at b
      have v := S.slotSpeed p k b (fun i => (hw.self_of_nhds.2.2 i).continuousAt)
        (w := w) (d := d) (hw.mono fun _ h => ⟨h.1,h.2.1⟩) id
      apply productSpeed (hw.self_of_nhds.2.2 i) v
      rw [e]
      have z := S.coefficientBounds p au s c (fun v hv => (g.2 v hv).2) lp dp i
      exact (abs_of_nonneg z.1).trans_le z.2
    next l =>
      have h : F i =ᶠ[𝓝 t] fun _ => (0:ℝ) := hw.mono fun _ hr => by
        simp [F,hr.2.1 i l]
      have z := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h
      exact ⟨z.differentiableAt,by rw [z.deriv,abs_zero]⟩
  obtain ⟨h,f⟩ := sumSpeed z
  rw [eq.deriv_eq]
  exact ⟨h.congr_of_eventuallyEq eq,f⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### RectangleHessian -/

section

open MeasureTheory Set Filter Topology

namespace SpatialBarrier

private theorem rightBound {f : ℝ → ℝ} {d L : ℝ} (h : HasDerivAt f d 0)
    (inc : ∀ᶠ r in 𝓝[>] (0 : ℝ), L * r ≤ f r - f 0) : L ≤ d := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := L)) h.tendsto_slope_zero_right ?_
  filter_upwards [inc, self_mem_nhdsWithin] with r hr pos
  change 0 < r at pos
  rw [zero_add, smul_eq_mul, inv_mul_eq_div]
  exact (le_div_iff₀ pos).mpr hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lineDeriv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → B} (x v : E) (h : DifferentiableAt ℝ f x) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 := by
  have l : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have a := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) l (by simp)
  exact a

/-- A lower rectangular difference bound in two possibly different
directions implies the required mixed Hessian inequality. -/
theorem rectangleHessian (f : E → ℝ) (x v w : E) (L : ℝ)
    (hd : Differentiable ℝ f) (h2 : DifferentiableAt ℝ (fderiv ℝ f) x)
    (diff : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      L * s * t ≤ (f (x + s • v + t • w) - f (x + t • w)) -
        (f (x + s • v) - f x)) :
    L ≤ fderiv ℝ (fderiv ℝ f) x v w := by
  let A := ContinuousLinearMap.apply ℝ ℝ w
  have d := A.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (lineDeriv x v h2)
  refine rightBound d ?_
  filter_upwards [diff] with s hs
  change L * s ≤ fderiv ℝ f (x + s • v) w - fderiv ℝ f (x + (0 : ℝ) • v) w
  rw [zero_smul, add_zero]
  refine rightBound ((lineDeriv (x + s • v) w (hd _)).sub (lineDeriv x w (hd _))) ?_
  simpa only [Pi.sub_apply, zero_smul, add_zero] using! hs

/-- Average over displacements first. This transfers a lower bound
without requiring a pointwise second derivative of the original kernel. -/
theorem averagedRectangle {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (F : E → Y → ℝ) (hi : ∀ z, Integrable (F z) ν)
    (f : E → ℝ) (rep : ∀ z, f z = ∫ y, F z y ∂ν)
    (x v w : E) (L : ℝ)
    (hd : Differentiable ℝ f) (h2 : DifferentiableAt ℝ (fderiv ℝ f) x)
    (diff : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂ν,
      L * s * t ≤ (F (x + s • v + t • w) y - F (x + t • w) y) -
        (F (x + s • v) y - F x y)) :
    L ≤ fderiv ℝ (fderiv ℝ f) x v w := by
  refine rectangleHessian f x v w L hd h2 ?_
  filter_upwards [diff] with s hs
  filter_upwards [hs] with t ht
  have h := integral_mono_ae (integrable_const (μ := ν) (L * s * t))
    (((hi (x + s • v + t • w)).sub (hi (x + t • w))).sub
      ((hi (x + s • v)).sub (hi x))) ht
  rw [integral_const, probReal_univ, one_smul, integral_sub'
    ((hi _).sub (hi _)) ((hi _).sub (hi _)), integral_sub' (hi _) (hi _),
    integral_sub' (hi _) (hi _)] at h
  simpa only [rep] using! h

end SpatialBarrier

end

/-! ### DiniRectangle -/

section

open Filter Topology Set
namespace SpatialBarrier

def RightFloor (f : ℝ → ℝ) (x L : ℝ) : Prop :=
  ∀ m < L, ∀ᶠ h in 𝓝[>] (0:ℝ), m*h ≤ f (x+h)-f x

variable {a b L s t : ℝ} {f : ℝ → ℝ}

theorem RightFloor.interval (ab : a ≤ b) (c : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ico a b, RightFloor f x L) : L*(b-a) ≤ f b-f a := by
  rcases ab.eq_or_lt with e|e
  · simp [e]
  by_contra! u
  have p := sub_pos.mpr e
  obtain ⟨m,j,k⟩ := exists_between ((div_lt_iff₀ p).mpr u)
  obtain ⟨q,l,r⟩ := exists_between k
  have z : ContinuousOn (fun x => f x-m*x) (Icc a b) :=
    c.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) z
  have xb : x < b := hx.2.lt_of_ne fun y => by
    subst x
    have g : f a-m*a ≤ f b-m*b := h (left_mem_Icc.mpr ab)
    linarith only [g,(div_lt_iff₀ p).mp j]
  have v : ∀ᶠ h in 𝓝[>] (0:ℝ), h < b-x :=
    (gt_mem_nhds (sub_pos.mpr xb)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ w in 𝓝[>] (0:ℝ), 0 < w := self_mem_nhdsWithin
  obtain ⟨w,hw,wp,wb⟩ := ((d x ⟨hx.1,xb⟩ q r).and (pos.and v)).exists
  change 0 < w at wp
  have g : f (x+w)-m*(x+w) ≤ f x-m*x :=
    h (show x+w ∈ Icc a b from ⟨by linarith [hx.1],by linarith⟩)
  linarith only [g,hw,mul_lt_mul_of_pos_right l wp]

theorem floorRectangle (F A : ℝ → ℝ → ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (der : ∀ q ∈ Icc 0 t, ∀ r ∈ Icc 0 s, HasDerivAt (F r) (A q r) q)
    (c : ∀ q ∈ Icc 0 t, ContinuousOn (A q) (Icc 0 s))
    (lower : ∀ q ∈ Icc 0 t, ∀ r ∈ Ico 0 s, RightFloor (A q) r L) :
    L*s*t ≤ (F s t-F 0 t)-(F s 0-F 0 0) := by
  let G := fun q => F s q-F 0 q
  have j (q) (hq : q ∈ Icc 0 t) : HasDerivAt G (A q s-A q 0) q :=
    (der q hq s (right_mem_Icc.mpr hs)).sub (der q hq 0 (left_mem_Icc.mpr hs))
  have l (q) (hq : q ∈ Icc 0 t) : L*s ≤ A q s-A q 0 := by
    simpa using! RightFloor.interval hs (c q hq) (lower q hq)
  have u : L*s*(t-0) ≤ G t-G 0 := by
    apply RightFloor.interval ht (fun q hq => (j q hq).continuousAt.continuousWithinAt)
    intro q hq m hm
    have w := Ico_subset_Icc_self hq
    filter_upwards [(j q w).tendsto_slope_zero_right.eventually
      (lt_mem_nhds (hm.trans_le (l q w))),self_mem_nhdsWithin] with h hh hp
    rw [smul_eq_mul,inv_mul_eq_div] at hh
    exact ((lt_div_iff₀ (show 0 < h from hp)).mp hh).le
  simpa [G] using! u

end SpatialBarrier

end

/-! ### OuterBarrier -/

section

open Real

namespace SpatialBarrier

/-- Logarithmic form of the capped outer function. -/
noncomputable def outer (δ x : ℝ) := log δ - 2 * log (√x + √(x+δ))
noncomputable def outerWeight (δ x : ℝ) := (√x * √(x+δ))⁻¹
noncomputable def outerCurv (δ x : ℝ) := outerWeight δ x * (x⁻¹ + (x+δ)⁻¹) / 2

theorem outerZero {δ : ℝ} (hd : 0 < δ) : outer δ 0 = 0 := by
  simp only [outer, sqrt_zero, zero_add, Real.log_sqrt hd.le]
  ring

theorem outerDerivative {δ x : ℝ} (hd : 0 < δ) (hx : 0 < x) :
    HasDerivAt (outer δ) (-outerWeight δ x) x := by
  have h := (Real.hasDerivAt_sqrt hx.ne').add
    (((hasDerivAt_id' x).add_const δ).sqrt (by positivity))
  have a := ((h.log (by change √x + √(x+δ) ≠ 0; positivity)).const_mul 2).const_sub (log δ)
  unfold outer outerWeight
  convert! a using 1
  simp only [Pi.add_apply]
  field_simp
  ring

theorem weightDerivative {δ x : ℝ} (hd : 0 < δ) (hx : 0 < x) :
    HasDerivAt (outerWeight δ) (-outerCurv δ x) x := by
  have h := (Real.hasDerivAt_sqrt hx.ne').mul
    (((hasDerivAt_id' x).add_const δ).sqrt (by positivity))
  have a := h.inv (by change √x * √(x+δ) ≠ 0; positivity)
  unfold outerCurv outerWeight
  convert! a using 1
  simp only [Pi.mul_apply]
  field_simp
  ring_nf
  simp [Real.sq_sqrt hx.le, Real.sq_sqrt (show 0 ≤ x+δ by positivity)]
  ring

theorem outerBounds {δ x : ℝ} (hd : 0 < δ) (hx : 0 < x) :
    0 < outerWeight δ x ∧ outerWeight δ x ≤ 1/x ∧
      outerWeight δ x / (2*x) ≤ outerCurv δ x ∧
      outerCurv δ x ≤ outerWeight δ x / x ∧
      (outerWeight δ x)^2 ≤ outerCurv δ x := by
  have hw : 0 < outerWeight δ x := by unfold outerWeight; positivity
  have h : x ≤ √x * √(x+δ) := by
    calc
      x = √x * √x := (Real.mul_self_sqrt hx.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (sqrt_nonneg _)
  refine ⟨hw, by simpa only [outerWeight, one_div] using! one_div_le_one_div_of_le hx h, ?_, ?_, ?_⟩
  · unfold outerCurv
    rw [mul_comm 2 x, div_mul_eq_div_div]
    linarith [show 0 ≤ outerWeight δ x * (x+δ)⁻¹ by positivity,
      show outerWeight δ x * x⁻¹ = outerWeight δ x / x from (div_eq_mul_inv _ _).symm]
  · have a := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hx
      (show x ≤ x+δ by linarith)) hw.le
    unfold outerCurv
    rw [div_eq_mul_inv (outerWeight δ x) x]
    simp only [one_div] at a
    linarith
  · have k : 2 * outerWeight δ x ≤ x⁻¹ + (x+δ)⁻¹ := by
      have key := sq_nonneg ((√x)⁻¹ - (√(x+δ))⁻¹)
      rw [sub_sq, inv_pow, inv_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity)] at key
      rw [outerWeight, mul_inv]
      linarith
    unfold outerCurv
    linarith only [mul_le_mul_of_nonneg_left k hw.le]

end SpatialBarrier

end

/-! ### DiniRules -/

section

open Filter Topology Set Real
namespace SpatialBarrier

variable {f g : ℝ → ℝ} {x L K y δ : ℝ}

theorem RightFloor.plus (h : RightFloor f x L) (k : RightFloor g x K) :
    RightFloor (fun a => f a+g a) x (L+K) := by
  intro m hm
  obtain ⟨u,p,q⟩ := exists_between (show m-K < L by linarith)
  filter_upwards [h u q,k (m-u) (by linarith)] with a ha hb
  linarith only [ha,hb]

theorem RightFloor.ofDeriv (h : HasDerivAt f L x) : RightFloor f x L := by
  intro m hm
  filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds hm),
    self_mem_nhdsWithin] with a ha hp
  rw [smul_eq_mul,inv_mul_eq_div] at ha
  exact ((lt_div_iff₀ (show 0 < a from hp)).mp ha).le

theorem RightFloor.weaken (h : RightFloor f x L) (k : K ≤ L) :
    RightFloor f x K := fun m hm => h m (hm.trans_le k)

theorem RightFloor.factor (h : RightFloor (fun a => g x*f a) x L)
    (c : ContinuousAt f x) (d : HasDerivAt g y x) :
    RightFloor (fun a => g a*f a) x (L+y*f x) := by
  intro m hm
  obtain ⟨u,p,q⟩ := exists_between (show m-y*f x < L by linarith)
  have t : Tendsto (fun a => f (x+a)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
    c.tendsto.comp ((show Tendsto (fun a => x+a) (𝓝 (0:ℝ)) (𝓝 x) by
      simpa using! (continuous_const.add continuous_id' : Continuous (fun a : ℝ => x+a)).tendsto 0
      ).mono_left nhdsWithin_le_nhds)
  have j := (d.tendsto_slope_zero_right.mul t).eventually
    (lt_mem_nhds (show m-u < y*f x by linarith))
  filter_upwards [j,h u q,self_mem_nhdsWithin] with a ha hb hp
  rw [smul_eq_mul,inv_mul_eq_div,div_mul_eq_mul_div] at ha
  linarith only [hb,(lt_div_iff₀ (show 0 < a from hp)).mp ha]

theorem RightFloor.outerSlope (hp : 0 < δ) (p : 0 < g x)
    (h : RightFloor (fun a => -outerWeight δ (g x)*f a) x L)
    (c : ContinuousAt f x) (d : HasDerivAt g y x) :
    RightFloor (fun a => -outerWeight δ (g a)*f a) x
      (L+outerCurv δ (g x)*y*f x) := by
  have e : HasDerivAt (fun a => -outerWeight δ (g a)) (outerCurv δ (g x)*y) x := by
    simpa [Function.comp_def] using! ((weightDerivative hp p).comp x d).neg
  exact RightFloor.factor (g := fun a => -outerWeight δ (g a)) h c e

end SpatialBarrier

end

/-! ### UniformCounts -/

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace SpatialBarrier

/-- One majorant covers the three regimes of the frozen-scale curvature. -/
theorem curvatureCases {t B : ℝ} (ht : 0 < t) (n : ℕ)
    (zero : n = 0 → B ≤ 1)
    (one : n = 1 → B ≤ 1/t)
    (many : 2 ≤ n → B ≤ ((n : ℝ) + 1)^2 / t^2) :
    B ≤ curvatureBudget t n := by
  by_cases h : n = 0
  · exact (zero h).trans (by simp [h, curvatureBudget])
  by_cases k : n = 1
  · refine (one k).trans ?_
    simp [k, curvatureBudget]
  have hn : 2 ≤ n := by omega
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have poly : ((n : ℝ)+1)^2 ≤ 9/2 * ((n : ℝ) * (n-1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show (0 : ℝ) ≤ 7*n+1 by positivity)]
  exact (many hn).trans ((div_le_div_of_nonneg_right poly (sq_nonneg t)).trans
    (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1 + (n : ℝ)/t)))

variable {ι : Type*} [Fintype ι]

/-- The law is over all counts at once. Only the specified slot's
total rate has to be bounded, uniformly as the scale tends to zero. -/
theorem uniformCountBudget (r : ι → ℝ≥0) (s : Finset ι) (t M : ℝ) (ht : 0 < t)
    (rate : ((∑ i ∈ s, r i : ℝ≥0) : ℝ) ≤ M*t) :
    Integrable (fun n : ι → ℕ => curvatureBudget t (∑ i ∈ s, n i))
      (Measure.pi (fun i => poissonMeasure (r i))) ∧
    (∫ n, curvatureBudget t (∑ i ∈ s, n i) ∂Measure.pi (fun i => poissonMeasure (r i))) ≤
      1 + M + (9/2)*M^2 := by
  have law := totalCountLaw r s
  obtain ⟨hi, eq⟩ := curvatureAverage (∑ i ∈ s, r i) t ht
  constructor
  · rw [← law.map_eq] at hi
    exact hi.comp_aemeasurable law.aemeasurable
  · refine (law.integral_comp hi.aestronglyMeasurable).trans_le (eq.trans_le ?_)
    have h := (div_le_iff₀ ht).mpr rate
    exact add_le_add (add_le_add le_rfl h)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num))

/-- A common lower estimate on signed curvature after averaging,
with a constant independent of the physical scale. -/
theorem averagedCurvature (r : ι → ℝ≥0) (s : Finset ι) (t M C : ℝ)
    (ht : 0 < t) (hc : 0 ≤ C) (rate : ((∑ i ∈ s, r i : ℝ≥0) : ℝ) ≤ M*t)
    (F : (ι → ℕ) → ℝ) (hi : Integrable F (Measure.pi (fun i => poissonMeasure (r i))))
    (bound : ∀ n, -F n ≤ C * curvatureBudget t (∑ i ∈ s, n i)) :
    -(C * (1 + M + (9/2)*M^2)) ≤ ∫ n, F n ∂Measure.pi (fun i => poissonMeasure (r i)) := by
  obtain ⟨hw, h⟩ := uniformCountBudget r s t M ht rate
  have a := integral_mono_ae hi.neg (hw.const_mul C) (Eventually.of_forall bound)
  simp only [Pi.neg_apply] at a
  rw [integral_neg, integral_const_mul] at a
  have b := neg_le_neg (a.trans (mul_le_mul_of_nonneg_left h hc))
  rwa [neg_neg] at b

end SpatialBarrier

end

/-! ### CountMixed -/

section

namespace SpatialBarrier

variable {a b c d h L E : ℝ}

theorem keepMixed (hp : 0 ≤ h) (dp : 0 < d) (lo : 1 ≤ L*d) (hi : d ≤ L)
    (left : h*b^2 ≤ E) (right : h*c^2 ≤ E) :
    h*(a+b)*(d*a+c) ≥ -(L*E) := by
  have ep := (mul_nonneg hp (sq_nonneg b)).trans left
  apply le_of_mul_le_mul_left _ dp
  linarith only [mul_nonneg hp (sq_nonneg (d*a+d*b+c)),
    mul_nonneg (mul_nonneg hp (sq_nonneg d)) (sq_nonneg a),
    mul_le_mul_of_nonneg_left left (sq_nonneg d),right,
    mul_le_mul_of_nonneg_right hi (mul_nonneg dp.le ep),
    mul_le_mul_of_nonneg_right lo ep]

theorem addMixed (hp : 0 ≤ h) (x : h*a^2 ≤ E) (y : h*b^2 ≤ E) :
    h*(a+b)^2 ≤ 4*E := by
  linarith only [x,y,mul_nonneg hp (sq_nonneg (a-b))]

theorem countMixed {t C A u v : ℝ} (n : ℕ) (hp : 0 ≤ h) (lp : 1 ≤ L)
    (tp : 0 < t) (cp : 0 ≤ C)
    (terminal : ∃ d, 0 < d ∧ 1 ≤ L*d ∧ d ≤ L ∧ A = d*a)
    (rest : h*b^2 ≤ C*curvatureBudget t n ∧ h*c^2 ≤ C*curvatureBudget t n)
    (member : 0 < n → h*a^2 ≤ C*curvatureBudget t n ∧ h*A^2 ≤ C*curvatureBudget t n)
    (none : n = 0 → u = 0 ∧ v = 0)
    (one : n = 1 → ∃ d, 0 < d ∧ 1 ≤ L*d ∧ d ≤ L ∧ v = d*u)
    (many : 2 ≤ n → h*u^2 ≤ C*curvatureBudget t n ∧ h*v^2 ≤ C*curvatureBudget t n) :
    -(h*(a+b+u)*(A+c+v)) ≤ 16*L*C*curvatureBudget t n := by
  let E := C*curvatureBudget t n
  have ep : 0 ≤ E := mul_nonneg cp (curvatureBudget_nonneg tp n)
  have l := mul_nonneg (zero_le_one.trans lp) ep
  rw [mul_assoc (16*L)]
  change _ ≤ 16*L*E
  by_cases zero : n = 0
  · obtain ⟨r,p,w,z,e⟩ := terminal
    obtain ⟨i,j⟩ := none zero
    rw [i,j,add_zero,add_zero,e]
    have k := keepMixed (a := a) hp p w z rest.1 rest.2
    change h*(a+b)*(r*a+c) ≥ -(L*E) at k
    linarith
  obtain ⟨x,y⟩ := member (Nat.pos_of_ne_zero zero)
  have j : h*(a+b)^2 ≤ 4*E := addMixed hp x rest.1
  have k : h*(A+c)^2 ≤ 4*E := addMixed hp y rest.2
  by_cases single : n = 1
  · obtain ⟨r,p,w,z,e⟩ := one single
    rw [e,add_comm (a+b),add_comm (A+c)]
    linarith only [keepMixed (a := u) hp p w z j k,l]
  obtain ⟨m,r⟩ := many (by omega)
  have f := addMixed hp j (show h*u^2 ≤ 4*E from m.trans (by linarith))
  have g := addMixed hp k (show h*v^2 ≤ 4*E from r.trans (by linarith))
  linarith only [f,g,mul_nonneg hp (sq_nonneg (a+b+u+(A+c+v))),
    mul_le_mul_of_nonneg_right lp ep]

end SpatialBarrier

end

/-! ### CountPair -/

section

namespace SpatialBarrier

variable {J : Type*} {s : Finset J} {m : J → ℕ} {h C L t : ℝ}

noncomputable def countPair (s : Finset J) (m : J → ℕ) (f : J → ℝ) :=
  ∑ i ∈ s, (m i : ℝ)*f i

theorem emptyPair (z : ∑ i ∈ s, m i = 0) (f : J → ℝ) :
    countPair s m f = 0 := by
  refine Finset.sum_eq_zero fun i b => ?_
  have a := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) b
  rw [show m i = 0 by omega,Nat.cast_zero,zero_mul]

theorem singlePair (z : ∑ i ∈ s, m i = 1) (f g : J → ℝ)
    (law : ∀ i ∈ s, ∃ d, 0 < d ∧ 1 ≤ L*d ∧ d ≤ L ∧ g i = d*f i) :
    ∃ d, 0 < d ∧ 1 ≤ L*d ∧ d ≤ L ∧ countPair s m g = d*countPair s m f := by
  classical
  obtain ⟨i,b,a⟩ : ∃ i ∈ s, 0 < m i := by
    by_contra! h
    have w := Finset.sum_eq_zero (s := s) (f := m) (fun j e => Nat.eq_zero_of_le_zero (h j e))
    omega
  have l : ∑ j ∈ s.erase i, m j = 0 := by
    have r := s.add_sum_erase m b
    omega
  have eq (v : J → ℝ) : countPair s m v = (m i : ℝ)*v i := by
    unfold countPair
    rw [← s.add_sum_erase _ b]
    have t := emptyPair l v
    unfold countPair at t
    rw [t,add_zero]
  obtain ⟨d,p,u,v,r⟩ := law i b
  exact ⟨d,p,u,v,by rw [eq,eq,r,mul_left_comm]⟩

theorem countPairSq (p : 0 ≤ h) (f : J → ℝ)
    (bound : ∀ i ∈ s, 0 < m i → h*(f i)^2 ≤ C) :
    h*(countPair s m f)^2 ≤ ((∑ i ∈ s, m i : ℕ) : ℝ)^2*C := by
  unfold countPair
  rw [Nat.cast_sum,sq,sq,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i b => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j a => ?_
  rcases Nat.eq_zero_or_pos (m i) with e|e
  · simp [e]
  rcases Nat.eq_zero_or_pos (m j) with r|r
  · simp [r]
  have q : h*f i*f j ≤ C := by
    linarith only [bound i b e,bound j a r,mul_nonneg p (sq_nonneg (f i-f j))]
  linarith only [mul_le_mul_of_nonneg_left q
    (show 0 ≤ (m i : ℝ)*m j by positivity)]

theorem manyPair (tp : 0 < t) (cp : 0 ≤ C) (hp : 0 ≤ h) (f : J → ℝ)
    (bound : ∀ i ∈ s, 0 < m i → h*(f i)^2 ≤ C/t^2)
    (many : 2 ≤ ∑ i ∈ s, m i) :
    h*(countPair s m f)^2 ≤ C*curvatureBudget t (∑ i ∈ s, m i) := by
  let n := ∑ i ∈ s, m i
  have q : (n : ℝ)^2/t^2 ≤ curvatureBudget t n := by
    apply curvatureCases tp
    · intro e; unfold n at e; omega
    · intro e; unfold n at e; omega
    · intro _
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)
  exact (countPairSq hp f bound).trans (by
    change (n : ℝ)^2*(C/t^2) ≤ C*curvatureBudget t n
    rw [← mul_div_assoc,mul_comm _ C,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left q cp)

end SpatialBarrier

end

/-! ### FrozenRow -/

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace SpatialBarrier

variable {J : Type*} {s : Finset J} {m : J → ℕ} {h C L t a A b c : ℝ} {f g : J → ℝ}

theorem curvatureGrowth (tp : 0 < t) (tu : t ≤ 1) (n : ℕ) :
    ((n : ℝ)+1)^2 ≤ 4*curvatureBudget t n ∧
    (0 < n → ((n : ℝ)+1)^2/t ≤ 4*curvatureBudget t n) ∧
    (n : ℝ)^2 ≤ 4*curvatureBudget t n := by
  have q : (0:ℝ) ≤ n := by positivity
  suffices r : ((n : ℝ)+1)^2 ≤ 4*curvatureBudget t n ∧
      (0 < n → ((n : ℝ)+1)^2/t ≤ 4*curvatureBudget t n) by
    exact ⟨r.1,r.2,by nlinarith only [r.1,q]⟩
  by_cases z : n = 0
  · norm_num [z,curvatureBudget]
  have h : ((n : ℝ)+1)^2/t/4 ≤ curvatureBudget t n := by
    apply curvatureCases tp
    · exact fun e => (z e).elim
    · intro e
      rw [e,Nat.cast_one]
      exact le_of_eq (by ring)
    intro _
    rw [show ((n : ℝ)+1)^2/t/4 = ((n : ℝ)+1)^2/(t*4) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  exact ⟨(le_div_self (sq_nonneg _) tp tu).trans (by linarith),fun _ => by linarith⟩

structure FrozenRow (s : Finset J) (m : J → ℕ) (t C L h a A b c : ℝ) (f g : J → ℝ) : Prop where
  coeff : 0 ≤ h
  terminal : ∃ d, 0 < d ∧ 1 ≤ L*d ∧ d ≤ L ∧ A = d*a
  active : ∀ i ∈ s, ∃ d, 0 < d ∧ 1 ≤ L*d ∧ d ≤ L ∧ g i = d*f i
  rest : h*b^2 ≤ C*(((∑ i ∈ s, m i : ℕ) : ℝ)+1)^2 ∧
    h*c^2 ≤ C*(((∑ i ∈ s, m i : ℕ) : ℝ)+1)^2
  member : h*a^2 ≤ C*((((∑ i ∈ s, m i : ℕ) : ℝ)+1)^2/t) ∧
    h*A^2 ≤ C*((((∑ i ∈ s, m i : ℕ) : ℝ)+1)^2/t)
  donor : ∀ i ∈ s, 0 < m i → h*(f i)^2 ≤ C/t^2 ∧ h*(g i)^2 ≤ C/t^2

noncomputable def frozenTerm (s : Finset J) (m : J → ℕ) (h a A b c : ℝ) (f g : J → ℝ) :=
  h*(a+b+countPair s m f)*(A+c+countPair s m g)

theorem FrozenRow.lower (z : FrozenRow s m t C L h a A b c f g)
    (tp : 0 < t) (tu : t ≤ 1) (cp : 0 ≤ C) (lp : 1 ≤ L) :
    -frozenTerm s m h a A b c f g ≤ 16*L*(4*C)*curvatureBudget t (∑ i ∈ s, m i) := by
  let n := ∑ i ∈ s, m i
  obtain ⟨r,v,_⟩ := curvatureGrowth tp tu n
  have w := mul_le_mul_of_nonneg_left r cp
  rw [mul_left_comm C 4,← mul_assoc] at w
  refine countMixed n z.coeff lp tp (by positivity) z.terminal
    ⟨z.rest.1.trans w,z.rest.2.trans w⟩ ?_
    (fun e => ⟨emptyPair e f,emptyPair e g⟩) (fun e => singlePair e f g z.active) ?_
  · intro e
    have k := mul_le_mul_of_nonneg_left (v e) cp
    rw [mul_left_comm C 4,← mul_assoc] at k
    exact ⟨z.member.1.trans k,z.member.2.trans k⟩
  intro e
  have j : C*curvatureBudget t n ≤ 4*C*curvatureBudget t n :=
    mul_le_mul_of_nonneg_right (by linarith) (curvatureBudget_nonneg tp n)
  exact ⟨(manyPair tp cp z.coeff f (fun i x y => (z.donor i x y).1) e).trans j,
    (manyPair tp cp z.coeff g (fun i x y => (z.donor i x y).2) e).trans j⟩

end SpatialBarrier

end

/-! ### FrozenAverage -/

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace SpatialBarrier

variable {J : Type*} {s : Finset J} {m : J → ℕ} {h C L t a A b c : ℝ} {f g : J → ℝ}

theorem FrozenRow.absolute (z : FrozenRow s m t C L h a A b c f g)
    (tp : 0 < t) (tu : t ≤ 1) (cp : 0 ≤ C) :
    |frozenTerm s m h a A b c f g| ≤ (64*(C/t^2))*curvatureBudget t (∑ i ∈ s, m i) := by
  let n := ∑ i ∈ s, m i
  let E := (C/t^2)*(4*curvatureBudget t n)
  obtain ⟨r,_,q⟩ := curvatureGrowth tp tu n
  have l : C ≤ C/t := le_div_self cp tp tu
  have k : C/t ≤ C/t^2 := div_le_div_of_nonneg_left cp (by positivity) (by nlinarith)
  have low : C*((n : ℝ)+1)^2 ≤ E := mul_le_mul (l.trans k) r (sq_nonneg _) (by positivity)
  have mid : C*(((n : ℝ)+1)^2/t) ≤ E := by
    rw [← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul k r (sq_nonneg _) (by positivity)
  have donor : (n : ℝ)^2*(C/t^2) ≤ E := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left q (by positivity)
  have u := (countPairSq z.coeff f (fun i x y => (z.donor i x y).1)).trans donor
  have v := (countPairSq z.coeff g (fun i x y => (z.donor i x y).2)).trans donor
  have ep := (mul_nonneg z.coeff (sq_nonneg _)).trans u
  have w := addMixed z.coeff (addMixed z.coeff (z.member.1.trans mid) (z.rest.1.trans low))
    (u.trans (show E ≤ 4*E by linarith))
  have y := addMixed z.coeff (addMixed z.coeff (z.member.2.trans mid) (z.rest.2.trans low))
    (v.trans (show E ≤ 4*E by linarith))
  change |h*(a+b+countPair s m f)*(A+c+countPair s m g)| ≤ 64*(C/t^2)*curvatureBudget t n
  rw [show 64*(C/t^2)*curvatureBudget t n = 16*E by unfold E; ring]
  apply abs_le.mpr
  constructor
  · linarith only [w,y,mul_nonneg z.coeff (sq_nonneg
      ((a+b+countPair s m f)+(A+c+countPair s m g)))]
  linarith only [w,y,mul_nonneg z.coeff (sq_nonneg
    ((a+b+countPair s m f)-(A+c+countPair s m g)))]

variable [Fintype J]

theorem frozenAverage (r : J → ℝ≥0) (s : Finset J) (M : ℝ)
    (tp : 0 < t) (tu : t ≤ 1) (cp : 0 ≤ C) (lp : 1 ≤ L)
    (rate : ((∑ i ∈ s, r i : ℝ≥0) : ℝ) ≤ M*t)
    (h a A b c : (J → ℕ) → ℝ) (f g : (J → ℕ) → J → ℝ)
    (z : ∀ n, FrozenRow s n t C L (h n) (a n) (A n) (b n) (c n) (f n) (g n)) :
    Integrable (fun n => frozenTerm s n (h n) (a n) (A n) (b n) (c n) (f n) (g n))
      (Measure.pi (fun i => poissonMeasure (r i))) ∧
    -(16*L*(4*C)*(1+M+(9/2)*M^2)) ≤
      ∫ n, frozenTerm s n (h n) (a n) (A n) (b n) (c n) (f n) (g n)
        ∂Measure.pi (fun i => poissonMeasure (r i)) := by
  let F := fun n => frozenTerm s n (h n) (a n) (A n) (b n) (c n) (f n) (g n)
  have k := (uniformCountBudget r s t M tp rate).1.const_mul (64*(C/t^2))
  have i : Integrable F (Measure.pi (fun i => poissonMeasure (r i))) := by
    refine k.mono' (measurable_of_countable F).aestronglyMeasurable (Eventually.of_forall ?_)
    intro n
    rw [Real.norm_eq_abs]
    exact (z n).absolute tp tu cp
  have l := zero_le_one.trans lp
  exact ⟨i,averagedCurvature r s t M _ tp (by positivity) rate F i
    (fun n => (z n).lower tp tu cp lp)⟩

end SpatialBarrier

end
