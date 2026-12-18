module

/- Adapted from spatial-global-attractor, Spatial/Part02.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier. Imports are
   local to this package and the domain estimates are supplied separately. -/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SpatialRelaxation.SelectorTree
public import SpatialRelaxation.SelectorGradients

@[expose] public section

/-! ### SortedBound -/

section

open Real
namespace SpatialBarrier.Frame
variable {n : ℕ} {J : Type*} [Finite J]

def WeightedHessian (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (H : ℝ) :=
  ∀ i j, max (x i) (x j) *
    |fderiv ℝ (fderiv ℝ G) x (Pi.single i 1) (Pi.single j 1)| ≤ H

theorem sortedBound (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L H : ℝ) (T : PriceTree (Fin n → ℝ)), 0 < L ∧ T.Valid (positiveCone (Fin n)) ∧
      ∀ x, SmallPoint x → Antitone x → WeightedHessian T.value x H ∧
      ∀ i, (0 < fderiv ℝ T.value x (castDirection (v i)) → B < logScore x (v i)) ∧
        L * fderiv ℝ T.value x (castDirection (v i)) ≤ logScore x (v i) + L := by
  let l := List.finRange n
  obtain ⟨L,T,lp,h,geo,k⟩ := leafComparison l (List.nodup_finRange n)
    (List.toFinset_finRange n) (signedList v) B
  obtain ⟨C,cp,cb⟩ := transitionBound
  refine ⟨L,((suffixes l).length : ℝ) * (12*C/exp (-L)),T,lp,h,?_⟩
  intro x p a
  have r := k x p.1 (fun i => (p.2 i).le) (sortedRange a)
  have sp (i : Fin n) : PriceTree.Spread x (Pi.single i 1) T := by
    intro y z hy hz
    have u := r (.inl (.inr i)) y
    have w := r (.inr (.inr i)) z
    have e : castDirection (signedList v (.inl (.inr i))) = Pi.single i 1 := by
      ext; simp [castDirection,signedList,Pi.single_apply]
    have f : castDirection (signedList v (.inr (.inr i))) = -Pi.single i 1 := by
      ext; simp [castDirection,signedList,Pi.single_apply]
    rw [e] at u
    rw [f] at w
    have r₁ := (u hy).2
    have r₂ := (w hz).2
    simp [logScore,signedList,Pi.single_apply] at r₁ r₂
    exact le_of_mul_le_mul_left (by linarith only [r₁,r₂]) lp
  constructor
  · intro i j
    exact PriceTree.treeHessian openCone p.1 cp cb ((p.1 i).le.trans (le_max_left _ _))
      geo h (suffixShelter p.1 i j l) (sp i) (sp j)
  intro i
  obtain ⟨y,hy,le⟩ := PriceTree.derivativeLeaf openCone T h p.1 (castDirection (v i))
  have u := r (.inl (.inl i)) y hy
  exact ⟨fun pos => u.1 (pos.trans_le le),(mul_le_mul_of_nonneg_left le lp.le).trans u.2⟩

end SpatialBarrier.Frame

end

/-! ### WallHessian -/

section

open Filter
open scoped ContDiff Topology
namespace SpatialBarrier
open SpatialBarrier.Frame

variable {n : ℕ} {x : Fin n → ℝ} {T : PriceTree (Fin n → ℝ)}

theorem chamberUnique : UniqueDiffOn ℝ {x : Fin n → ℝ | Antitone x} := by
  apply uniqueDiffOn_convex
  · intro x p y q a b ha hb _ i j ij
    exact add_le_add (mul_le_mul_of_nonneg_left (p ij) ha) (mul_le_mul_of_nonneg_left (q ij) hb)
  let z : Fin n → ℝ := fun i => -(i.val : ℝ)
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [orderStable z] with y hy
  intro i j ij
  rcases ij.eq_or_lt with e|l
  · exact le_of_eq (congrArg y e.symm)
  have d : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from l)
  exact (hy j i (neg_lt_neg d)).le

theorem wallHessian (v : T.Valid (positiveCone (Fin n))) (g : GapRule T)
    (p : SmallPoint x) (a : Antitone x) :
    fderiv ℝ (fderiv ℝ (T.value ∘ orderedPoint)) x = fderiv ℝ (fderiv ℝ T.value) x := by
  have e : fderiv ℝ (T.value ∘ orderedPoint) =ᶠ[𝓝[{y | Antitone y}] x] fderiv ℝ T.value := by
    filter_upwards [p.near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y q b
    exact (smoothWall v q.1 b (g.flat q)).2
  have h : ContDiffAt ℝ 1 (fderiv ℝ T.value) x :=
    (PriceTree.smooth openCone T v p.1).fderiv_right (by decide)
  have k : ContDiffAt ℝ 1 (fderiv ℝ (T.value ∘ orderedPoint)) x :=
    (smoothSorted v g p).1.fderiv_right (by decide)
  exact (chamberUnique x a).eq (k.differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
    ((h.differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq e
      (smoothWall v p.1 a (g.flat p)).2)

end SpatialBarrier

end

/-! ### PermHessian -/

section

open Filter
open scoped ContDiff
namespace SpatialBarrier
open SpatialBarrier.Frame

variable {n : ℕ} {x : Fin n → ℝ} {T : PriceTree (Fin n → ℝ)}

theorem permHessian {F : (Fin n → ℝ) → ℝ} (σ : Equiv.Perm (Fin n))
    (eq : ∀ y, F (shuffle σ y) = F y)
    (c : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ F (shuffle σ y)) (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ F) x v w =
      fderiv ℝ (fderiv ℝ F) (shuffle σ x) (shuffle σ v) (shuffle σ w) := by
  have e : F ∘ shuffle σ = F := funext eq
  have s := c.self_of_nhds.comp x (shuffle σ).contDiff.contDiffAt
  rw [e] at s
  have d := alongSlope c.self_of_nhds (shuffle σ v) (shuffle σ w)
  have l : Tendsto (fun t : ℝ => x + t • v) (nhds 0) (nhds x) := by
    have u : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using u.tendsto 0
  refine (alongSlope s v w).unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [l.eventually c] with r cr
  have b := ((cr.differentiableAt (by simp)).hasFDerivAt.comp (x+r • v)
    (shuffle σ).hasFDerivAt).fderiv
  rw [e,map_add,map_smul] at b
  exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L w) b

theorem shuffleSingle (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    shuffle σ (Pi.single i 1) = Pi.single (σ.symm i) 1 := by
  ext j
  change (Pi.single i 1 : Fin n → ℝ) (σ j) = _
  simp only [Pi.single_apply,Equiv.eq_symm_apply]

theorem globalHessian (v : T.Valid (positiveCone (Fin n))) (g : GapRule T)
    {H : ℝ} (h : ∀ y, SmallPoint y → Antitone y → WeightedHessian T.value y H)
    (p : SmallPoint x) : WeightedHessian (T.value ∘ orderedPoint) x H := by
  let σ := descending x
  have c : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ (T.value ∘ orderedPoint) (shuffle σ y) :=
    p.near.mono fun y q => (smoothSorted v g (x := shuffle σ y)
      ⟨fun i => q.1 (σ i),fun i => q.2 (σ i)⟩).1
  have b : WeightedHessian (T.value ∘ orderedPoint) (shuffle σ x) H := by
    change WeightedHessian (T.value ∘ orderedPoint) (orderedPoint x) H
    intro i j
    rw [wallHessian v g p.ordered (orderedAnti x)]
    exact h _ p.ordered (orderedAnti x) i j
  intro i j
  rw [permHessian (F := T.value ∘ orderedPoint) σ (fun y => congrArg T.value (orderedPerm y σ)) c,shuffleSingle,shuffleSingle]
  have u := b (σ.symm i) (σ.symm j)
  change max (x (σ (σ.symm i))) (x (σ (σ.symm j))) * _ ≤ H at u
  rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at u

end SpatialBarrier

end

/-! ### LogarithmicSelector -/

section

open Filter
open scoped ContDiff
namespace SpatialBarrier.Frame
variable {n : ℕ} {J : Type*} [Finite J]

theorem WeightedHessian.scale {G : (Fin n → ℝ) → ℝ} {x H L}
    (h : WeightedHessian G x H) (lp : 0 < L)
    (c : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ G y) : WeightedHessian (L • G) x (L * H) := by
  have eq : fderiv ℝ (L • G) =ᶠ[nhds x] fun y => L • fderiv ℝ G y :=
    c.mono fun _ d => ((d.differentiableAt (by simp)).hasFDerivAt.const_smul L).fderiv
  have s : ContDiffAt ℝ 1 (fderiv ℝ G) x := c.self_of_nhds.fderiv_right (by decide)
  have b : fderiv ℝ (fderiv ℝ (L • G)) x = L • fderiv ℝ (fderiv ℝ G) x :=
    eq.fderiv_eq.trans (((s.differentiableAt (by decide)).hasFDerivAt.const_smul L).fderiv)
  intro i j
  rw [b,smul_apply,smul_apply,smul_eq_mul,
    abs_mul,abs_of_pos lp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i j) lp.le

theorem permutedBound (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L H : ℝ) (T : PriceTree (Fin n → ℝ)), 0 < L ∧ T.Valid (positiveCone (Fin n)) ∧
      GapRule T ∧ (∀ x, SmallPoint x → WeightedHessian (T.value ∘ orderedPoint) x H) ∧
      ∀ x, SmallPoint x → ∀ i,
      (0 < fderiv ℝ (T.value ∘ orderedPoint) x (castDirection (v i)) → B < logScore x (v i)) ∧
      L * fderiv ℝ (T.value ∘ orderedPoint) x (castDirection (v i)) ≤ logScore x (v i) + L := by
  obtain ⟨L,H,T,lp,h,k⟩ := sortedBound (enlarged v) (max 1 B)
  have g : GapRule T := by
    intro y p a i j lt
    have r := ((k y p a).2 (.inl (i,j))).1
    simp only [enlarged,gapEvaluation,gapScore] at r
    exact (le_max_left 1 B).trans_lt (r (sub_pos.mpr lt))
  refine ⟨L,H,T,lp,h,g,fun _ p => globalHessian h g (fun y q a => (k y q a).1) p,?_⟩
  intro x p i
  rw [(smoothSorted h g p).2,ContinuousLinearMap.comp_apply]
  have r := (k (orderedPoint x) p.ordered (orderedAnti x)).2 (.inr (descending x,i))
  change (0 < fderiv ℝ T.value (orderedPoint x) (castDirection (v i ∘ descending x)) →
    max 1 B < logScore (x ∘ descending x) (v i ∘ descending x)) ∧
    L * fderiv ℝ T.value (orderedPoint x) (castDirection (v i ∘ descending x)) ≤
      logScore (x ∘ descending x) (v i ∘ descending x) + L at r
  rw [scorePerm] at r
  exact ⟨fun u => (le_max_right 1 B).trans_lt (r.1 u),r.2⟩

theorem logarithmicSelector (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (L H : ℝ) (G : (Fin n → ℝ) → ℝ), 0 < L ∧
    (∀ x σ, G (x ∘ (σ : Equiv.Perm (Fin n))) = G x) ∧
    ConcaveOn ℝ {x | SmallPoint x} G ∧
    ∀ x, SmallPoint x → 0 ≤ G x ∧ ContDiffAt ℝ ∞ G x ∧ WeightedHessian G x H ∧
      (∀ i, |partialPrice (fderiv ℝ G x) i + Real.log (x i)| ≤ L) ∧
      (∀ i, (0 < fderiv ℝ G x (castDirection (v i)) → B < logScore x (v i)) ∧
        |fderiv ℝ G x (castDirection (v i)) - logScore x (v i)| ≤ L) := by
  obtain ⟨L,H,T,lp,h,g,z,k⟩ := permutedBound (signedList v) B
  let F := T.value ∘ orderedPoint
  refine ⟨L,L*H,L • F,lp,fun x σ => ?_,(sortedConcave h g).smul lp.le,?_⟩
  · change L * T.value (orderedPoint (x ∘ σ)) = L * T.value (orderedPoint x)
    rw [orderedPerm]
  intro x p
  have c : ContDiffAt ℝ ∞ F x := (smoothSorted h g p).1
  have d : fderiv ℝ (L • F) x = L • fderiv ℝ F x :=
    ((c.differentiableAt (by simp)).hasFDerivAt.const_smul L).fderiv
  refine ⟨mul_nonneg lp.le (T.bounds h p.ordered.1).1,contDiffAt_const.smul c,
    (z x p).scale lp (p.near.mono fun _ q => (smoothSorted h g q).1),?_⟩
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

/-! ### ExtendPrices -/

section

open Real
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ}

noncomputable def ideal (x : Fin n → ℝ) := ∑ i, (x i - x i * log (x i))

theorem idealContinuous : Continuous (ideal (n := n)) := by
  unfold ideal
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).sub
    (continuous_mul_log.comp (continuous_apply i))

theorem idealSlope {x : Fin n → ℝ} (p : SmallPoint x) :
    HasFDerivAt ideal (∑ i, (-log (x i)) • (ContinuousLinearMap.proj i :
      (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  unfold ideal
  apply HasFDerivAt.fun_sum
  intro i _
  have h : HasDerivAt (fun t => t - t * log t) (-log (x i)) (x i) := by
    simpa using! (hasDerivAt_id' (x i)).sub (hasDerivAt_mul_log (p.1 i).ne')
  exact h.comp_hasFDerivAt x (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt

theorem priceNorm (A : (Fin n → ℝ) →L[ℝ] ℝ) {L : ℝ} (lp : 0 ≤ L)
    (b : ∀ i, |partialPrice A i| ≤ L) : ‖A‖ ≤ n * L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [sumPrice]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, L * ‖x‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (b i) (norm_le_pi_norm x i) (norm_nonneg _) lp
    _ = _ := by simp [mul_assoc]

theorem extendPrices {G : (Fin n → ℝ) → ℝ} {L : ℝ} (lp : 0 ≤ L)
    (d : ∀ x, SmallPoint x → DifferentiableAt ℝ G x)
    (b : ∀ x, SmallPoint x → ∀ i, |partialPrice (fderiv ℝ G x) i + log (x i)| ≤ L) :
    ∃ R : (Fin n → ℝ) → ℝ, LipschitzWith ⟨n * L,by positivity⟩ R ∧
      ∀ x, SmallPoint x → G x = ideal x + R x := by
  have r (x) (p : SmallPoint x) := (d x p).hasFDerivAt.sub (idealSlope p)
  have k : LipschitzOnWith ⟨n * L,by positivity⟩ (G - ideal) {x | SmallPoint x} := by
    apply convexSmall.lipschitzOnWith_of_nnnorm_fderiv_le (fun x p => (r x p).differentiableAt)
    intro x p
    change ‖fderiv ℝ (G - ideal) x‖ ≤ (n:ℝ) * L
    rw [(r x p).fderiv]
    apply priceNorm _ lp
    intro i
    simpa [partialPrice,sum_apply,Pi.single_apply] using b x p i
  obtain ⟨R,h,e⟩ := k.extend_real
  exact ⟨R,h,fun x p => by rw [← e p,Pi.sub_apply]; ring⟩

end SpatialBarrier.Frame

end

/-! ### NormalizedPrice -/

section

open Filter Real
open scoped NNReal ContDiff
namespace SpatialBarrier.Frame
variable {n : ℕ} {G R : (Fin n → ℝ) → ℝ} {K : ℝ≥0}

noncomputable def normalized (R : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  ideal x + (R x - R 0)

theorem normalizedContinuous (r : LipschitzWith K R) : Continuous (normalized R) :=
  idealContinuous.add (r.continuous.sub continuous_const)

theorem normalizedError (r : LipschitzWith K R) (x : Fin n → ℝ) :
    |normalized R x - ideal x| ≤ K * ‖x‖ := by
  rw [normalized,add_sub_cancel_left]
  simpa [Real.dist_eq] using r.dist_le_mul x 0

theorem normalizedLower (r : LipschitzWith K R) {x : Fin n → ℝ}
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ exp (-K)) :
    (∑ i, x i) ≤ normalized R x := by
  have bound : ‖x‖ ≤ ∑ i, x i := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => lo i)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (lo i)]
    exact Finset.single_le_sum (fun j _ => lo j) (Finset.mem_univ i)
  have s : ∑ i, (x i + K * x i) ≤ ideal x := by
    apply Finset.sum_le_sum
    intro i _
    rcases (lo i).eq_or_lt with e|l
    · simp [← e]
    have b := log_le_log l (hi i)
    rw [log_exp] at b
    linarith only [mul_le_mul_of_nonneg_left b l.le]
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at s
  linarith only [s,(abs_le.mp (normalizedError r x)).1,mul_le_mul_of_nonneg_left bound K.coe_nonneg]

theorem normalizedLocal (e : ∀ y, SmallPoint y → G y = ideal y + R y)
    {x : Fin n → ℝ} (p : SmallPoint x) :
    normalized R =ᶠ[nhds x] (fun y => G y - R 0) := by
  filter_upwards [p.near] with y q
  rw [normalized,e y q,add_sub_assoc]

theorem normalizedDeriv (e : ∀ y, SmallPoint y → G y = ideal y + R y)
    {x : Fin n → ℝ} (p : SmallPoint x) (d : ∀ y, SmallPoint y → DifferentiableAt ℝ G y) :
    fderiv ℝ (normalized R) =ᶠ[nhds x] fderiv ℝ G := by
  filter_upwards [p.near] with y q
  exact (normalizedLocal e q).fderiv_eq.trans (((d y q).hasFDerivAt.sub_const _).fderiv)

end SpatialBarrier.Frame

end

/-! ### RootPrice -/

section

open Real
namespace SpatialBarrier.Frame

theorem rootLogBound {x : ℝ} (p : 0 < x) : √x * (-log x) ≤ 2 := by
  have q := sqrt_pos.mpr p
  have l := log_le_sub_one_of_pos (inv_pos.mpr q)
  rw [log_inv,log_sqrt p.le] at l
  have b := mul_le_mul_of_nonneg_left l q.le
  rw [mul_sub,mul_inv_cancel₀ q.ne'] at b
  linarith

theorem priceRoot {x L g : ℝ} (p : 0 < x) (l : 0 ≤ L) (u : x ≤ exp (-L))
    (e : |g + log x| ≤ L) : 0 ≤ g ∧ g ≤ L - log x ∧ √x * |g| ≤ L + 2 := by
  have h := log_le_log p u
  rw [log_exp] at h
  have lo : 0 ≤ g := by linarith [(abs_le.mp e).1]
  have up : g ≤ L - log x := by linarith [(abs_le.mp e).2]
  refine ⟨lo,up,?_⟩
  rw [abs_of_nonneg lo]
  have r := sqrt_le_sqrt (u.trans (exp_le_one_iff.mpr (neg_nonpos.mpr l)))
  rw [sqrt_one] at r
  linarith only [rootLogBound p,mul_le_mul_of_nonneg_left up (sqrt_nonneg x),
    mul_le_mul_of_nonneg_right r l]

theorem rootCurvature {x y H g : ℝ} (p : 0 ≤ x)
    (b : max x y * |g| ≤ H) : √x * √y * |g| ≤ H := by
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg g)).trans b
  have r := mul_le_mul (sqrt_le_sqrt (le_max_left x y)) (sqrt_le_sqrt (le_max_right x y))
    (sqrt_nonneg y) (sqrt_nonneg (max x y))
  rwa [mul_self_sqrt (p.trans (le_max_left _ _))] at r

end SpatialBarrier.Frame

end

/-! ### FeeRate -/

section

open Real
namespace SpatialBarrier.Correction

variable {G : Type*} [Fintype G]

noncomputable def scoreRate (X w dX dw : G → ℝ) (v dv dT : ℝ) :=
  dv/v - (∑ g, (dw g*log (X g+v)+w g*((dX g+dv)/(X g+v)))) - dT

noncomputable def errorRate (X w dX dw : G → ℝ) (v dv T dT n dn : ℝ) :=
  v*dn*fee X w T v + v*n*smoothTransition (score X w T v)*scoreRate X w dX dw v dv dT

theorem feeRate {X w : ℝ → G → ℝ} {dX dw : G → ℝ} {v T n : ℝ → ℝ}
    {t dv dT dn : ℝ} (xp : ∀ g, 0 ≤ X t g) (vp : 0 < v t)
    (u : HasDerivAt v dv t) (h : HasDerivAt T dT t) (k : HasDerivAt n dn t)
    (a : ∀ g, HasDerivAt (fun s => X s g) (dX g) t)
    (b : ∀ g, HasDerivAt (fun s => w s g) (dw g) t) :
    HasDerivAt (fun s => v s * (n s*fee (X s) (w s) (T s) (v s)))
      (dv*(n t*fee (X t) (w t) (T t) (v t)) +
        errorRate (X t) (w t) dX dw (v t) dv (T t) dT (n t) dn) t := by
  have l (g) (_ : g ∈ Finset.univ) := (b g).mul (((a g).add u).log
    (show X t g + v t ≠ 0 from (add_pos_of_nonneg_of_pos (xp g) vp).ne'))
  have d : HasDerivAt (fun s => score (X s) (w s) (T s) (v s))
      (scoreRate (X t) (w t) dX dw (v t) dv dT) t :=
    ((u.log vp.ne').sub (HasDerivAt.fun_sum l)).sub h
  have r := u.mul (k.mul ((switchDeriv _).comp t d))
  unfold errorRate fee
  convert! r using 1
  simp only [Pi.mul_apply,Function.comp_apply]
  ring

theorem logPayment {v D C r x : ℝ} (vp : 0 < v) (vx : v ≤ x) (xu : x ≤ 1)
    (dp : 0 ≤ D) (cp : 0 ≤ C) (act : v ≤ C*D) (rate : |r| ≤ C*√D) :
    v*|r*log x| ≤ C*(C+1)*D := by
  have l := neg_le_neg (log_le_log vp vx)
  have q := log_nonpos (vp.le.trans vx) xu
  have f := Frame.rootLogBound vp
  have g : 2*√v*√D ≤ (C+1)*D := by
    nlinarith only [sq_nonneg (√v-√D),sq_sqrt vp.le,sq_sqrt dp,act]
  rw [abs_mul,abs_of_nonpos q]
  calc
    _ ≤ v*(C*√D*(-log v)) := mul_le_mul_of_nonneg_left
      (mul_le_mul rate l (by linarith) (by positivity)) vp.le
    _ = C*√v*√D*(√v*(-log v)) := by
      linear_combination C*√D*log v * sq_sqrt vp.le
    _ ≤ C*√v*√D*2 := mul_le_mul_of_nonneg_left f (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left g cp]

end SpatialBarrier.Correction

end

/-! ### ScoreCost -/

section

open Real
namespace SpatialBarrier.Correction

variable {G : Type*} [Fintype G] {X w dX dw : G → ℝ} {C D v dv T dT n dn : ℝ}

theorem groupRate {x dx : ℝ} (vp : 0 < v) (xp : 0 ≤ x)
    (cp : 0 ≤ C) (dp : 0 ≤ D) (act : v ≤ C*D)
    (loss : -(C*x) ≤ dx) (dr : -(C*D) ≤ dv) :
    -(C*(C+1)*D) ≤ v*((dx+dv)/(x+v)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < x+v)]
  linarith only [mul_le_mul_of_nonneg_left loss vp.le,mul_le_mul_of_nonneg_left dr vp.le,
    mul_le_mul_of_nonneg_left act (mul_nonneg cp xp),show 0 ≤ C*D*x by positivity,
    show 0 ≤ C^2*D*v by positivity]

noncomputable def feeCost (m : ℕ) (C : ℝ) := m*(C*(C+1)*(C+1))
noncomputable def rateCost (m : ℕ) (C : ℝ) := C + feeCost m C + C*C

theorem scoreCost (vp : 0 < v) (cp : 0 ≤ C) (dp : 0 ≤ D) (act : v ≤ C*D)
    (dr : |dv| ≤ C*D) (tr : -C ≤ dT)
    (p : ∀ g, 0 ≤ X g) (u : ∀ g, X g+v ≤ 1)
    (q : ∀ g, w g ∈ Set.Icc 0 C) (loss : ∀ g, -(C*X g) ≤ dX g)
    (rate : ∀ g, |dw g| ≤ C*√D) :
    v*scoreRate X w dX dw v dv dT ≤ rateCost (Fintype.card G) C*D := by
  have k (g) : -(C*(C+1)*(C+1)*D) ≤
      v*(dw g*log (X g+v)+w g*((dX g+dv)/(X g+v))) := by
    have a := logPayment vp (le_add_of_nonneg_left (p g)) (u g) dp cp act (rate g)
    have b := groupRate vp (p g) cp dp act (loss g) (abs_le.mp dr).1
    linarith only [a,mul_le_mul_of_nonneg_left (neg_le_abs (dw g*log (X g+v))) vp.le,
      mul_le_mul_of_nonneg_left b (q g).1,
      mul_le_mul_of_nonneg_right (q g).2 (show 0 ≤ C*(C+1)*D by positivity)]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun g _ => k g)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at z
  unfold scoreRate rateCost feeCost
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ vp.ne']
  linarith only [z,(abs_le.mp dr).2,mul_le_mul_of_nonneg_left tr vp.le,
    mul_le_mul_of_nonneg_left act cp]

end SpatialBarrier.Correction

end

/-! ### ErrorCost -/

section

open Real
namespace SpatialBarrier.Correction

variable {G : Type*} [Fintype G] {X w dX dw : G → ℝ} {C D v dv T dT n dn : ℝ}

theorem residentCost (vp : 0 < v) (vu : v ≤ 1) (cp : 0 ≤ C) (dp : 0 ≤ D)
    (act : v ≤ C*D) (tp : 0 ≤ T) (p : ∀ g, 0 ≤ X g)
    (q : ∀ g, w g ∈ Set.Icc 0 C) (rate : |dn| ≤ C*√D) :
    v*dn*fee X w T v ≤ feeCost (Fintype.card G) C*D := by
  have h := log_nonpos vp.le vu
  have b : fee X w T v ≤ Fintype.card G*(C*(-log v)) := by
    apply (rampRange _).2.2.trans
    have s := Finset.sum_le_sum (s := Finset.univ) (fun g _ => show
        -(C*(-log v)) ≤ w g*log (X g+v) by
      linarith only [mul_le_mul_of_nonneg_left
        (log_le_log vp (le_add_of_nonneg_left (p g))) (q g).1,
        mul_le_mul_of_nonneg_right (q g).2 (neg_nonneg.mpr h)])
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
    unfold score
    exact max_le (by linarith only [s,h,tp])
      (mul_nonneg (by positivity) (mul_nonneg cp (neg_nonneg.mpr h)))
  have l := logPayment vp le_rfl vu dp cp act rate
  rw [abs_mul,abs_of_nonpos h] at l
  calc
    _ ≤ v*|dn| *fee X w T v := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) vp.le) (rampRange _).1
    _ ≤ _ := by
      unfold feeCost
      linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ v*|dn| by positivity),
        mul_le_mul_of_nonneg_left l (show 0 ≤ (Fintype.card G : ℝ)*C by positivity),
        show 0 ≤ (Fintype.card G : ℝ)*(C*(C+1))*D by positivity]

noncomputable def correctionCost (m : ℕ) (C : ℝ) := feeCost m C+C*rateCost m C

theorem errorCost (vp : 0 < v) (vu : v ≤ 1) (cp : 0 ≤ C) (dp : 0 ≤ D)
    (tp : 0 ≤ T) (tr : -C ≤ dT) (np : n ∈ Set.Icc 0 C) (nz : n = 0 → dn = 0)
    (nr : |dn| ≤ C*√D) (p : ∀ g, 0 ≤ X g) (u : ∀ g, X g+v ≤ 1)
    (q : ∀ g, w g ∈ Set.Icc 0 C) (loss : ∀ g, -(C*X g) ≤ dX g)
    (rate : ∀ g, |dw g| ≤ C*√D)
    (act : 0 < n → 0 < score X w T v → v ≤ C*D ∧ |dv| ≤ C*D) :
    errorRate X w dX dw v dv T dT n dn ≤ correctionCost (Fintype.card G) C*D := by
  have z : 0 ≤ correctionCost (Fintype.card G) C*D := by
    unfold correctionCost rateCost feeCost
    positivity
  unfold errorRate
  rcases np.1.eq_or_lt with e|e
  · rw [nz e.symm,← e]
    simpa using z
  by_cases h : 0 < score X w T v
  · obtain ⟨a,b⟩ := act e h
    have j := scoreCost vp cp dp a b tr p u q loss rate
    have l := residentCost vp vu cp dp a tp p q nr
    have k := smoothTransition.nonneg (score X w T v)
    have m := (mul_le_of_le_one_right e.le (smoothTransition.le_one (score X w T v))).trans np.2
    have d : 0 ≤ rateCost (Fintype.card G) C*D := by unfold rateCost feeCost; positivity
    unfold correctionCost
    linarith only [l,mul_le_mul_of_nonneg_left j (mul_nonneg e.le k),
      mul_le_mul_of_nonneg_right m d]
  simpa only [fee,switchLeft (le_of_not_gt h),smoothTransition.zero_of_nonpos (le_of_not_gt h),
    mul_zero,zero_mul,add_zero] using z

end SpatialBarrier.Correction

end

/-! ### PotentialRate -/

section

open Real
namespace SpatialBarrier.Correction

variable {G J : Type*} [Fintype G] [Fintype J]

noncomputable def potential (N : J → J → ℝ) (X : G → ℝ) (w : J → G → ℝ)
    (T : ℝ) (b : J → ℝ) := ∑ i, b i*price N X w T i (b i)

theorem potentialRate {N : ℝ → J → J → ℝ} {X : ℝ → G → ℝ} {w : ℝ → J → G → ℝ}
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
      b t i ≤ C*D ∧ |db i| ≤ C*D) :
    ∃ z, HasDerivAt (fun s => potential (N s) (X s) (w s) (T s) (b s)) z t ∧
      z ≤ (∑ i, price (N t) (X t) (w t) (T t) i (b t i)*db i) +
        Fintype.card J*(Fintype.card J*(correctionCost (Fintype.card G) C*D)) := by
  have h (i : J) (_ : i ∈ Finset.univ) := HasDerivAt.fun_sum
    (fun j (_ : j ∈ Finset.univ) => feeRate (X := X) (w := fun s => w s j)
      (v := fun s => b s i) (n := fun s => N s j i) p (bp i) (du i) dt (dn j i) dx (dy j))
  have v := HasDerivAt.fun_sum h
  unfold potential price
  simp_rw [Finset.mul_sum]
  refine ⟨_,v,?_⟩
  let L := correctionCost (Fintype.card G) C*D
  have c : (Fintype.card J : ℝ)*((Fintype.card J : ℝ)*L) = ∑ _i : J, ∑ _j : J, L := by
    simp
  rw [c,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm (db i)]
  exact add_le_add le_rfl (errorCost (bp i) (bu i) cp dp tp tr (np j i) (nz j i)
    (nr j i) p (u i) (q j) loss (rate j) (act j i))

end SpatialBarrier.Correction

end

/-! ### MixedRules -/

section

open Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E}

def SmoothNear (f : E → ℝ) (x : E) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

theorem SmoothNear.diff (h : SmoothNear f x) : DifferentiableAt ℝ f x :=
  h.self_of_nhds.differentiableAt (by decide)

theorem SmoothNear.line (h : SmoothNear f x) (v : E) :
    ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ ∞ f (x+t • v) := by
  have l : Tendsto (fun r : ℝ => x+r • v) (𝓝 0) (𝓝 x) := by
    have c : Continuous (fun r : ℝ => x+r • v) := by fun_prop
    simpa using c.tendsto 0
  exact l.eventually h

theorem productSlope (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x) (v : E) :
    fderiv ℝ (fun y => f y*g y) x v =
      fderiv ℝ f x v*g x+f x*fderiv ℝ g x v := by
  have t := along x v ((a.mul b).differentiableAt (by decide))
  have l := (along x v (a.differentiableAt (by decide))).mul
    (along x v (b.differentiableAt (by decide)))
  simpa using t.unique l

theorem productMixed (a : SmoothNear f x) (b : SmoothNear g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y*g y)) x v w =
      fderiv ℝ (fderiv ℝ f) x v w*g x + fderiv ℝ f x w*fderiv ℝ g x v +
      (fderiv ℝ f x v*fderiv ℝ g x w + f x*fderiv ℝ (fderiv ℝ g) x v w) := by
  have j := ((alongSlope a.self_of_nhds v w).mul (along x v b.diff)).add
    ((along x v a.diff).mul (alongSlope b.self_of_nhds v w))
  have h := j.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
    fderiv ℝ (fun y => f y*g y) (x+t • v) w)
    (((a.line v).and (b.line v)).mono fun _ p => productSlope p.1 p.2 w)
  simpa using (alongSlope (a.self_of_nhds.mul b.self_of_nhds) v w).unique h

theorem scalarSlope {P : ℝ → ℝ} (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ P (f x)) (v : E) :
    fderiv ℝ (fun y => P (f y)) x v = deriv P (f x)*fderiv ℝ f x v := by
  have t := along x v ((b.comp x a).differentiableAt (by decide))
  have j := along x v (a.differentiableAt (by decide))
  have h := (b.differentiableAt (by decide)).hasDerivAt.comp_of_eq (0:ℝ) j (by simp)
  exact t.unique h

theorem scalarMixed {P : ℝ → ℝ} (a : SmoothNear f x) (b : SmoothNear P (f x)) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => P (f y))) x v w =
      deriv (deriv P) (f x)*fderiv ℝ f x v*fderiv ℝ f x w +
      deriv P (f x)*fderiv ℝ (fderiv ℝ f) x v w := by
  have u := along x v a.diff
  have d : ContDiffAt ℝ 1 (deriv P) (f x) := b.self_of_nhds.derivWithin (by decide)
  have j := ((d.differentiableAt (by decide)).hasDerivAt.comp_of_eq (0:ℝ) u (by simp)).mul
    (alongSlope a.self_of_nhds v w)
  have z : ∀ᶠ r : ℝ in 𝓝 0, ContDiffAt ℝ ∞ P (f (x+r • v)) := by
    have l := u.continuousAt.tendsto
    simp only [zero_smul,add_zero] at l
    exact l.eventually b
  have h := j.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
    fderiv ℝ (fun y => P (f y)) (x+t • v) w)
    (((a.line v).and z).mono fun _ p => scalarSlope p.1 p.2 w)
  simpa using! (alongSlope (b.self_of_nhds.comp x a.self_of_nhds) v w).unique h

end SpatialBarrier.Correction

end

/-! ### JetBound -/

section

open Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x v w : E} {s C K : ℝ}

structure JetBound (f : E → ℝ) (x v w : E) (s C : ℝ) : Prop where
  smooth : SmoothNear f x
  val : |s*f x| ≤ C
  first : |s*fderiv ℝ f x v| ≤ C
  second : |s*fderiv ℝ f x w| ≤ C
  mixed : |s*s*fderiv ℝ (fderiv ℝ f) x v w| ≤ C

theorem JetBound.nonneg (a : JetBound f x v w s C) : 0 ≤ C :=
  (abs_nonneg _).trans a.val

theorem JetBound.plus (a : JetBound f x v w s C) (b : JetBound g x v w s K) :
    JetBound (fun y => f y+g y) x v w s (C+K) := by
  have e : fderiv ℝ (fun y => f y+g y) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [a.smooth,b.smooth] with y p q
    exact fderiv_add (p.differentiableAt (by decide)) (q.differentiableAt (by decide))
  have p : ContDiffAt ℝ 1 (fderiv ℝ f) x := a.smooth.self_of_nhds.fderiv_right (by decide)
  have q : ContDiffAt ℝ 1 (fderiv ℝ g) x := b.smooth.self_of_nhds.fderiv_right (by decide)
  refine ⟨((a.smooth.and b.smooth).mono fun _ h => h.1.add h.2),?_,?_,?_,?_⟩
  · rw [mul_add]; exact (abs_add_le _ _).trans (add_le_add a.val b.val)
  · rw [e.eq_of_nhds,Pi.add_apply,add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add a.first b.first)
  · rw [e.eq_of_nhds,Pi.add_apply,add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add a.second b.second)
  rw [e.fderiv_eq,fderiv_add (p.differentiableAt (by decide)) (q.differentiableAt (by decide)),
    add_apply,add_apply,mul_add]
  exact (abs_add_le _ _).trans (add_le_add a.mixed b.mixed)

private theorem pairCost {a b : ℝ} (h : |a| ≤ C) (k : |b| ≤ K) : |a*b| ≤ C*K := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem JetBound.coefficient (a : JetBound f x v w 1 C) (b : JetBound g x v w s K)
    (p : |s| ≤ 1) : JetBound (fun y => f y*g y) x v w s (4*(C*K)) := by
  have z := mul_nonneg a.nonneg b.nonneg
  obtain ⟨sm,m,h,k,r⟩ := a
  simp only [one_mul] at m h k r
  have sc {y : ℝ} (l : |y| ≤ C) : |s*y| ≤ C := (pairCost p l).trans_eq (one_mul _)
  have f₁ := sm.self_of_nhds
  have g₁ := b.smooth.self_of_nhds
  refine ⟨(sm.and b.smooth).mono (fun _ l => l.1.mul l.2),?_,?_,?_,?_⟩
  · rw [mul_left_comm]; exact (pairCost m b.val).trans (by linarith)
  · rw [productSlope f₁ g₁,mul_add,mul_left_comm s _ (g x),mul_left_comm s (f x)]
    exact (abs_add_le _ _).trans ((add_le_add (pairCost h b.val) (pairCost m b.first)).trans
      (by linarith))
  · rw [productSlope f₁ g₁,mul_add,mul_left_comm s _ (g x),mul_left_comm s (f x)]
    exact (abs_add_le _ _).trans ((add_le_add (pairCost k b.val) (pairCost m b.second)).trans
      (by linarith))
  rw [productMixed sm b.smooth]
  have t (a d : ℝ) : s*s*(a*d) = (s*a)*(s*d) := by ring
  rw [mul_add,mul_add,mul_add (s*s),t,t,t,mul_left_comm (s*s) (f x)]
  have u := add_le_add (pairCost (sc r) b.val) (pairCost (sc k) b.first)
  have l := add_le_add (pairCost (sc h) b.second) (pairCost m b.mixed)
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans u)
    ((abs_add_le _ _).trans l)).trans (by linarith))

end SpatialBarrier.Correction

end

/-! ### LogJet -/

section

open Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v w : E} {s C a d : ℝ}

theorem smoothLog (p : 0 < a) : SmoothNear log a := by
  filter_upwards [lt_mem_nhds p] with y h
  exact contDiffAt_log.mpr h.ne'

theorem scaledSlope (p : 0 < a) (sp : 0 ≤ s) (b : s ≤ √a)
    (c : |d| ≤ C*√a) :
    |s*(a⁻¹*d)| ≤ C := by
  rw [abs_mul,abs_mul,abs_of_nonneg sp,abs_of_pos (inv_pos.mpr p)]
  calc
    _ ≤ √a*(a⁻¹*(C*√a)) := mul_le_mul b (mul_le_mul_of_nonneg_left c (by positivity))
      (by positivity) (by positivity)
    _ = C := by
      rw [show √a*(a⁻¹*(C*√a)) = C*(a⁻¹*(√a*√a)) by ring,mul_self_sqrt p.le,
        inv_mul_cancel₀ p.ne',mul_one]

theorem logJet (a : SmoothNear f x) (p : 0 < f x) (u : f x ≤ 1)
    (sp : 0 ≤ s) (b : s ≤ √(f x)) (cp : 0 ≤ C)
    (l : |fderiv ℝ f x v| ≤ C*√(f x)) (r : |fderiv ℝ f x w| ≤ C*√(f x))
    (m : |fderiv ℝ (fderiv ℝ f) x v w| ≤ C) :
    JetBound (fun y => log (f y)) x v w s (2+C+C*C) := by
  have h := smoothLog p
  have n : C ≤ 2+C+C*C := by nlinarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [a,a.diff.continuousAt.eventually h] with y j k
    exact k.comp y j
  · rw [abs_mul,abs_of_nonneg sp,abs_of_nonpos (log_nonpos p.le u)]
    exact ((mul_le_mul_of_nonneg_right b (neg_nonneg.mpr (log_nonpos p.le u))).trans
      (Frame.rootLogBound p)).trans (by nlinarith)
  · rw [scalarSlope a.self_of_nhds h.self_of_nhds,deriv_log]
    exact (scaledSlope p sp b l).trans n
  · rw [scalarSlope a.self_of_nhds h.self_of_nhds,deriv_log]
    exact (scaledSlope p sp b r).trans n
  have t : deriv (deriv log) (f x) = -((f x)^2)⁻¹ := by
    rw [deriv_log']
    exact (hasDerivAt_inv p.ne').deriv
  rw [scalarMixed a h,t,deriv_log,mul_add]
  apply (abs_add_le _ _).trans
  have z (i j : ℝ) : s*s*(-((f x)^2)⁻¹*i*j) =
      -(s*((f x)⁻¹*i))*(s*((f x)⁻¹*j)) := by rw [← inv_pow]; ring
  rw [z,abs_mul,abs_neg]
  have k := mul_le_mul (scaledSlope p sp b l) (scaledSlope p sp b r) (abs_nonneg _) cp
  have y : s*s*(f x)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ p,one_mul]
    exact (mul_le_mul b b sp (sqrt_nonneg _)).trans_eq (mul_self_sqrt p.le)
  rw [← mul_assoc (s*s),abs_mul (s*s*(f x)⁻¹),abs_of_nonneg (by positivity : 0 ≤ s*s*(f x)⁻¹)]
  linarith only [k,mul_le_mul y m (abs_nonneg _) zero_le_one]

end SpatialBarrier.Correction

end

/-! ### GateJet -/

section

open Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x v w : E} {s C K : ℝ}

theorem JetBound.ramp (a : JetBound f x v w s C) (b : ∀ t, |deriv smoothTransition t| ≤ K) :
    JetBound (fun y => switchPlus (f y)) x v w s (C+K*C*C) := by
  have h := a.smooth.self_of_nhds
  have kp := (abs_nonneg _).trans (b 0)
  have p := a.nonneg
  have l : C ≤ C+K*C*C := le_add_of_nonneg_right (by positivity)
  have k : |smoothTransition (f x)| ≤ 1 := by
    rw [abs_of_nonneg (smoothTransition.nonneg _)]
    exact smoothTransition.le_one _
  have r : deriv switchPlus = smoothTransition := funext fun z => (switchDeriv z).deriv
  have sm : SmoothNear switchPlus (f x) := Eventually.of_forall fun _ => switchSmooth.contDiffAt
  have z {u : ℝ} (m : |s*u| ≤ C) : |s*(smoothTransition (f x)*u)| ≤ C := by
    rw [mul_left_comm,abs_mul]
    exact (mul_le_mul k m (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨a.smooth.mono (fun y t => switchSmooth.contDiffAt.comp y t),?_,?_,?_,?_⟩
  · have j : |switchPlus (f x)| ≤ |f x| := by
      rw [abs_of_nonneg (rampRange _).1]
      exact (rampRange _).2.2.trans (max_le (le_abs_self _) (abs_nonneg _))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left j (abs_nonneg s)).trans
      ((abs_mul s (f x)).symm.trans_le (a.val.trans l))
  · rw [scalarSlope h sm.self_of_nhds,r]
    exact (z a.first).trans l
  · rw [scalarSlope h sm.self_of_nhds,r]
    exact (z a.second).trans l
  rw [scalarMixed a.smooth sm,r,mul_add]
  have d (t u m : ℝ) : s*s*(t*u*m) = t*(s*u)*(s*m) := by ring
  rw [d,mul_left_comm (s*s)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul (smoothTransition _),add_comm C]
  exact add_le_add (mul_le_mul
    (mul_le_mul (b _) a.first (abs_nonneg _) kp) a.second (abs_nonneg _) (by positivity))
    ((mul_le_mul k a.mixed (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem JetBound.affinePay (a : JetBound g x v w s C) (b : SmoothNear f x)
    (p : 0 ≤ s) (u : s ≤ 1) (eq : f x = s*s) (kp : 0 ≤ K)
    (l : |fderiv ℝ f x v| ≤ K*s) (r : |fderiv ℝ f x w| ≤ K*s)
    (m : fderiv ℝ (fderiv ℝ f) x v w = 0) :
    JetBound (fun y => f y*g y) x v w 1 (K*C+K*C+C) := by
  have cp := a.nonneg
  have cost {z t : ℝ} (q : |z| ≤ K*s) (d : |s*t| ≤ C) : |z*t| ≤ K*C := by
    rw [abs_mul]
    rw [abs_mul,abs_of_nonneg p] at d
    exact (mul_le_mul_of_nonneg_right q (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d kp)
  have val {t : ℝ} (h : |s*t| ≤ C) : |f x*t| ≤ C := by
    rw [eq,mul_assoc,abs_mul,abs_of_nonneg p]
    exact (mul_le_mul u h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨(b.and a.smooth).mono (fun _ t => t.1.mul t.2),?_,?_,?_,?_⟩
  · rw [one_mul]; exact (val a.val).trans (by nlinarith)
  · rw [one_mul,productSlope b.self_of_nhds a.smooth.self_of_nhds]
    exact (abs_add_le _ _).trans ((add_le_add (cost l a.val) (val a.first)).trans (by nlinarith))
  · rw [one_mul,productSlope b.self_of_nhds a.smooth.self_of_nhds]
    exact (abs_add_le _ _).trans ((add_le_add (cost r a.val) (val a.second)).trans (by nlinarith))
  rw [one_mul,one_mul,productMixed b a.smooth,m,zero_mul,zero_add,eq,← add_assoc]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (cost r a.first) (cost l a.second))) a.mixed)

end SpatialBarrier.Correction

end

/-! ### SumJet -/

section

open Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x v w : E} {s C K : ℝ} {J : Type*}

theorem constantJet (k : ℝ) :
    JetBound (fun _ : E => k) x v w s |s*k| := by
  refine ⟨Eventually.of_forall (fun _ => contDiffAt_const),le_rfl,?_,?_,?_⟩ <;>
    simp <;> positivity

theorem JetBound.minus (a : JetBound f x v w s C) (b : JetBound g x v w s K)
    (p : |s| ≤ 1) : JetBound (fun y => f y-g y) x v w s (C+4*K) := by
  have h := a.plus ((constantJet (-1)).coefficient b p)
  simpa [sub_eq_add_neg] using h

theorem sumJet (A : Finset J) (F : J → E → ℝ) (B : J → ℝ)
    (p : ∀ i ∈ A, JetBound (F i) x v w s (B i)) :
    JetBound (fun y => ∑ i ∈ A, F i y) x v w s (∑ i ∈ A, B i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (constantJet (x := x) (v := v) (w := w) (s := s) 0)
  | @insert i A a ih =>
    simp only [Finset.sum_insert a]
    exact (p i (Finset.mem_insert_self i A)).plus
      (ih (fun j h => p j (Finset.mem_insert_of_mem h)))

structure LogInput (f : E → ℝ) (x v w : E) (s C : ℝ) : Prop where
  sm : SmoothNear f x
  p : 0 < f x
  u : f x ≤ 1
  floor : s ≤ √(f x)
  left : |fderiv ℝ f x v| ≤ C*√(f x)
  right : |fderiv ℝ f x w| ≤ C*√(f x)
  second : fderiv ℝ (fderiv ℝ f) x v w = 0

noncomputable def logCost (C : ℝ) := 2+C+C*C

theorem LogInput.bound (p : LogInput f x v w s C) (sp : 0 ≤ s) (cp : 0 ≤ C) :
    JetBound (fun y => log (f y)) x v w s (logCost C) :=
  logJet p.sm p.p p.u sp p.floor cp p.left p.right (by rw [p.second,abs_zero]; exact cp)

variable [Fintype J] {X W : E → J → ℝ} {b σ : E → ℝ}

noncomputable def scoreCostJet (m : ℕ) (C K : ℝ) :=
  logCost C+4*(m*(4*(C*logCost C)))+4*(4*(|K| *logCost C))

theorem scoreJet (p : LogInput b x v w s C) (d : LogInput σ x v w s C)
    (h : ∀ j, LogInput (fun y => X y j+b y) x v w s C)
    (a : ∀ j, JetBound (fun y => W y j) x v w 1 C)
    (sp : 0 ≤ s) (su : |s| ≤ 1) (cp : 0 ≤ C) (K : ℝ) :
    JetBound (fun y => score (X y) (W y) (K*(-log (σ y))) (b y))
      x v w s (scoreCostJet (Fintype.card J) C K) := by
  have t := sumJet Finset.univ (fun j y => W y j*log (X y j+b y)) (fun _ => 4*(C*logCost C))
    (fun j _ => (a j).coefficient ((h j).bound sp cp) su)
  have z := ((p.bound sp cp).minus t su).minus
    ((constantJet (-K)).coefficient (d.bound sp cp) su) su
  simpa [score,scoreCostJet] using z

end SpatialBarrier.Correction

end

/-! ### PotentialJet -/

section

open Filter Real
namespace SpatialBarrier.Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J G : Type*} [Fintype J] [Fintype G] {x v w : E} {C K R : ℝ}
    {X : E → G → ℝ} {W : E → J → G → ℝ} {N : E → J → J → ℝ}
    {b : E → J → ℝ} {σ : E → ℝ}

noncomputable def jetCost (m n : ℕ) (C K R : ℝ) :=
  let A := scoreCostJet m C K
  let B := n*(4*(C*(A+R*A*A)))
  n*(C*B+C*B+B)

theorem potentialJet (K : ℝ) (cp : 0 ≤ C) (smooth : ∀ z, |deriv smoothTransition z| ≤ R)
    (p : ∀ i, LogInput (fun y => b y i) x v w (√(b x i)) C)
    (d : ∀ i, LogInput σ x v w (√(b x i)) C)
    (h : ∀ i g, LogInput (fun y => X y g+b y i) x v w (√(b x i)) C)
    (a : ∀ j g, JetBound (fun y => W y j g) x v w 1 C)
    (n : ∀ j i, JetBound (fun y => N y j i) x v w 1 C) :
    JetBound (fun y => potential (N y) (X y) (W y) (K*(-log (σ y))) (b y)) x v w 1
      (jetCost (Fintype.card G) (Fintype.card J) C K R) := by
  let A := scoreCostJet (Fintype.card G) C K
  let B := (Fintype.card J : ℝ)*(4*(C*(A+R*A*A)))
  let P := fun i y => price (N y) (X y) (W y) (K*(-log (σ y))) i (b y i)
  have paid (i : J) (_ : i ∈ Finset.univ) :
      JetBound (fun y => b y i * P i y) x v w 1 (C*B+C*B+B) := by
    have u := sqrt_le_sqrt (p i).u
    rw [sqrt_one] at u
    have s : |√(b x i)| ≤ 1 := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact u
    have g (j : J) (_ : j ∈ Finset.univ) :=
      (n j i).coefficient ((scoreJet (W := fun y => W y j) (p i) (d i) (h i) (a j)
        (sqrt_nonneg _) s cp K).ramp smooth) s
    have l : JetBound (P i) x v w (√(b x i)) B := by
      unfold P price fee B A
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        sumJet Finset.univ _ _ g
    have e : b x i = √(b x i)*√(b x i) := (mul_self_sqrt (p i).p.le).symm
    exact l.affinePay (f := fun y => b y i) (p i).sm (sqrt_nonneg _) u e cp
      (p i).left (p i).right (p i).second
  unfold potential
  simpa only [jetCost,P,B,A,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    sumJet Finset.univ _ _ paid

end SpatialBarrier.Correction

end

/-! ### PartialInput -/

section

open Filter Real
namespace SpatialBarrier.Correction

variable {S : Type*} [Fintype S] {x v w : S → ℝ} {U B : Finset S} {j : S} {C : ℝ}

noncomputable def partialTotal (B : Finset S) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ B, ContinuousLinearMap.proj i

omit [Fintype S] in
theorem partialEq (B : Finset S) (y : S → ℝ) : partialTotal B y = ∑ i ∈ B, y i := by
  simp [partialTotal,sum_apply]

theorem partialSlope (cp : 0 ≤ C) (p : ∀ i ∈ B, 0 < x i)
    (m : ∀ i ∈ B, |v i| ≤ C*√(x i)) :
    |partialTotal B v| ≤ (Fintype.card S : ℝ)*C*√(partialTotal B x) := by
  rw [partialEq,partialEq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (i) (b : i ∈ B) := (m i b).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (Finset.single_le_sum (f := x) (fun k a => (p k a).le) b)) cp)
  have k := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at k
  exact k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_univ _)) cp) (sqrt_nonneg _))

theorem partialInput (cp : 0 ≤ C) (p : ∀ i ∈ U, 0 < x i)
    (u : ∑ i ∈ U, x i ≤ 1) (l : ∀ i ∈ U, |v i| ≤ C*√(x i))
    (r : ∀ i ∈ U, |w i| ≤ C*√(x i)) (sub : B ⊆ U) (mem : j ∈ B) :
    LogInput (fun y => ∑ i ∈ B, y i) x v w (√(x j)) (Fintype.card S*C) := by
  have q (i) (h : i ∈ B) := p i (sub h)
  have b : x j ≤ partialTotal B x := by
    rw [partialEq]
    exact Finset.single_le_sum (fun i h => (q i h).le) mem
  have t : partialTotal B x ≤ 1 := by
    rw [partialEq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i h _ => (p i h).le)).trans u
  have d : fderiv ℝ (partialTotal B) = fun _ => partialTotal B :=
    funext fun _ => (partialTotal B).hasFDerivAt.fderiv
  rw [show (fun y : S → ℝ => ∑ i ∈ B, y i) = partialTotal B from
    funext fun y => (partialEq B y).symm]
  refine ⟨Eventually.of_forall (fun _ => (partialTotal B).contDiff.contDiffAt),
    (q j mem).trans_le b,t,sqrt_le_sqrt b,?_,?_,?_⟩
  · rw [d]
    exact partialSlope cp q (fun i h => l i (sub h))
  · rw [d]
    exact partialSlope cp q (fun i h => r i (sub h))
  rw [d]
  simp

theorem groupInput (cp : 0 ≤ C) (p : ∀ i ∈ U, 0 < x i)
    (u : ∑ i ∈ U, x i ≤ 1) (l : ∀ i ∈ U, |v i| ≤ C*√(x i))
    (r : ∀ i ∈ U, |w i| ≤ C*√(x i)) (sub : B ⊆ U) (mem : j ∈ U) (out : j ∉ B) :
    LogInput (fun y => (∑ i ∈ B, y i)+y j) x v w (√(x j)) (Fintype.card S*C) := by
  classical
  have h := partialInput cp p u l r (Finset.insert_subset mem sub) (Finset.mem_insert_self j B)
  simpa only [Finset.sum_insert out,add_comm] using h

end SpatialBarrier.Correction

end

/-! ### PhysicalJet -/

section

open Real Filter
namespace SpatialBarrier.Correction

variable {S J G : Type*} [Fintype S] [Fintype J] [Fintype G]
    {x v w : S → ℝ} {U : Finset S} {B : G → Finset S} {o : J → S}
    {C K R : ℝ} {W : (S → ℝ) → J → G → ℝ} {N : (S → ℝ) → J → J → ℝ}

noncomputable def physical (N : (S → ℝ) → J → J → ℝ) (W : (S → ℝ) → J → G → ℝ)
    (K : ℝ) (U : Finset S) (B : G → Finset S) (o : J → S) (y : S → ℝ) :=
  potential (N y) (fun g => ∑ i ∈ B g, y i) (W y) (K*(-log (∑ i ∈ U, y i))) (fun i => y (o i))

theorem physicalJet (K : ℝ) (smooth : ∀ z, |deriv smoothTransition z| ≤ R)
    (cp : 0 ≤ C) (p : ∀ i ∈ U, 0 < x i)
    (u : ∑ i ∈ U, x i ≤ 1) (l : ∀ i ∈ U, |v i| ≤ C*√(x i))
    (r : ∀ i ∈ U, |w i| ≤ C*√(x i)) (sub : ∀ g, B g ⊆ U) (mem : ∀ i, o i ∈ U)
    (out : ∀ i g, o i ∉ B g)
    (a : ∀ j g, JetBound (fun y => W y j g) x v w 1 (Fintype.card S*C))
    (n : ∀ j i, JetBound (fun y => N y j i) x v w 1 (Fintype.card S*C)) :
    JetBound (physical N W K U B o) x v w 1
      (jetCost (Fintype.card G) (Fintype.card J) (Fintype.card S*C) K R) := by
  classical
  refine potentialJet (b := fun y i => y (o i)) (σ := fun y => ∑ i ∈ U, y i)
    (X := fun y g => ∑ i ∈ B g, y i) K (by positivity) smooth ?_ ?_ ?_ a n
  · intro i
    simpa using partialInput cp p u l r (Finset.singleton_subset_iff.mpr (mem i))
      (Finset.mem_singleton_self (o i))
  · exact fun i => partialInput cp p u l r (Finset.Subset.refl _) (mem i)
  exact fun i g => groupInput cp p u l r (sub g) (mem i) (out i g)

theorem rescaleMixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y a b : E} {t M : ℝ}
    (h : JetBound f y a b 1 M) :
    -(M*t^2) ≤ fderiv ℝ (fderiv ℝ f) y (t • a) (t • b) ∧
    fderiv ℝ (fderiv ℝ f) y (t • a) (t • b) ≤ M*t^2 := by
  have z := h.mixed
  simp only [one_mul] at z
  simp only [map_smul,smul_apply,smul_eq_mul]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp z).1 (sq_nonneg t),
    mul_le_mul_of_nonneg_left (abs_le.mp z).2 (sq_nonneg t)]

end SpatialBarrier.Correction

end

/-! ### CompactJet -/

section

open Filter Real
open scoped ContDiff
namespace SpatialBarrier.Correction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {U : Set E} {x v w : E} {C D R : ℝ}

theorem JetBound.enlarge {s : ℝ} (h : JetBound f x v w s C) (a : C ≤ D) :
    JetBound f x v w s D :=
  ⟨h.smooth,h.val.trans a,h.first.trans a,h.second.trans a,h.mixed.trans a⟩

theorem compactJet (b : IsCompact U) (a : ∀ y ∈ U, SmoothNear f y) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ∀ l r : E, ‖l‖ ≤ R → ‖r‖ ≤ R → JetBound f y l r 1 M := by
  have g (y) (h : y ∈ U) : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
    (a y h).self_of_nhds.fderiv_right (by decide)
  obtain ⟨A,k⟩ := b.exists_bound_of_continuousOn (f := f) (fun y h =>
    (a y h).diff.continuousAt.continuousWithinAt)
  obtain ⟨B,m⟩ := b.exists_bound_of_continuousOn (f := fderiv ℝ f) (fun y h =>
    (g y h).continuousAt.continuousWithinAt)
  obtain ⟨H,t⟩ := b.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) (fun y h =>
    ((g y h).continuousAt_fderiv (by decide)).continuousWithinAt)
  refine ⟨|A|+|B| *|R|+|H| *|R| *|R|,by positivity,?_⟩
  intro y h l r lp rp
  have e (z : E) (zp : ‖z‖ ≤ R) : |fderiv ℝ f y z| ≤ |B| *|R| := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f y).le_opNorm _).trans (mul_le_mul
      ((m y h).trans (le_abs_self _)) (zp.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
  have u : |fderiv ℝ (fderiv ℝ f) y l r| ≤ |H| *|R| *|R| := by
    rw [← Real.norm_eq_abs]
    let T := fderiv ℝ (fderiv ℝ f) y
    exact ((T l).le_opNorm r).trans (mul_le_mul ((T.le_opNorm l).trans
      (mul_le_mul ((t y h).trans (le_abs_self _)) (lp.trans (le_abs_self _))
        (norm_nonneg _) (abs_nonneg _))) (rp.trans (le_abs_self _)) (norm_nonneg _) (by positivity))
  have d := (k y h).trans (le_abs_self _)
  rw [Real.norm_eq_abs] at d
  have l1 : 0 ≤ |B| *|R| := by positivity
  have l2 : 0 ≤ |H| *|R| *|R| := by positivity
  refine ⟨a y h,?_,?_,?_,?_⟩ <;> simp only [one_mul] <;>
    linarith only [d,l1,l2,e l lp,e r rp,u,abs_nonneg A]

theorem familyJet {J : Type*} [Fintype J] (b : IsCompact U) (F : J → E → ℝ)
    (a : ∀ j, ∀ y ∈ U, SmoothNear (F j) y) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ∀ l r : E, ‖l‖ ≤ R → ‖r‖ ≤ R →
      ∀ j, JetBound (F j) y l r 1 M := by
  choose c p h using fun j => compactJet b (a j) R
  exact ⟨∑ i, c i,Finset.sum_nonneg fun j _ => p j,fun y hy l r g q j =>
    (h j y hy l r g q).enlarge (Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ j))⟩

end SpatialBarrier.Correction

end

/-! ### UniformJet -/

section

open Real Filter
namespace SpatialBarrier.Correction

variable {S J G : Type*} [Fintype S] [Fintype J] [Fintype G]
    {U : Finset S} {B : G → Finset S} {o : J → S}
    {W : (S → ℝ) → J → G → ℝ} {N : (S → ℝ) → J → J → ℝ}
    {χ : (S → ℝ) → ℝ} {F : Set (S → ℝ)}

noncomputable def localCorrection (χ : (S → ℝ) → ℝ) (N : (S → ℝ) → J → J → ℝ)
    (W : (S → ℝ) → J → G → ℝ) (K : ℝ) (U : Finset S) (B : G → Finset S) (o : J → S)
    (x : S → ℝ) := χ x*physical N W K U B o x

theorem uniformJet (K R : ℝ) (rp : 0 ≤ R) (c : IsCompact F)
    (n : ∀ j i, ∀ x ∈ F, SmoothNear (fun y => N y j i) x)
    (a : ∀ j g, ∀ x ∈ F, SmoothNear (fun y => W y j g) x)
    (h : ∀ x ∈ F, SmoothNear χ x)
    (sub : ∀ g, B g ⊆ U) (mem : ∀ i, o i ∈ U) (out : ∀ i g, o i ∉ B g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ F, (∀ i ∈ U, 0 < x i) → (∑ i ∈ U, x i) ≤ 1 →
      ∀ v w : S → ℝ, ‖v‖ ≤ R → ‖w‖ ≤ R → (∀ i ∈ U, |v i| ≤ R*√(x i)) →
      (∀ i ∈ U, |w i| ≤ R*√(x i)) →
      JetBound (localCorrection χ N W K U B o) x v w 1 M := by
  obtain ⟨P,pp,b⟩ := familyJet c (fun i : J × J => fun y => N y i.1 i.2)
    (fun i => n i.1 i.2) R
  obtain ⟨Q,qp,e⟩ := familyJet c (fun i : J × G => fun y => W y i.1 i.2)
    (fun i => a i.1 i.2) R
  obtain ⟨H,hp,k⟩ := compactJet c h R
  obtain ⟨L,lp,t⟩ := transitionBound
  let C := R+P+Q
  have cp : 0 ≤ C := by unfold C; positivity
  let Z := jetCost (Fintype.card G) (Fintype.card J) (Fintype.card S*C) K L
  refine ⟨|4*(H*Z)|,abs_nonneg _,?_⟩
  intro x hx p u v w l r vl wr
  have cs (j : J) : C ≤ (Fintype.card S : ℝ)*C := by
    have : Nonempty S := ⟨o j⟩
    exact le_mul_of_one_le_left cp (by exact_mod_cast (show 1 ≤ Fintype.card S from Fintype.card_pos))
  have m := physicalJet (W := W) (N := N) K t cp p u
    (fun i z => (vl i z).trans (mul_le_mul_of_nonneg_right
      (show R ≤ C by unfold C; linarith) (sqrt_nonneg _)))
    (fun i z => (wr i z).trans (mul_le_mul_of_nonneg_right
      (show R ≤ C by unfold C; linarith) (sqrt_nonneg _))) sub mem out
    (fun j g => (e x hx v w l r (j,g)).enlarge ((show Q ≤ C by unfold C; linarith).trans (cs j)))
    (fun j i => (b x hx v w l r (j,i)).enlarge ((show P ≤ C by unfold C; linarith).trans (cs j)))
  exact ((k x hx v w l r).coefficient m (by simp)).enlarge (le_abs_self _)

end SpatialBarrier.Correction

end

/-! ### NormalDirections -/

section

open Real
namespace SpatialBarrier.Correction

variable {S : Type*} [Fintype S] {x ξ d : S → ℝ} {L H t : ℝ}

omit [Fintype S] in
/-- The case t = 0 includes vanishing root gradients. -/
theorem divideDirection (tp : 0 ≤ t) (b : ∀ i, |ξ i| ≤ t*√(x i)) :
    ∃ v : S → ℝ, ξ = t • v ∧ ∀ i, |v i| ≤ √(x i) := by
  rcases tp.eq_or_lt with e|e
  · refine ⟨0,?_,fun i => by simp⟩
    subst t
    rw [zero_smul]
    ext i
    simpa using b i
  refine ⟨fun i => ξ i/t,?_,?_⟩
  · ext i
    exact (mul_div_cancel₀ _ e.ne').symm
  intro i
  rw [abs_div,abs_of_pos e,div_le_iff₀ e,mul_comm]
  exact b i

theorem normalDirections (hp : 1 ≤ H) (lp : 1 ≤ L)
    (box : ∀ i, √(x i) ≤ H) (db : ∀ i, |d i| ≤ L)
    (tp : 0 ≤ t) (b : ∀ i, |ξ i| ≤ t*√(x i)) :
    ∃ v w : S → ℝ, ξ = t • v ∧ (fun i => d i*ξ i) = t • w ∧
      ‖v‖ ≤ L*H ∧ ‖w‖ ≤ L*H ∧
      (∀ i, |v i| ≤ L*H*√(x i)) ∧ ∀ i, |w i| ≤ L*H*√(x i) := by
  have lo : 0 ≤ L := zero_le_one.trans lp
  have ho : 0 ≤ H := zero_le_one.trans hp
  obtain ⟨v,eq,p⟩ := divideDirection tp b
  have z := le_mul_of_one_le_right lo hp
  have r (i) : |d i*v i| ≤ L*√(x i) := by
    rw [abs_mul]
    exact mul_le_mul (db i) (p i) (abs_nonneg _) lo
  refine ⟨v,fun i => d i*v i,eq,?_,?_,?_,?_,?_⟩
  · ext i
    rw [eq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  · exact (pi_norm_le_iff_of_nonneg (mul_nonneg lo ho)).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact ((p i).trans (box i)).trans (le_mul_of_one_le_left ho lp)
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg lo ho)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (r i).trans (mul_le_mul_of_nonneg_left (box i) lo)
  · exact fun i => (p i).trans (le_mul_of_one_le_left (sqrt_nonneg _) (lp.trans z))
  exact fun i => (r i).trans (mul_le_mul_of_nonneg_right z (sqrt_nonneg _))

theorem energySize (p : S → ℝ) (b : ∀ i, |ξ i| ≤ 2*√(x i)*|p i|) :
    ∀ i, |ξ i| ≤ (2*√(∑ j, (p j)^2))*√(x i) := by
  intro i
  have z := sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (p j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  rw [sqrt_sq_eq_abs] at z
  rw [mul_right_comm]
  exact (b i).trans (mul_le_mul_of_nonneg_left z (by positivity))

variable {J G : Type*} [Fintype J] [Fintype G]
    {U : Finset S} {B : G → Finset S} {o : J → S}
    {W : (S → ℝ) → J → G → ℝ} {N : (S → ℝ) → J → J → ℝ}
    {χ : (S → ℝ) → ℝ} {F : Set (S → ℝ)}

theorem correctionFifteen (K : ℝ) (d : S → ℝ) (c : IsCompact F)
    (n : ∀ j i, ∀ x ∈ F, SmoothNear (fun y => N y j i) x)
    (a : ∀ j g, ∀ x ∈ F, SmoothNear (fun y => W y j g) x)
    (h : ∀ x ∈ F, SmoothNear χ x)
    (sub : ∀ g, B g ⊆ U) (mem : ∀ i, o i ∈ U) (out : ∀ i g, o i ∉ B g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ F, (∀ i ∈ U, 0 < x i) → (∑ i ∈ U, x i) ≤ 1 →
      ∀ ξ p : S → ℝ, (∀ i, |ξ i| ≤ 2*√(x i)*|p i|) →
      |fderiv ℝ (fderiv ℝ (localCorrection χ N W K U B o)) x ξ (fun i => d i*ξ i)| ≤
        C*(∑ i, (p i)^2) := by
  obtain ⟨A,b⟩ := c.exists_bound_of_continuousOn (f := id) continuousOn_id
  let H := max 1 (√A)
  let L := max 1 ‖d‖
  have hp : 1 ≤ H := le_max_left _ _
  have lp : 1 ≤ L := le_max_left _ _
  have db (i) : |d i| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg d)).mp (le_refl ‖d‖) i).trans (le_max_right _ _)
  obtain ⟨M,mp,f⟩ := uniformJet K (L*H) (mul_nonneg (zero_le_one.trans lp)
    (zero_le_one.trans hp)) c n a h sub mem out
  refine ⟨4*M,by positivity,?_⟩
  intro y hy q u z p e
  have box (i) : √(y i) ≤ H := by
    have l : ‖y i‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp (le_refl ‖y‖) i
    rw [Real.norm_eq_abs] at l
    exact (sqrt_le_sqrt (((le_abs_self _).trans l).trans (b y hy))).trans (le_max_right _ _)
  obtain ⟨v,w,eq,g,vb,wb,vp,wp⟩ := normalDirections hp lp box db (by positivity)
    (energySize p e)
  have k := f y hy q u v w vb wb (fun i _ => vp i) (fun i _ => wp i)
  rw [g,eq]
  have r := abs_le.mpr (rescaleMixed (t := 2*√(∑ i, (p i)^2)) k)
  rw [mul_pow,sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at r
  exact r.trans_eq (by ring)

end SpatialBarrier.Correction

end

/-! ### DonorPath -/

section

open Relation

namespace SpatialBarrier

variable {S : Type*}

/-- If a reachable terminal has no purely unary path from the donor,
one extra factor survives the entire path. No completion of side
branches is needed for the pointwise estimate. -/
theorem donorPath (R U : S → S → Prop) (i j : S) (path : ReflTransGen R i j)
    (K : ℝ) (hk : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : S → ℝ) (σ D : ℝ), (∀ x, 0 ≤ u x) →
      0 ≤ σ → σ ≤ 1 → 0 ≤ D →
      (∀ a b, R a b → u a ≤ K * (u b + D)) →
      (∀ a b, R a b → ¬ U a b → u a ≤ K * (σ * u b + D)) →
      u i ≤ C * (u j + D) ∧
      (¬ ReflTransGen U i j → u i ≤ C * (σ * u j + D)) := by
  induction path with
  | refl =>
    refine ⟨1,one_pos,?_⟩
    intro u σ D _ _ _ d _ _
    exact ⟨by linarith, fun h => False.elim (h .refl)⟩
  | @tail a b _ step ih =>
    obtain ⟨C,cp,h⟩ := ih
    refine ⟨C*(K+1),by positivity,?_⟩
    intro u σ D hu sp s1 dp normal extra
    obtain ⟨first,second⟩ := h u σ D hu sp s1 dp normal extra
    have extend (r : ℝ) (hr : 0 ≤ r) (lower : u i ≤ C * (u a+D))
        (edge : u a ≤ K * (r+D)) : u i ≤ C*(K+1)*(r+D) := by
      apply lower.trans
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left (by linarith) cp.le
    refine ⟨extend _ (hu b) first (normal _ _ step),?_⟩
    intro no
    by_cases e : U a b
    · have up := second (fun p => no (p.tail e))
      refine up.trans ?_
      rw [mul_assoc C]
      refine mul_le_mul_of_nonneg_left ?_ cp.le
      linarith only [mul_le_mul_of_nonneg_left (normal a b step) sp,
        mul_le_mul_of_nonneg_left s1 (mul_nonneg hk dp), mul_nonneg sp (hu b)]
    · exact extend _ (mul_nonneg sp (hu b)) first (extra _ _ step e)

/-- No external unary chain can enter a forward-closed set of
singleton vertices of a weakly reversible projected graph. -/
theorem noUnaryEntry {V : Type*} (E : V → V → Prop)
    (rev : ∀ a b, E a b → ReflTransGen E b a)
    (A : Set V) (closed : ∀ a b, a ∈ A → E a b → b ∈ A)
    (f : S → V) (i j : S) (out : f i ∉ A) (inside : f j ∈ A) :
    ¬ ReflTransGen (fun a b => E (f a) (f b)) i j := by
  have stay (a b : V) (h : ReflTransGen E a b) (ha : a ∈ A) : b ∈ A := by
    induction h with
    | refl => exact ha
    | tail _ e ih => exact closed _ _ ih e
  intro path
  apply out
  clear out
  induction path using ReflTransGen.head_induction_on with
  | refl => exact inside
  | head edge _ ih => exact stay _ _ (rev _ _ edge) ih

end SpatialBarrier

end

/-! ### ProjectedBalance -/

section

open Relation

namespace SpatialBarrier

variable {I V W : Type*} [Fintype I]

def projectedArrow (s t : I → V) (p : V → W) (x y : W) : Prop :=
  ∃ i, p (s i) = x ∧ p (t i) = y

/-- Balance against arbitrary functions follows from vertex balance
without assuming the ambient set of complexes is finite. -/
theorem balanceTest [DecidableEq V] (s t : I → V) (w : I → ℝ)
    (h : ∀ v, (∑ i, if s i = v then w i else 0) =
      ∑ i, if t i = v then w i else 0) (f : V → ℝ) :
    ∑ i, w i * f (s i) = ∑ i, w i * f (t i) := by
  let A := Finset.univ.image s ∪ Finset.univ.image t
  have eq (a : I → V) (mem : ∀ i, a i ∈ A) :
      (∑ i, w i * f (a i)) =
        ∑ v ∈ A, (∑ i, if a i = v then w i else 0) * f v := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul, mem i]
  rw [eq s (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ i))),
    eq t (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))]
  simp_rw [h]

/-- Projecting and coalescing complexes preserves weak reversibility. -/
theorem projectedReturn (s t : I → V) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (bal : ∀ f : V → ℝ, ∑ i, w i * f (s i) = ∑ i, w i * f (t i))
    (p : V → W) (x y : W) (e : projectedArrow s t p x y) :
    ReflTransGen (projectedArrow s t p) y x := by
  classical
  let R := ReflTransGen (projectedArrow s t p) y
  let f := fun v => if R (p v) then (1 : ℝ) else 0
  by_contra no
  refine (ne_of_lt ?_) (bal f)
  obtain ⟨i,hs,ht⟩ := e
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,?_⟩
  · intro k _
    refine mul_le_mul_of_nonneg_left ?_ (hw k).le
    by_cases r : R (p (s k))
    · have a : R (p (t k)) := r.tail ⟨k,rfl,rfl⟩
      simp [f, r, a]
    · unfold f
      rw [ite_eq_right r]
      split <;> norm_num
  · have ry : R y := .refl
    have rx : ¬ R x := no
    simpa [f, hs, ht, ry, rx] using hw i

end SpatialBarrier

end

/-! ### Network -/

section

open Real

namespace SpatialBarrier

/-- The reaction index allows parallel arrows and self-arrows. -/
structure Network (S I : Type*) where
  src : I → S → ℕ
  dst : I → S → ℕ
  k : I → ℝ
  positive : ∀ e, 0 < k e

namespace Network

variable {S I : Type*} [Fintype S] [Fintype I]

noncomputable def monomial (u : S → ℝ) (a : S → ℕ) := ∏ i, u i ^ a i

variable (N : Network S I)

noncomputable def flux (u : S → ℝ) (e : I) := N.k e * monomial u (N.src e)

noncomputable def field (u : S → ℝ) (i : S) :=
  ∑ e, N.flux u e * ((N.dst e i : ℝ) - (N.src e i : ℝ))

def Balanced (q : S → ℝ) : Prop :=
  (∀ i, 0 < q i) ∧ ∀ f : (S → ℕ) → ℝ,
    ∑ e, N.flux q e * f (N.src e) = ∑ e, N.flux q e * f (N.dst e)

def Invariant (w : S → ℝ) : Prop :=
  ∀ e, ∑ i, w i * ((N.dst e i : ℝ) - (N.src e i : ℝ)) = 0

def SameClass (u q : S → ℝ) : Prop :=
  ∀ w, N.Invariant w → ∑ i, w i * (u i - q i) = 0

def Conservative : Prop := ∃ w, (∀ i, 0 < w i) ∧ N.Invariant w

def EdgeEqual (u q : S → ℝ) : Prop :=
  ∀ e, monomial (u/q) (N.src e) = monomial (u/q) (N.dst e)

/-- This real-valued formula for the entropy dissipation is used on
strictly positive samples only. -/
noncomputable def dissipation (u q : S → ℝ) :=
  ∑ e, N.flux q e * directedCost (monomial (u/q) (N.src e)) (monomial (u/q) (N.dst e))

theorem monomialPos {u : S → ℝ} (hu : ∀ i, 0 < u i) (a : S → ℕ) :
    0 < monomial u a := Finset.prod_pos fun i _ => pow_pos (hu i) _

omit [Fintype I] in
theorem fluxPos {u : S → ℝ} (hu : ∀ i, 0 < u i) (e : I) :
    0 < N.flux u e := mul_pos (N.positive e) (monomialPos hu _)

omit [Fintype I] in
theorem fluxScale (u q : S → ℝ) (hq : ∀ i, 0 < q i) (e : I) :
    N.flux q e * monomial (u/q) (N.src e) = N.flux u e := by
  unfold flux monomial
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.div_apply, ← mul_pow, mul_div_cancel₀ _ (hq i).ne']

theorem continuousField : Continuous N.field := by
  unfold field flux monomial
  fun_prop

theorem invariantField (w : S → ℝ) (hw : N.Invariant w) (u : S → ℝ) :
    ∑ i, w i * N.field u i = 0 := by
  unfold field
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp_rw [mul_left_comm (w _) (N.flux u e), ← Finset.mul_sum, hw e, mul_zero]

theorem balancedZero {q : S → ℝ} (h : N.Balanced q) : N.field q = 0 := by
  ext i
  unfold field
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (h.2 (fun a => (a i : ℝ))).symm

theorem driftSquare {u q : S → ℝ} (hq : N.Balanced q) (hu : ∀ i, 0 < u i)
    (i : S) (M : ℝ) (ms : ∀ e, monomial (u/q) (N.src e) ≤ M)
    (mt : ∀ e, monomial (u/q) (N.dst e) ≤ M) :
    (N.field u i)^2 ≤ (∑ e, N.flux q e * (N.dst e i : ℝ)^2) * (4*M*N.dissipation u q) := by
  have p (j : S) : 0 < (u/q) j := div_pos (hu j) (hq.1 j)
  have b := linkageError N.src N.dst (N.flux q) (fun e => (N.fluxPos hq.1 e).le)
    hq.2 (monomial (u/q)) (fun a => (a i : ℝ)) M
    (fun _ => monomialPos p _) (fun _ => monomialPos p _) ms mt
  simpa only [N.fluxScale u q hq.1, field, dissipation] using b

end Network
end SpatialBarrier

end

/-! ### ArrowCarry -/

section

open Real
namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] {q u M : S → ℝ}

theorem stripFactor (hu : ∀ i, 0 < u i) (ub : u ≤ M) (a : S → ℕ) (i : S) (hi : 0 < a i) :
    monomial u a ≤ monomial M a / M i * u i := by
  classical
  have p (j) := (hu j).trans_le (ub j)
  have eq (v : S → ℝ) : monomial v a =
      ((∏ j ∈ Finset.univ.erase i, v j ^ a j)*v i^(a i-1))*v i := by
    unfold monomial
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hi,
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [eq u,eq M,mul_div_cancel_right₀ _ (p i).ne']
  apply mul_le_mul_of_nonneg_right _ (hu i).le
  refine mul_le_mul (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hu j).le _)
    (fun j _ => pow_le_pow_left₀ (hu j).le (ub j) _))
    (pow_le_pow_left₀ (hu i).le (ub i) _) (pow_nonneg (hu i).le _)
    (Finset.prod_nonneg fun j _ => pow_nonneg (p j).le _)

variable (N : Network S I)

theorem edgeDissipation (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i) (e : I) :
    N.flux q e * directedCost (monomial (u/q) (N.src e)) (monomial (u/q) (N.dst e))
      ≤ N.dissipation u q := by
  have p (a : S → ℕ) := monomialPos (u := u/q) (fun i => div_pos (hu i) (hq i)) a
  exact Finset.single_le_sum (f := fun j => N.flux q j *
    directedCost (monomial (u/q) (N.src j)) (monomial (u/q) (N.dst j)))
    (fun j _ => mul_nonneg (N.fluxPos hq j).le
      ((sq_nonneg _).trans (rootEntropy (p _) (p _)))) (Finset.mem_univ e)

theorem entropyPositive (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i) :
    0 ≤ N.dissipation u q := by
  have p (a : S → ℕ) := monomialPos (u := u/q) (fun i => div_pos (hu i) (hq i)) a
  exact Finset.sum_nonneg fun j _ => mul_nonneg (N.fluxPos hq j).le
    ((sq_nonneg _).trans (rootEntropy (p _) (p _)))

theorem arrowCarry (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i) (e : I) :
    N.flux u e ≤ 2*N.dissipation u q + 2*N.flux q e*monomial (u/q) (N.dst e) := by
  have a (x y : ℝ) (xp : 0 < x) (yp : 0 < y) : x ≤ 2*directedCost x y+2*y := by
    nlinarith only [rootEntropy xp yp,sq_sqrt xp.le,sq_sqrt yp.le,sq_nonneg (√x-2*√y)]
  have p (f : S → ℕ) := monomialPos (u := u/q) (fun i => div_pos (hu i) (hq i)) f
  rw [← N.fluxScale u q hq e]
  linarith only [N.edgeDissipation hq hu e,mul_le_mul_of_nonneg_left
    (a _ _ (p (N.src e)) (p (N.dst e))) (N.fluxPos hq e).le]

end SpatialBarrier.Network

end

/-! ### ProductTest -/

section

open MeasureTheory Set Filter

namespace SpatialBarrier

/-- Values and velocities of a scalar renormalized spatial test.
The measured function is allowed a time-null exceptional set. -/
structure SlotLaw (a b : ℝ) (F D : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable D volume a b
  trace : F b = F a + ∫ t in a..b, D t
  weak : ∀ᵐ t, t ∈ uIcc a b → F t = F a + ∫ s in a..t, D s

variable {ι : Type*} [DecidableEq ι]

noncomputable def tensorRate (S : Finset ι) (F D : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, (∏ j ∈ S.erase i, F j t) * D i t

private theorem acProduct (S : Finset ι) (F : ι → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i ∈ S, AbsolutelyContinuousOnInterval (F i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∏ i ∈ S, F i t) a b := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).fun_mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A finite tensor test has no mixed time term, even for raw measurable
representatives of the spatial averages. -/
theorem tensorTest (S : Finset ι) (F D : ι → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i ∈ S, SlotLaw a b (F i) (D i)) :
    (∫ t in a..b, tensorRate S F D t) =
      (∏ i ∈ S, F i b) - ∏ i ∈ S, F i a := by
  let G (i : ι) (t : ℝ) := F i a + ∫ s in a..t, D i s
  have ac (i : ι) (hi : i ∈ S) : AbsolutelyContinuousOnInterval (G i) a b :=
    (LipschitzWith.const (F i a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((h i hi).integrable.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  have diff (i : ι) (hi : i ∈ S) : ∀ᵐ t, t ∈ uIcc a b →
      HasDerivAt (G i) (D i t) t ∧ F i t = G i t := by
    filter_upwards [(h i hi).integrable.ae_hasDerivAt_integral, (h i hi).weak] with t ht he ht'
    exact ⟨(ht ht' a (by simp)).const_add _, he ht'⟩
  have endEq : (∏ i ∈ S, F i b) = ∏ i ∈ S, G i b :=
    Finset.prod_congr rfl fun i hi => (h i hi).trace
  have startEq : (∏ i ∈ S, F i a) = ∏ i ∈ S, G i a := by simp [G]
  rw [endEq, startEq, ← (acProduct S G ac).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(eventually_all_finset S).2 diff] with t ht ht'
  have mem : t ∈ uIcc a b := by grind [uIcc, uIoc]
  have hd : ∀ i ∈ S, HasDerivAt (G i) (D i t) t := fun i hi => (ht i hi mem).1
  rw [(HasDerivAt.fun_finsetProd hd).deriv]
  unfold tensorRate
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  exact congrArg (· * D i t) (Finset.prod_congr rfl fun j hj =>
    (ht j (Finset.mem_of_mem_erase hj) mem).2)

/-- A superposition over the centers of a tensor mollifier. The cutoff
kernel is a signed weight. Null time sets may depend on the center. -/
theorem integratedTensor {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (S : Finset ι) (F D : Y → ι → ℝ → ℝ) (K : Y → ℝ) {a b : ℝ}
    (h : ∀ᵐ y ∂ν, ∀ i ∈ S, SlotLaw a b (F y i) (D y i))
    (ha : Integrable (fun y => K y * ∏ i ∈ S, F y i a) ν)
    (hb : Integrable (fun y => K y * ∏ i ∈ S, F y i b) ν)
    (hi : Integrable (Function.uncurry fun t y => K y * tensorRate S (F y) (D y) t)
      ((volume.restrict (uIoc a b)).prod ν)) :
    (∫ t in a..b, ∫ y, K y * tensorRate S (F y) (D y) t ∂ν) =
      (∫ y, K y * ∏ i ∈ S, F y i b ∂ν) - ∫ y, K y * ∏ i ∈ S, F y i a ∂ν := by
  rw [intervalIntegral_integral_swap hi, ← integral_sub hb ha]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  simp only [intervalIntegral.integral_const_mul, tensorTest S (F y) (D y) hy,
    mul_sub]

omit [DecidableEq ι] in
/-- Convert the one-slot primitive identity to simultaneous endpoint
laws. The exceptional set can vary with the center and with the slot. -/
theorem commonTensorTimes {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (S : Finset ι) (F D : Y → ι → ℝ → ℝ) (initial : Y → ι → ℝ)
    (int : ∀ᵐ y ∂ν, ∀ i ∈ S, ∀ r t : ℝ, 0 ≤ r → 0 ≤ t →
      IntervalIntegrable (D y i) volume r t)
    (meas : ∀ i ∈ S, MeasurableSet {p : Y × ℝ | 0 ≤ p.2 →
      F p.1 i p.2 = initial p.1 i + ∫ r in (0:ℝ)..p.2, D p.1 i r})
    (weak : ∀ᵐ y ∂ν, ∀ i ∈ S, ∀ᵐ t, 0 ≤ t →
      F y i t = initial y i + ∫ r in (0:ℝ)..t, D y i r) :
    ∃ R : Set ℝ, (∀ᵐ t, t ∈ R) ∧ ∀ a ∈ R, ∀ b ∈ R, 0 ≤ a → 0 ≤ b →
      ∀ᵐ y ∂ν, ∀ i ∈ S, SlotLaw a b (F y i) (D y i) := by
  let P (i : ι) (y : Y) (t : ℝ) := 0 ≤ t →
    F y i t = initial y i + ∫ r in (0:ℝ)..t, D y i r
  refine ⟨{t | ∀ i ∈ S, ∀ᵐ y ∂ν, P i y t}, ?_, ?_⟩
  · refine (eventually_all_finset S).2 fun i hi => ?_
    exact (Measure.ae_ae_comm (p := P i) (μ := ν) (ν := volume) (meas i hi)).mp (weak.mono fun _ h => h i hi)
  · intro a ha b hb a0 b0
    filter_upwards [weak, int, (eventually_all_finset S).2 ha,
      (eventually_all_finset S).2 hb] with y hy hyi hya hyb
    intro i hi
    have eq (t : ℝ) (ht : 0 ≤ t) (et : P i y t) :
        F y i t = F y i a + ∫ r in a..t, D y i r := by
      rw [et ht, hya i hi a0, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals (hyi i hi 0 a le_rfl a0)
          (hyi i hi a t a0 ht)]
    refine ⟨hyi i hi a b a0 b0, eq b b0 (hyb i hi), ?_⟩
    filter_upwards [hy i hi] with t et ht
    exact eq t ((le_min a0 b0).trans ht.1) et

end SpatialBarrier

end

/-! ### SpatialTensor -/

section

open MeasureTheory Set Filter

namespace SpatialBarrier

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ]

/-- One factor is differentiated in each summand. -/
noncomputable def spatialRate (f d : ι → Ω → ℝ) (x : ι → Ω) : ℝ :=
  ∑ i, ∏ j, (if j = i then d j else f j) (x j)

/-- Passage from scalar velocities to independent full spatial samples. -/
theorem spatialRate_integral (f d : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hd : ∀ i, Integrable (d i) μ) :
    (∫ x, spatialRate f d x ∂Measure.pi (fun _ : ι => μ)) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, ∫ z, f j z ∂μ) * ∫ z, d i z ∂μ := by
  let g (i j : ι) := if j = i then d j else f j
  have hg (i j : ι) : Integrable (g i j) μ := by
    unfold g
    split
    · exact hd j
    · exact hf j
  change (∫ x : ι → Ω, ∑ i, ∏ j, g i j (x j) ∂Measure.pi (fun _ : ι => μ)) = _
  rw [integral_finsetSum _ (fun i _ => Integrable.fintype_prod (μ := fun _ : ι => μ) (hg i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => μ) (g i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have gi : g i i = d i := ite_eq_left rfl
  rw [gi]
  refine congrArg (· * ∫ z, d i z ∂μ) (Finset.prod_congr rfl fun j hj => ?_)
  rw [show g i j = f j from ite_eq_right (Finset.mem_erase.mp hj).1]

variable {Y : Type*} [MeasurableSpace Y]

noncomputable def slotMean (f : Y → ι → ℝ → Ω → ℝ) (y : Y) (i : ι) (t : ℝ) :=
  ∫ z, f y i t z ∂μ

noncomputable def sampleValue (K : Y → ℝ) (f : Y → ι → ℝ → Ω → ℝ)
    (t : ℝ) (y : Y) (x : ι → Ω) : ℝ := K y * ∏ i, f y i t (x i)

noncomputable def sampleVelocity (K : Y → ℝ) (f d : Y → ι → ℝ → Ω → ℝ)
    (t : ℝ) (y : Y) (x : ι → Ω) : ℝ :=
  K y * spatialRate (fun i => f y i t) (fun i => d y i t) x

/-- Spatial tensorization with a signed mixture of centers. The velocity
in one slot can depend on the entire local state and its gradients. -/
theorem spatialTensorTest (ν : Measure Y) [SigmaFinite ν]
    (f d : Y → ι → ℝ → Ω → ℝ) (K : Y → ℝ) {a b : ℝ}
    (h : ∀ᵐ y ∂ν, ∀ i, SlotLaw a b (slotMean μ f y i) (slotMean μ d y i))
    (hf : ∀ y i t, Integrable (f y i t) μ)
    (hd : ∀ y i t, Integrable (d y i t) μ)
    (ha : Integrable (Function.uncurry (sampleValue K f a))
      (ν.prod (Measure.pi (fun _ : ι => μ))))
    (hb : Integrable (Function.uncurry (sampleValue K f b))
      (ν.prod (Measure.pi (fun _ : ι => μ))))
    (hv : Integrable (fun p : ℝ × Y × (ι → Ω) => sampleVelocity K f d p.1 p.2.1 p.2.2)
      ((volume.restrict (uIoc a b)).prod (ν.prod (Measure.pi (fun _ : ι => μ))))) :
    (∫ t in a..b, ∫ x, ∫ y, sampleVelocity K f d t y x ∂ν ∂Measure.pi (fun _ : ι => μ)) =
      (∫ x, ∫ y, sampleValue K f b y x ∂ν ∂Measure.pi (fun _ : ι => μ)) -
      ∫ x, ∫ y, sampleValue K f a y x ∂ν ∂Measure.pi (fun _ : ι => μ) := by
  let ρ := Measure.pi (fun _ : ι => μ)
  let τ := volume.restrict (uIoc a b)
  have val (t : ℝ) (y : Y) : (∫ x, sampleValue K f t y x ∂ρ) =
      K y * ∏ i, slotMean μ f y i t := by
    unfold sampleValue slotMean
    rw [integral_const_mul, integral_fintype_prod_eq_prod (μ := fun _ : ι => μ)
      (fun i => f y i t)]
  have vel (t : ℝ) (y : Y) : (∫ x, sampleVelocity K f d t y x ∂ρ) =
      K y * tensorRate Finset.univ (slotMean μ f y) (slotMean μ d y) t := by
    unfold sampleVelocity
    rw [integral_const_mul, spatialRate_integral μ _ _
      (fun i => hf y i t) (fun i => hd y i t)]
    rfl
  have hv' : Integrable (fun p : (ℝ × Y) × (ι → Ω) =>
      sampleVelocity K f d p.1.1 p.1.2 p.2) ((τ.prod ν).prod ρ) :=
    ((measurePreserving_prodAssoc τ ν ρ).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hv
  have hta : Integrable (fun y => K y * ∏ i, slotMean μ f y i a) ν :=
    ha.integral_prod_left.congr (Eventually.of_forall (val a))
  have htb : Integrable (fun y => K y * ∏ i, slotMean μ f y i b) ν :=
    hb.integral_prod_left.congr (Eventually.of_forall (val b))
  have hi : Integrable (Function.uncurry fun t y =>
      K y * tensorRate Finset.univ (slotMean μ f y) (slotMean μ d y) t) (τ.prod ν) :=
    hv'.integral_prod_left.congr (Eventually.of_forall fun p => vel p.1 p.2)
  rw [← integral_integral_swap hb, ← integral_integral_swap ha]
  have veq (t : ℝ) : (∫ y, ∫ x, sampleValue K f t y x ∂ρ ∂ν) =
      ∫ y, K y * ∏ i, slotMean μ f y i t ∂ν :=
    integral_congr_ae (Eventually.of_forall (val t))
  rw [veq b, veq a]
  rw [← integratedTensor ν Finset.univ (slotMean μ f) (slotMean μ d) K
    (h.mono fun y hy i _ => hy i) hta htb hi]
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [hv.prod_right_ae] with t ht
  have hh : Integrable (Function.uncurry (sampleVelocity K f d t)) (ν.prod ρ) := ht
  exact (integral_integral_swap hh).symm.trans
    (integral_congr_ae (Eventually.of_forall (vel t)))

end SpatialBarrier

end

/-! ### RenormalizedProduct -/

section

open MeasureTheory Filter Set
open scoped ContDiff

namespace SpatialBarrier

variable {Y : Type*} [MeasurableSpace Y]

/-- Jointly measurable integrands give a measurable set of valid times.
The lower limit is zero, so the other orientation is irrelevant. -/
theorem measurableWeakTrace (F D : Y → ℝ → ℝ) (I : Y → ℝ)
    (hf : Measurable (Function.uncurry F)) (hd : Measurable (Function.uncurry D))
    (hi : Measurable I) :
    MeasurableSet {p : Y × ℝ | 0 ≤ p.2 →
      F p.1 p.2 = I p.1 + ∫ s in (0:ℝ)..p.2, D p.1 s} := by
  let A := {p : (Y × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.2}
  have ha : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  let W := A.indicator (fun p : (Y × ℝ) × ℝ => D p.1.1 p.2)
  have hw : Measurable W :=
    (hd.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator ha
  have hm : Measurable (fun p : Y × ℝ => ∫ s : ℝ, W (p,s)) :=
    hw.stronglyMeasurable.integral_prod_right'.measurable
  have hset := (measurableSet_lt (f := fun p : Y × ℝ => p.2) measurable_snd
    (measurable_const (a := (0:ℝ)))).union
    (measurableSet_eq_fun hf ((hi.comp measurable_fst).add hm))
  convert! hset using 1
  ext p
  change (0 ≤ p.2 → _) ↔ p.2 < 0 ∨ F p.1 p.2 = I p.1 + ∫ s : ℝ, W (p,s)
  by_cases hp : 0 ≤ p.2
  · have hw' : (fun s => W (p,s)) = (Ioc (0:ℝ) p.2).indicator (D p.1) := by
      funext s
      by_cases h : s ∈ Ioc (0:ℝ) p.2
      · exact (indicator_of_mem (show (p,s) ∈ A from h) _).trans (indicator_of_mem h _).symm
      · exact (indicator_of_notMem (show (p,s) ∉ A from h) _).trans
          (indicator_of_notMem h _).symm
    rw [hw', integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hp]
    simp [hp, not_lt.mpr hp]
  · simp [hp, lt_of_not_ge hp]

variable {S K Ω : Type*} [Fintype S] [Fintype K] [MeasurableSpace Ω]

-- The gradient definitions are in Spatial.Gradients.

/-- Only constant spatial tests of compact support in concentration
are used. This is a consequence required of a solution, not a definition
of the entire parabolic problem. -/
structure RenormalizedAverages (μ : Measure Ω) (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (g : ℝ → Ω → K → S → ℝ) : Prop where
  localInt : ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable
      (fun t => ∫ x, localVelocity R d φ (u t x) (g t x) ∂μ) volume a b
  identity : ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ᵐ t, 0 ≤ t → (∫ x, φ (u t x) ∂μ) = (∫ x, φ (u₀ x) ∂μ) +
      ∫ r in (0:ℝ)..t, ∫ x, localVelocity R d φ (u r x) (g r x) ∂μ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Apply the single-test renormalized identity simultaneously to a
measurable family of smooth compact concentration factors. -/
theorem renormalizedProduct (μ : Measure Ω) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (g : ℝ → Ω → K → S → ℝ)
    (sol : RenormalizedAverages μ R d u₀ u g)
    (φ : Y → ι → (S → ℝ) → ℝ)
    (smooth : ∀ y i, ContDiff ℝ ∞ (φ y i)) (supp : ∀ y i, HasCompactSupport (φ y i))
    (mf : ∀ i, Measurable (fun p : (Y × ℝ) × Ω => φ p.1.1 i (u p.1.2 p.2)))
    (mg : ∀ i, Measurable (fun p : (Y × ℝ) × Ω =>
      localVelocity R d (φ p.1.1 i) (u p.1.2 p.2) (g p.1.2 p.2)))
    (mi : ∀ i, Measurable (fun p : Y × Ω => φ p.1 i (u₀ p.2))) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
    let f := fun y i t x => φ y i (u t x)
    let v := fun y i t x => localVelocity R d (φ y i) (u t x) (g t x)
    let ρ := Measure.pi (fun _ : ι => μ)
    ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b →
      ∀ w : Y → ℝ, (∀ y i t, Integrable (f y i t) μ) →
      (∀ y i t, Integrable (v y i t) μ) →
      Integrable (Function.uncurry (sampleValue w f a)) (ν.prod ρ) →
      Integrable (Function.uncurry (sampleValue w f b)) (ν.prod ρ) →
      Integrable (fun p : ℝ × Y × (ι → Ω) => sampleVelocity w f v p.1 p.2.1 p.2.2)
        ((volume.restrict (uIoc a b)).prod (ν.prod ρ)) →
      (∫ t in a..b, ∫ x, ∫ y, sampleVelocity w f v t y x ∂ν ∂ρ) =
        (∫ x, ∫ y, sampleValue w f b y x ∂ν ∂ρ) -
        ∫ x, ∫ y, sampleValue w f a y x ∂ν ∂ρ := by
  let f := fun y i t x => φ y i (u t x)
  let v := fun y i t x => localVelocity R d (φ y i) (u t x) (g t x)
  let I := fun y i => ∫ x, φ y i (u₀ x) ∂μ
  have M (i : ι) (_ : i ∈ Finset.univ) := measurableWeakTrace
    (fun y => slotMean μ f y i) (fun y => slotMean μ v y i) (fun y => I y i)
    ((mf i).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    ((mg i).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    ((mi i).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  obtain ⟨T, hT, laws⟩ := commonTensorTimes ν Finset.univ (slotMean μ f) (slotMean μ v) I
    (Eventually.of_forall fun y i _ => sol.localInt _ (smooth y i) (supp y i)) M
    (Eventually.of_forall fun y i _ => sol.identity _ (smooth y i) (supp y i))
  refine ⟨T, hT, ?_⟩
  intro f₁ v₁ ρ₁ a ha b hb a0 b0 w
  exact spatialTensorTest μ ν f v w
    ((laws a ha b hb a0 b0).mono fun _ h i => h i (Finset.mem_univ _))

end SpatialBarrier

end

/-! ### KernelVelocity -/

section

open MeasureTheory Set Filter

namespace SpatialBarrier

set_option backward.isDefEq.respectTransparency false

variable {Y S K : Type*} [MeasurableSpace Y] [Fintype S] [Fintype K]

/-- Use the topology from the normed group uniformly for operator-valued
integrals, including nested spaces of continuous linear maps. -/
abbrev jetIntegrable {E : Type*} [NormedAddCommGroup E] (f : Y → E) (ν : Measure Y) :=
  Integrable f ν

private theorem jetApply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {ν : Measure Y} {f : Y → A →L[ℝ] B}
    (h : jetIntegrable f ν) (x : A) : jetIntegrable (fun y => f y x) ν :=
  (ContinuousLinearMap.apply ℝ B x).integrable_comp h

/-- Domination is required at a fixed smoothing radius. It need not be
uniform as that radius tends to zero. -/
structure SmoothMixture (ν : Measure Y) (F : Y → (S → ℝ) → ℝ) : Prop where
  smooth : ∀ y, ContDiff ℝ 2 (F y)
  int : ∀ z, Integrable (fun y => F y z) ν
  first : ∀ z, Integrable (fun y => fderiv ℝ (F y) z) ν
  second : ∀ z, jetIntegrable (fun y => (fderiv ℝ (fderiv ℝ (F y)) z :
    (S → ℝ) →L[ℝ] (S → ℝ) →L[ℝ] ℝ)) ν
  bound : ∃ H : Y → ℝ, Integrable H ν ∧ ∀ᵐ y ∂ν, ∀ z,
    ‖fderiv ℝ (F y) z‖ ≤ H y ∧ ‖fderiv ℝ (fderiv ℝ (F y)) z‖ ≤ H y

/-- The local renormalized generator commutes with a smooth signed
mixture. All other spatial slots may be frozen in the weight. -/
theorem velocityIntegral (ν : Measure Y) (F : Y → (S → ℝ) → ℝ)
    (h : SmoothMixture ν F) (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (u : S → ℝ) (g : K → S → ℝ) :
    localVelocity R d (fun z => ∫ y, F y z ∂ν) u g =
      ∫ y, localVelocity R d (F y) u g ∂ν := by
  obtain ⟨H, hi, hh⟩ := h.bound
  have d1 : fderiv ℝ (fun z => ∫ y, F y z ∂ν) =
      fun z => ∫ y, fderiv ℝ (F y) z ∂ν := by
    funext z
    apply HasFDerivAt.fderiv
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => F y x) (F' := fun x y => fderiv ℝ (F y) x)
      (s := univ) univ_mem (Eventually.of_forall fun x => (h.int x).aestronglyMeasurable)
      (h.int z) (h.first z).aestronglyMeasurable
      (hh.mono fun y hy x _ => (hy x).1) hi ?_
    exact Eventually.of_forall fun y x _ =>
      ((h.smooth y).differentiable (by norm_num) x).hasFDerivAt
  have d2 : fderiv ℝ (fun z => ∫ y, fderiv ℝ (F y) z ∂ν) u =
      ∫ y, fderiv ℝ (fderiv ℝ (F y)) u ∂ν := by
    apply HasFDerivAt.fderiv
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => fderiv ℝ (F y) x)
      (F' := fun x y => fderiv ℝ (fderiv ℝ (F y)) x)
      (s := univ) univ_mem (Eventually.of_forall fun x => (h.first x).aestronglyMeasurable)
      (h.first u) (h.second u).aestronglyMeasurable
      (hh.mono fun y hy x _ => (hy x).2) hi ?_
    exact Eventually.of_forall fun y x _ =>
      (((h.smooth y).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  let w (k : K) := fun i => d i * g k i
  have ip : Integrable (fun y => fderiv ℝ (F y) u (R u)) ν :=
    (ContinuousLinearMap.apply ℝ ℝ (R u)).integrable_comp (h.first u)
  have ij (k : K) : jetIntegrable
      (fun y => fderiv ℝ (fderiv ℝ (F y)) u (g k)) ν :=
    jetApply (h.second u) (g k)
  have ik (k : K) (_ : k ∈ Finset.univ) : Integrable
      (fun y => fderiv ℝ (fderiv ℝ (F y)) u (g k) (w k)) ν :=
    jetApply (ij k) (w k)
  unfold localVelocity
  rw [d1, d2, ContinuousLinearMap.integral_apply (h.first u),
    integral_sub ip (integrable_finsetSum _ ik), integral_finsetSum _ ik]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.integral_apply (h.second u), ContinuousLinearMap.integral_apply (ij k)]

theorem localVelocity_smul (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (φ : (S → ℝ) → ℝ) (u : S → ℝ) (g : K → S → ℝ) (a : ℝ) :
    localVelocity R d (a • φ) u g = a * localVelocity R d φ u g := by
  unfold localVelocity
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := φ) a,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ φ) a]
  simp only [Pi.smul_apply, smul_apply,
    smul_eq_mul, mul_sub, Finset.mul_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def frozenFactor (w : Y → ℝ) (φ : Y → ι → (S → ℝ) → ℝ)
    (z : ι → S → ℝ) (i : ι) (y : Y) : (S → ℝ) → ℝ :=
  (w y * ∏ j ∈ Finset.univ.erase i, φ y j (z j)) • φ y i

/-- Identity of the spatial mixture velocity with the sum of the
generators acting on the corresponding slices of the same kernel. -/
theorem kernelSliceRate (ν : Measure Y) (w : Y → ℝ) (φ : Y → ι → (S → ℝ) → ℝ)
    (R : (S → ℝ) → S → ℝ) (d : S → ℝ) (z : ι → S → ℝ) (g : ι → K → S → ℝ)
    (h : ∀ i, SmoothMixture ν (frozenFactor w φ z i))
    (hi : ∀ i, Integrable (fun y => localVelocity R d
      (frozenFactor w φ z i y) (z i) (g i)) ν) :
    (∫ y, w y * ∑ i : ι, ∏ j : ι,
      (if j = i then localVelocity R d (φ y j) (z j) (g j) else φ y j (z j)) ∂ν) =
    ∑ i, localVelocity R d (fun q => ∫ y, frozenFactor w φ z i y q ∂ν) (z i) (g i) := by
  have step (i : ι) := velocityIntegral ν _ (h i) R d (z i) (g i)
  simp_rw [step]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ite_eq_left rfl]
  unfold frozenFactor
  rw [localVelocity_smul, ← mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1

end SpatialBarrier

end

/-! ### SmoothKernel -/

section

open scoped ContDiff
open MeasureTheory Set Filter

namespace SpatialBarrier

variable {ι Y S K : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y]
    [Fintype S] [Fintype K]

noncomputable def mixtureKernel (ν : Measure Y) (w : Y → ℝ)
    (φ : Y → ι → (S → ℝ) → ℝ) (z : ι → S → ℝ) : ℝ :=
  ∫ y, w y * ∏ j, φ y j (z j) ∂ν

noncomputable def slice (Φ : (ι → S → ℝ) → ℝ) (z : ι → S → ℝ) (i : ι)
    (q : S → ℝ) : ℝ := Φ (Function.update z i q)

omit [Fintype S] in
theorem mixtureSlice (ν : Measure Y) (w : Y → ℝ)
    (φ : Y → ι → (S → ℝ) → ℝ) (z : ι → S → ℝ) (i : ι) :
    slice (mixtureKernel ν w φ) z i =
    fun q => ∫ y, frozenFactor w φ z i y q ∂ν := by
  funext q
  unfold slice mixtureKernel
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, ← mul_assoc]
  unfold frozenFactor
  rw [Pi.smul_apply, smul_eq_mul]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

noncomputable def kernelRate (Φ : (ι → S → ℝ) → ℝ) (R : (S → ℝ) → S → ℝ)
    (d : S → ℝ) (z : ι → S → ℝ) (g : ι → K → S → ℝ) : ℝ :=
  ∑ i, localVelocity R d (slice Φ z i) (z i) (g i)


variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- A signed integral of translated test factors gives the actual
kernel and the ordinary one-slot operators applied to its slices. -/
theorem mixtureRate (ν : Measure Y) (w : Y → ℝ)
    (φ : Y → ι → (S → ℝ) → ℝ) (R : (S → ℝ) → S → ℝ)
    (d : S → ℝ) (u : ℝ → Ω → S → ℝ) (g : ℝ → Ω → K → S → ℝ)
    (t : ℝ) (x : ι → Ω)
    (h : ∀ i, SmoothMixture ν (frozenFactor w φ (u t ∘ x) i))
    (hi : ∀ i, Integrable (fun y => localVelocity R d
      (frozenFactor w φ (u t ∘ x) i y) (u t (x i)) (g t (x i))) ν) :
    (∫ y, sampleVelocity w (fun y i r a => φ y i (u r a))
      (fun y i r a => localVelocity R d (φ y i) (u r a) (g r a)) t y x ∂ν) =
      kernelRate (mixtureKernel ν w φ) R d (u t ∘ x) (g t ∘ x) := by
  unfold kernelRate
  simp_rw [mixtureSlice]
  rw [← kernelSliceRate ν w φ R d (u t ∘ x) (g t ∘ x) h hi]
  simp only [sampleVelocity, spatialRate, ite_apply, Function.comp_apply]

/-- Product-chain identity on the smooth kernel itself. Each Hessian
is taken only along variations of a single full spatial sample. -/
theorem smoothKernelProduct (μ : Measure Ω) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (g : ℝ → Ω → K → S → ℝ)
    (sol : RenormalizedAverages μ R d u₀ u g)
    (φ : Y → ι → (S → ℝ) → ℝ)
    (smooth : ∀ y i, ContDiff ℝ ∞ (φ y i)) (supp : ∀ y i, HasCompactSupport (φ y i))
    (mf : ∀ i, Measurable (fun p : (Y × ℝ) × Ω => φ p.1.1 i (u p.1.2 p.2)))
    (mg : ∀ i, Measurable (fun p : (Y × ℝ) × Ω =>
      localVelocity R d (φ p.1.1 i) (u p.1.2 p.2) (g p.1.2 p.2)))
    (mi : ∀ i, Measurable (fun p : Y × Ω => φ p.1 i (u₀ p.2))) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
    let f := fun y i t x => φ y i (u t x)
    let v := fun y i t x => localVelocity R d (φ y i) (u t x) (g t x)
    let ρ := Measure.pi (fun _ : ι => μ)
    ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b →
      ∀ w : Y → ℝ, (∀ y i t, Integrable (f y i t) μ) →
      (∀ y i t, Integrable (v y i t) μ) →
      Integrable (Function.uncurry (sampleValue w f a)) (ν.prod ρ) →
      Integrable (Function.uncurry (sampleValue w f b)) (ν.prod ρ) →
      Integrable (fun p : ℝ × Y × (ι → Ω) => sampleVelocity w f v p.1 p.2.1 p.2.2)
        ((volume.restrict (uIoc a b)).prod (ν.prod ρ)) →
      (∀ z i, SmoothMixture ν (frozenFactor w φ z i)) →
      (∀ (z : ι → S → ℝ) (p : ι → K → S → ℝ) i, Integrable
        (fun y => localVelocity R d (frozenFactor w φ z i y) (z i) (p i)) ν) →
      (∫ t in a..b, ∫ x, kernelRate (mixtureKernel ν w φ) R d (u t ∘ x) (g t ∘ x) ∂ρ) =
        (∫ x, mixtureKernel ν w φ (u b ∘ x) ∂ρ) -
         ∫ x, mixtureKernel ν w φ (u a ∘ x) ∂ρ := by
  obtain ⟨T, ht, law⟩ := renormalizedProduct μ ν R d u₀ u g sol φ smooth supp mf mg mi
  refine ⟨T, ht, ?_⟩
  intro f v ρ a ha b hb a0 b0 w hf hv ea eb ei H I
  have e := law a ha b hb a0 b0 w hf hv ea eb ei
  have step (t : ℝ) (x : ι → Ω) :
      (∫ y, sampleVelocity w f v t y x ∂ν) =
      kernelRate (mixtureKernel ν w φ) R d (u t ∘ x) (g t ∘ x) :=
    mixtureRate ν w φ R d u g t x (H _) (I _ _)
  simp_rw [← step]
  exact e

end SpatialBarrier

end

/-! ### TranslatedMixture -/

section

open MeasureTheory Filter

namespace SpatialBarrier

set_option backward.isDefEq.respectTransparency false

variable {Y S : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Fintype S]

private theorem translatedEstimate {A E : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure Y) [IsLocallyFiniteMeasure ν] {w : Y → ℝ} (cw : Continuous w)
    (kw : HasCompactSupport w) {c : Y → A} (cc : Continuous c)
    (f : A → E) (cf : Continuous f) (kf : HasCompactSupport f) :
    (∀ z : A, jetIntegrable (fun y => w y • f (z + c y)) ν) ∧
      ∃ H : Y → ℝ, Integrable H ν ∧ ∀ y z, ‖w y • f (z + c y)‖ ≤ H y := by
  constructor
  · intro z
    have cont : Continuous (fun y => f (z + c y)) := cf.comp (continuous_const.add cc)
    exact (cw.smul cont).integrable_of_hasCompactSupport (HasCompactSupport.smul_right kw)
  · obtain ⟨C, hc⟩ := kf.exists_bound_of_continuous cf
    refine ⟨fun y => ‖w y‖ * C, ((cw.integrable_of_hasCompactSupport (μ := ν) kw).norm.mul_const _),
      fun y z => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)

set_option maxHeartbeats 350000 in
/-- A fixed smooth compact mollifier translated by a continuous center
and weighted by a signed continuous compact kernel. -/
theorem translatedMixture (ν : Measure Y) [IsLocallyFiniteMeasure ν]
    (w : Y → ℝ) (c : Y → S → ℝ) (ψ : (S → ℝ) → ℝ)
    (cw : Continuous w) (kw : HasCompactSupport w) (cc : Continuous c)
    (sm : ContDiff ℝ 2 ψ) (sp : HasCompactSupport ψ) :
    SmoothMixture ν (fun y => w y • (fun z => ψ (z + c y))) := by
  have c1 : ContDiff ℝ 1 (fderiv ℝ ψ) := sm.fderiv_right (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (c1.fderiv_right (m := 0) (by norm_num)).continuous
  have h1 (y : Y) : fderiv ℝ (w y • (fun z => ψ (z + c y))) =
      w y • (fun z => fderiv ℝ ψ (z + c y)) := by
    rw [fderiv_const_smul_field]
    funext z
    simp only [Pi.smul_apply, fderiv_comp_add_right]
  have h2 (y : Y) : fderiv ℝ (fderiv ℝ (w y • (fun z => ψ (z + c y)))) =
      w y • (fun z => fderiv ℝ (fderiv ℝ ψ) (z + c y)) := by
    rw [h1, fderiv_const_smul_field (𝕜 := ℝ) (f := fun z => fderiv ℝ ψ (z + c y)) (w y)]
    funext z
    simp only [Pi.smul_apply, fderiv_comp_add_right]
  have hA := translatedEstimate ν cw kw cc (fderiv ℝ ψ) c1.continuous (sp.fderiv ℝ)
  have hB := translatedEstimate ν cw kw cc (fderiv ℝ (fderiv ℝ ψ)) c2
    ((sp.fderiv ℝ).fderiv ℝ)
  refine ⟨fun y => ?_, fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · exact (sm.comp (contDiff_id.add (contDiff_const (c := c y)))).const_smul (w y)
  · exact (translatedEstimate ν cw kw cc ψ sm.continuous sp).1 z
  · simp_rw [h1, Pi.smul_apply]
    exact hA.1 z
  · simp_rw [h2, Pi.smul_apply]
    exact hB.1 z
  · obtain ⟨A, ia, ba⟩ := hA.2
    obtain ⟨B, ib, bb⟩ := hB.2
    refine ⟨A ⊔ B, ia.sup ib, Eventually.of_forall fun y z => ?_⟩
    rw [h2, h1]
    exact ⟨(ba y z).trans (le_max_left _ _), (bb y z).trans (le_max_right _ _)⟩

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]

theorem frozenTranslations (ν : Measure Y) [IsLocallyFiniteMeasure ν]
    (w : Y → ℝ) (c : Y → ι → S → ℝ) (ψ : ι → (S → ℝ) → ℝ)
    (cw : Continuous w) (kw : HasCompactSupport w) (cc : ∀ i, Continuous (fun y => c y i))
    (sm : ∀ i, ContDiff ℝ 2 (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i))
    (z : ι → S → ℝ) (i : ι) :
    SmoothMixture ν (frozenFactor w (fun y j t => ψ j (t + c y j)) z i) := by
  let p := fun y => ∏ j ∈ Finset.univ.erase i, ψ j (z j + c y j)
  have cp : Continuous p :=
    continuous_finsetProd _ fun j _ =>
      (sm j).continuous.comp (continuous_const.add (cc j))
  exact translatedMixture ν (w * p) (fun y => c y i) (ψ i) (cw.mul cp)
    kw.mul_right (cc i) (sm i) (sp i)

end SpatialBarrier

end

/-! ### TranslatedProduct -/

section

open MeasureTheory Filter Set
open scoped ContDiff

namespace SpatialBarrier

set_option backward.isDefEq.respectTransparency false

variable {Y S K : Type*} [MeasurableSpace Y] [Fintype S] [Fintype K]

private theorem applyJet {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {ν : Measure Y} {f : Y → A →L[ℝ] B}
    (h : jetIntegrable f ν) (x : A) : jetIntegrable (fun y => f y x) ν :=
  (ContinuousLinearMap.apply ℝ B x).integrable_comp h

theorem SmoothMixture.velocityInt {ν : Measure Y} {F : Y → (S → ℝ) → ℝ}
    (h : SmoothMixture ν F) (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (z : S → ℝ) (g : K → S → ℝ) :
    Integrable (fun y => localVelocity R d (F y) z g) ν := by
  have hx : Integrable (fun y => fderiv ℝ (F y) z (R z)) ν :=
    applyJet (h.first z) (R z)
  have hk (k : K) (_ : k ∈ Finset.univ) : Integrable
      (fun y => fderiv ℝ (fderiv ℝ (F y)) z (g k) (fun i => d i * g k i)) ν :=
    applyJet (applyJet (h.second z) (g k)) _
  exact hx.sub (integrable_finsetSum _ hk)

/-- Joint continuity in center, concentration, and gradient variables. -/
theorem continuousShiftedVelocity (ψ : (S → ℝ) → ℝ) (sm : ContDiff ℝ 2 ψ)
    (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ) :
    Continuous (fun p : (S → ℝ) × (S → ℝ) × (K → S → ℝ) =>
      localVelocity R d (fun z => ψ (z + p.1)) p.2.1 p.2.2) := by
  have c1 : ContDiff ℝ 1 (fderiv ℝ ψ) := sm.fderiv_right (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (c1.fderiv_right (m := 0) (by norm_num)).continuous
  have sh (v : S → ℝ) : fderiv ℝ (fun z => ψ (z + v)) =
      fun z => fderiv ℝ ψ (z + v) := by
    funext z
    exact fderiv_comp_add_right v
  unfold localVelocity
  simp_rw [sh, fderiv_comp_add_right]
  have cp : Continuous (fun p : (S → ℝ) × (S → ℝ) × (K → S → ℝ) => p.2.1 + p.1) :=
    (continuous_fst.comp continuous_snd).add continuous_fst
  refine ((c1.continuous.comp cp).clm_apply (hR.comp (continuous_fst.comp continuous_snd))).sub ?_
  refine continuous_finsetSum _ fun k _ => ?_
  have cg : Continuous (fun p : (S → ℝ) × (S → ℝ) × (K → S → ℝ) => p.2.2 k) :=
    (continuous_apply k).comp (continuous_snd.comp continuous_snd)
  exact ((c2.comp cp).clm_apply cg).clm_apply
    (continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp cg))

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  [TopologicalSpace Y] [BorelSpace Y]

/-- Translated mollifiers. Joint measurability and differentiation
under the center integral now follow from the input data. -/
theorem translatedProduct (μ : Measure Ω) [SigmaFinite μ] (ν : Measure Y)
    [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (g : ℝ → Ω → K → S → ℝ)
    (sol : RenormalizedAverages μ R d u₀ u g)
    (m0 : Measurable u₀) (mu : Measurable (Function.uncurry u))
    (mg : Measurable (Function.uncurry g))
    (ψ : ι → (S → ℝ) → ℝ) (c : Y → ι → S → ℝ)
    (cc : ∀ i, Continuous (fun y => c y i))
    (sm : ∀ i, ContDiff ℝ ∞ (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i)) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
    let φ := fun y i z => ψ i (z + c y i)
    let f := fun y i t x => φ y i (u t x)
    let v := fun y i t x => localVelocity R d (φ y i) (u t x) (g t x)
    let ρ := Measure.pi (fun _ : ι => μ)
    ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b →
      ∀ w : Y → ℝ, Continuous w → HasCompactSupport w → (∀ y i t, Integrable (f y i t) μ) →
      (∀ y i t, Integrable (v y i t) μ) →
      Integrable (Function.uncurry (sampleValue w f a)) (ν.prod ρ) →
      Integrable (Function.uncurry (sampleValue w f b)) (ν.prod ρ) →
      Integrable (fun p : ℝ × Y × (ι → Ω) => sampleVelocity w f v p.1 p.2.1 p.2.2)
        ((volume.restrict (uIoc a b)).prod (ν.prod ρ)) →
      (∫ t in a..b, ∫ x, kernelRate (mixtureKernel ν w φ) R d (u t ∘ x) (g t ∘ x) ∂ρ) =
        (∫ x, mixtureKernel ν w φ (u b ∘ x) ∂ρ) -
         ∫ x, mixtureKernel ν w φ (u a ∘ x) ∂ρ := by
  let φ := fun y i z => ψ i (z + c y i)
  have s2 (i : ι) : ContDiff ℝ 2 (ψ i) := (sm i).of_le (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
  have smooth (y : Y) (i : ι) : ContDiff ℝ ∞ (φ y i) :=
    (sm i).comp (contDiff_id.add (contDiff_const (c := c y i)))
  have supp (y : Y) (i : ι) : HasCompactSupport (φ y i) :=
    (sp i).comp_homeomorph (Homeomorph.addRight (c y i))
  have proj : Measurable (fun p : (Y × ℝ) × Ω => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have mφ (i : ι) : Measurable (fun p : (Y × ℝ) × Ω => φ p.1.1 i (u p.1.2 p.2)) :=
    (sm i).continuous.measurable.comp ((mu.comp proj).add
      ((cc i).measurable.comp (measurable_fst.comp measurable_fst)))
  have mv (i : ι) : Measurable (fun p : (Y × ℝ) × Ω =>
      localVelocity R d (φ p.1.1 i) (u p.1.2 p.2) (g p.1.2 p.2)) :=
    (continuousShiftedVelocity (K := K) _ (s2 i) R hR d).measurable.comp
      (((cc i).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        ((mu.comp proj).prodMk (mg.comp proj)))
  have mi (i : ι) : Measurable (fun p : Y × Ω => φ p.1 i (u₀ p.2)) :=
    (sm i).continuous.measurable.comp
      ((m0.comp measurable_snd).add ((cc i).measurable.comp measurable_fst))
  obtain ⟨T, ht, law⟩ := smoothKernelProduct μ ν R d u₀ u g sol φ smooth supp mφ mv mi
  refine ⟨T, ht, ?_⟩
  intro φ' f v ρ a ha b hb a0 b0 w cw kw hf hv ea eb ei
  have frozen := frozenTranslations ν w c ψ cw kw cc s2 sp
  exact law a ha b hb a0 b0 w hf hv ea eb ei frozen
    (fun z p i => (frozen z i).velocityInt R d (z i) (p i))

end SpatialBarrier

end

/-! ### TranslatedFisher -/

section

open Set Filter
namespace SpatialBarrier

variable {S K : Type*} [Fintype S] [Fintype K]

-- The gradient definitions are in Spatial.Gradients.

omit [Fintype S] in
/-- The velocity is affine in the square of the gradient scale. -/
theorem localVelocity_scale (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (φ : (S → ℝ) → ℝ) (z : S → ℝ) (p : K → S → ℝ) (s : ℝ) :
    localVelocity R d φ z (rootGradient z (s • p)) =
      localVelocity R d φ z (rootGradient z (0 : K → S → ℝ)) +
        s^2 * (localVelocity R d φ z (rootGradient z p) -
          localVelocity R d φ z (rootGradient z (0 : K → S → ℝ))) := by
  have h (k : K) : rootGradient z (s • p) k = s • rootGradient z p k := by
    funext i
    simp only [rootGradient, Pi.smul_apply, smul_eq_mul]
    ring
  have hd (k : K) : (fun i => d i * rootGradient z (s • p) k i) =
      s • (fun i => d i * rootGradient z p k i) := by
    funext i
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : rootGradient z (0 : K → S → ℝ) = 0 := by ext; simp [rootGradient]
  unfold localVelocity
  rw [h0]
  simp only [hd]
  simp [h, map_smul, ← mul_assoc, ← Finset.mul_sum]
  ring

private theorem quadraticGrowth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (scale : ∀ p : E, ∀ s : ℝ, v (s • p) = v 0 + s^2 * (v p - v 0))
    {C : ℝ} (hC : 0 ≤ C) (small : ∀ p, ‖p‖ ≤ 1 → |v p| ≤ C) (p : E) :
    |v p| ≤ 5 * C * (1 + ‖p‖^2) := by
  let s : ℝ := 1 + ‖p‖
  have hs : 0 < s := by unfold s; positivity
  let q := s⁻¹ • p
  have hq : ‖q‖ ≤ 1 := by
    rw [show q = s⁻¹ • p from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (inv_mul_le_iff₀ hs).mpr (by unfold s; linarith)
  have eq : s • q = p := smul_inv_smul₀ hs.ne' p
  have h0 := small 0 (by simp)
  have hsub : |v q - v 0| ≤ 2 * C := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (small q hq)).1, (abs_le.mp (small q hq)).2,
      (abs_le.mp h0).1, (abs_le.mp h0).2]
  have hsq : s^2 ≤ 2 * (1 + ‖p‖^2) := by unfold s; nlinarith [sq_nonneg (‖p‖ - 1)]
  have h := scale q s
  rw [eq] at h
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
  have hmul := mul_le_mul hsq hsub (abs_nonneg _) (by positivity)
  nlinarith only [h0, hmul, mul_nonneg hC (sq_nonneg ‖p‖)]

set_option backward.isDefEq.respectTransparency false

private theorem shiftedZero (R : (S → ℝ) → S → ℝ) (d : S → ℝ)
    (ψ : (S → ℝ) → ℝ) (c z : S → ℝ) (g : K → S → ℝ) (hz' : z + c ∉ tsupport ψ) :
    localVelocity R d (fun x => ψ (x + c)) z g = 0 := by
    have he : fderiv ℝ (fun x => ψ (x + c)) = fun x => fderiv ℝ ψ (x + c) :=
      funext fun _ => fderiv_comp_add_right _
    have notmem : z + c ∉ tsupport (fderiv ℝ ψ) :=
      fun h => hz' (tsupport_fderiv_subset ℝ h)
    unfold localVelocity
    rw [he, fderiv_comp_add_right, fderiv_of_notMem_tsupport ℝ notmem]
    simp [fderiv_of_notMem_tsupport ℝ hz']

theorem continuousRootVelocity (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (ψ : (S → ℝ) → ℝ) (sm : ContDiff ℝ 2 ψ) :
    Continuous (fun q : (S → ℝ) × (S → ℝ) × (K → S → ℝ) =>
      localVelocity R d (fun x => ψ (x + q.1)) q.2.1 (rootGradient q.2.1 q.2.2)) := by
  have h := continuousShiftedVelocity (K := K) ψ sm R hR d
  have hh : Continuous (fun q : (S → ℝ) × (S → ℝ) × (K → S → ℝ) =>
      (q.1, q.2.1, rootGradient q.2.1 q.2.2)) := by
    unfold rootGradient
    fun_prop
  exact h.comp hh

private theorem compactScale {A E : Type*} [NormedAddCommGroup A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E]
    (V : A × A × E → ℝ) (hv : Continuous V)
    (scale : ∀ c z p s, V (c,z,s • p) = V (c,z,0) + (s : ℝ)^2 * (V (c,z,p) - V (c,z,0)))
    (U : Set A) (hu : IsCompact U) (zero : ∀ c z p, z + c ∉ U → V (c,z,p) = 0)
    (T : Set A) (ht : IsCompact T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ T, ∀ z p, |V (c,z,p)| ≤ C * (1 + ‖p‖^2) := by
  let Z := (fun q : A × A => q.1 - q.2) '' (U ×ˢ T)
  have hz : IsCompact Z := (hu.prod ht).image (continuous_fst.sub continuous_snd)
  have hl := ht.prod (hz.prod (isCompact_closedBall (0 : E) 1))
  obtain ⟨B, hb⟩ := hl.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨5 * |B|, by positivity, ?_⟩
  intro c hc z p
  refine quadraticGrowth (fun v => V (c,z,v)) (scale c z) (abs_nonneg B) ?_ p
  intro v hv'
  by_cases hz' : z + c ∈ U
  · have hZ : z ∈ Z := ⟨(z + c,c), ⟨hz',hc⟩, add_sub_cancel_right z c⟩
    have h := hb (c,z,v) ⟨hc, hZ, by simpa [Metric.mem_closedBall] using hv'⟩
    exact (Real.norm_eq_abs _).symm.le.trans (h.trans (le_abs_self B))
  · rw [zero c z v hz', abs_zero]
    exact abs_nonneg _

/-- Fixed-radius Fisher domination for translated compact tests.
Centers range over any compact set. The constant depends on the test. -/
theorem translatedFisher (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (ψ : (S → ℝ) → ℝ) (sm : ContDiff ℝ 2 ψ) (sp : HasCompactSupport ψ)
    (A : Set (S → ℝ)) (ha : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ A, ∀ z (p : K → S → ℝ),
      |localVelocity R d (fun x => ψ (x + c)) z (rootGradient z p)| ≤
        C * (1 + ‖p‖^2) := by
  exact compactScale _ (continuousRootVelocity (K := K) R hR d ψ sm)
    (fun c z p s => localVelocity_scale R d (fun x => ψ (x+c)) z p s)
    (tsupport ψ) sp (fun c z p h => shiftedZero R d ψ c z (rootGradient z p) h) A ha

end SpatialBarrier

end

/-! ### ProductIntegrability -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

omit [Fintype ι] [DecidableEq ι] in
private theorem productBound (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C) :
    Measurable (fun x => ∏ i ∈ s, f i x) ∧
      ∃ C, ∀ x, ‖∏ i ∈ s, f i x‖ ≤ C := by
  choose C hC using bf
  exact ⟨Finset.measurable_prod s (fun i _ => hf i), ∏ i ∈ s, C i, fun x =>
    (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hC i x))⟩

theorem integrableDifferentiatedProduct (m : Measure X)
    (w : X → ℝ) (f d : ι → X → ℝ)
    (mw : Measurable w) (bw : ∃ C, ∀ x, ‖w x‖ ≤ C)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C)
    (hd : ∀ i, Integrable (d i) m) :
    Integrable (fun x => w x * ∑ i, ∏ j, if j = i then d j x else f j x) m := by
  obtain ⟨C, hC⟩ := bw
  refine Integrable.bdd_mul ?_ mw.aestronglyMeasurable (Eventually.of_forall hC)
  refine integrable_finsetSum _ fun i hi => ?_
  obtain ⟨hm, D, hD⟩ := productBound (Finset.univ.erase i) f hf bf
  have eq : (fun x => ∏ j, if j = i then d j x else f j x) =
      (fun x => (∏ j ∈ Finset.univ.erase i, f j x) * d i x) := by
    funext x
    rw [← Finset.prod_erase_mul _ _ hi, ite_eq_left rfl]
    exact congrArg (· * d i x) (Finset.prod_congr rfl fun j hj =>
      ite_eq_right (Finset.mem_erase.mp hj).1)
  rw [eq]
  exact (hd i).bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hD)

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]

omit [DecidableEq ι] in
theorem sampleEnergy (τ : Measure ℝ) [SigmaFinite τ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : ℝ → Ω → ℝ) (he : Integrable (Function.uncurry e) (τ.prod μ)) (i : ι) :
    Integrable (fun p : ℝ × Y × (ι → Ω) => e p.1 (p.2.2 i))
      (τ.prod (ν.prod (Measure.pi (fun _ : ι => μ)))) := by
  have eval := measurePreserving_eval (fun _ : ι => μ) i
  have hs : MeasurePreserving Prod.snd (ν.prod (Measure.pi (fun _ : ι => μ)))
      (Measure.pi (fun _ : ι => μ)) := measurePreserving_snd
  have hp := (MeasurePreserving.id τ).prod (eval.comp hs)
  exact (hp.integrable_comp he.aestronglyMeasurable).mpr he

omit [DecidableEq ι] in
theorem sampleEndpoint (ν : Measure Y) [IsProbabilityMeasure ν]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Y → ℝ) (f : Y → ι → Ω → ℝ)
    (mw : Measurable w) (bw : ∃ C, ∀ y, ‖w y‖ ≤ C)
    (hf : ∀ i, Measurable (fun p : Y × Ω => f p.1 i p.2))
    (bf : ∀ i, ∃ C, ∀ y x, ‖f y i x‖ ≤ C) :
    Integrable (fun p : Y × (ι → Ω) => w p.1 * ∏ i, f p.1 i (p.2 i))
      (ν.prod (Measure.pi (fun _ : ι => μ))) := by
  let F := fun i (p : Y × (ι → Ω)) => f p.1 i (p.2 i)
  have mf (i : ι) : Measurable (F i) :=
    (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have bound (i : ι) : ∃ C, ∀ p, ‖F i p‖ ≤ C := by
    obtain ⟨C,hC⟩ := bf i
    exact ⟨C, fun p => hC p.1 (p.2 i)⟩
  obtain ⟨C,hC⟩ := bw
  obtain ⟨h,D,hD⟩ := productBound Finset.univ F mf bound
  refine (integrable_const (C * D)).mono'
    ((mw.comp measurable_fst).mul h).aestronglyMeasurable ?_
  exact Eventually.of_forall fun p => (norm_mul_le _ _).trans
    (mul_le_mul (hC p.1) (hD p) (norm_nonneg _) ((norm_nonneg _).trans (hC p.1)))

end SpatialBarrier

end

/-! ### CompactProduct -/

section

open MeasureTheory Set Filter
open scoped ContDiff

namespace SpatialBarrier

variable {Y Ω S K ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] [CompactSpace Y]
    [Fintype S] [Fintype K] [Fintype ι] [DecidableEq ι]

/-- Pull the translated compact test through any measurable sampling
map. Integrability uses only the energy in this one coordinate. -/
theorem sampledVelocityInt {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (ψ : (S → ℝ) → ℝ) (sm : ContDiff ℝ 2 ψ) (sp : HasCompactSupport ψ)
    (c : Y → S → ℝ) (cc : Continuous c) (y : X → Y) (my : Measurable y)
    (z : X → S → ℝ) (mz : Measurable z) (p : X → K → S → ℝ) (mp : Measurable p)
    (he : Integrable (fun x => ‖p x‖^2) m) :
    Integrable (fun x => localVelocity R d (fun q => ψ (q + c (y x))) (z x)
      (rootGradient (z x) (p x))) m := by
  obtain ⟨C, _, hC⟩ := translatedFisher (K := K) R hR d ψ sm sp
    (range c) (isCompact_range cc)
  have bound := ((integrable_const (μ := m) (1 : ℝ)).add he).const_mul C
  have meas := (continuousRootVelocity (K := K) R hR d ψ sm).measurable.comp
    ((cc.measurable.comp my).prodMk (mz.prodMk mp))
  refine bound.mono' meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact (Real.norm_eq_abs _).le.trans (hC (c (y x)) ⟨y x, rfl⟩ (z x) (p x))

/-- The nonlocal chain law for mixtures of translated smooth tests,
using the one-slot identity and locally integrable root gradient energy.
One common set of times works for all continuous signed weights. -/
theorem compactProductTest (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ)
    (sol : RenormalizedAverages μ R d u₀ u (fun t x => rootGradient (u t x) (p t x)))
    (m0 : Measurable u₀) (mu : Measurable (Function.uncurry u))
    (mp : Measurable (Function.uncurry p))
    (space : ∀ t, Integrable (fun x => ‖p t x‖^2) μ)
    (energy : ∀ a b, 0 ≤ a → 0 ≤ b → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (uIoc a b)).prod μ))
    (ψ : ι → (S → ℝ) → ℝ) (c : Y → ι → S → ℝ)
    (cc : ∀ i, Continuous (fun y => c y i))
    (sm : ∀ i, ContDiff ℝ ∞ (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i)) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b → ∀ w : Y → ℝ, Continuous w →
      let Φ := mixtureKernel ν w (fun y i z => ψ i (z + c y i))
      let ρ := Measure.pi (fun _ : ι => μ)
      let g := fun t x => rootGradient (u t x) (p t x)
      (∫ t in a..b, ∫ x, kernelRate Φ R d (u t ∘ x) (g t ∘ x) ∂ρ) =
        (∫ x, Φ (u b ∘ x) ∂ρ) - ∫ x, Φ (u a ∘ x) ∂ρ := by
  let g := fun t x => rootGradient (u t x) (p t x)
  have mg : Measurable (Function.uncurry g) := by
    have cg : Continuous (fun q : (S → ℝ) × (K → S → ℝ) => rootGradient q.1 q.2) := by
      unfold rootGradient
      fun_prop
    exact cg.measurable.comp (mu.prodMk mp)
  obtain ⟨T, hT, law⟩ := translatedProduct μ ν R hR d u₀ u g sol m0 mu mg ψ c cc sm sp
  refine ⟨T, hT, ?_⟩
  intro a ha b hb a0 b0 w cw
  have s2 (i : ι) : ContDiff ℝ 2 (ψ i) :=
    (sm i).of_le (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
  have kw : HasCompactSupport w := isClosed_tsupport w |>.isCompact
  have bw := kw.exists_bound_of_continuous cw
  have bp (i : ι) := (sp i).exists_bound_of_continuous (sm i).continuous
  have us (t : ℝ) : Measurable (u t) := mu.comp (measurable_const.prodMk measurable_id)
  have ps (t : ℝ) : Measurable (p t) := mp.comp (measurable_const.prodMk measurable_id)
  have endpoint (t : ℝ) := sampleEndpoint ν μ w
    (fun y i x => ψ i (u t x + c y i)) cw.measurable bw
    (fun i => (sm i).continuous.measurable.comp (((us t).comp measurable_snd).add
      ((cc i).measurable.comp measurable_fst)))
    (fun i => (bp i).imp fun _ h y x => h (u t x + c y i))
  refine law a ha b hb a0 b0 w cw kw ?_ ?_ (endpoint a) (endpoint b) ?_
  · intro y i t
    obtain ⟨C, hC⟩ := bp i
    exact (integrable_const C).mono'
      ((sm i).continuous.measurable.comp ((us t).add measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _)
  · intro y i t
    exact sampledVelocityInt μ R hR d (ψ i) (s2 i) (sp i)
      (fun y => c y i) (cc i) (fun _ => y) measurable_const
      (u t) (us t) (p t) (ps t) (space t)
  · let τ := volume.restrict (uIoc a b)
    have : IsFiniteMeasure τ := by
      apply isFiniteMeasure_restrict.mpr
      rw [uIoc, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    let ρ := Measure.pi (fun _ : ι => μ)
    let M := τ.prod (ν.prod ρ)
    let Yp := fun q : ℝ × Y × (ι → Ω) => q.2.1
    let P := fun i (q : ℝ × Y × (ι → Ω)) => (q.1,q.2.2 i)
    have my : Measurable Yp := measurable_fst.comp measurable_snd
    have mP (i : ι) : Measurable (P i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    let F := fun i (q : ℝ × Y × (ι → Ω)) =>
      ψ i (u q.1 (q.2.2 i) + c (Yp q) i)
    let D := fun i (q : ℝ × Y × (ι → Ω)) =>
      localVelocity R d (fun z => ψ i (z + c (Yp q) i))
        (u q.1 (q.2.2 i)) (g q.1 (q.2.2 i))
    have mF (i : ι) : Measurable (F i) :=
      (sm i).continuous.measurable.comp ((mu.comp (mP i)).add ((cc i).measurable.comp my))
    have iD (i : ι) : Integrable (D i) M :=
      sampledVelocityInt M R hR d (ψ i) (s2 i) (sp i) (fun y => c y i) (cc i)
        Yp my _ (mu.comp (mP i)) _ (mp.comp (mP i))
        (sampleEnergy τ ν μ (fun t x => ‖p t x‖^2) (energy a b a0 b0) i)
    have h := integrableDifferentiatedProduct M (w ∘ Yp) F D
      (cw.measurable.comp my) (bw.imp fun _ h q => h (Yp q)) mF
      (fun i => (bp i).imp fun _ h q => h (u q.1 (q.2.2 i) + c (Yp q) i)) iD
    simp only [sampleVelocity, spatialRate, ite_apply]
    exact h

end SpatialBarrier

end

/-! ### RenormalizedKernel -/

section

open MeasureTheory Set Filter
open scoped ContDiff

namespace SpatialBarrier

variable {Y Ω S K ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] [CompactSpace Y]
    [Fintype S] [Fintype K] [Fintype ι] [DecidableEq ι]

/-- Local integrability on space-time suffices. The real time slices
with infinite energy need no pointwise redefinition by the caller. -/
theorem renormalizedKernel (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ)
    (sol : RenormalizedAverages μ R d u₀ u (fun t x => rootGradient (u t x) (p t x)))
    (m0 : Measurable u₀) (mu : Measurable (Function.uncurry u))
    (mp : Measurable (Function.uncurry p))
    (energy : ∀ a b, 0 ≤ a → 0 ≤ b → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (uIoc a b)).prod μ))
    (ψ : ι → (S → ℝ) → ℝ) (c : Y → ι → S → ℝ)
    (cc : ∀ i, Continuous (fun y => c y i))
    (sm : ∀ i, ContDiff ℝ ∞ (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i)) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b → ∀ w : Y → ℝ, Continuous w →
      let Φ := mixtureKernel ν w (fun y i z => ψ i (z + c y i))
      let ρ := Measure.pi (fun _ : ι => μ)
      let g := fun t x => rootGradient (u t x) (p t x)
      (∫ t in a..b, ∫ x, kernelRate Φ R d (u t ∘ x) (g t ∘ x) ∂ρ) =
        (∫ x, Φ (u b ∘ x) ∂ρ) - ∫ x, Φ (u a ∘ x) ∂ρ := by
  let A := {t : ℝ | Integrable (fun x => ‖p t x‖^2) μ}
  have ma : MeasurableSet A :=
    measurableSet_integrable (f := fun t x => ‖p t x‖^2) (mp.norm.pow_const 2).stronglyMeasurable
  let q := A.indicator p
  have mq : Measurable (Function.uncurry q) := by
    have eq : Function.uncurry q = (Prod.fst ⁻¹' A).indicator (Function.uncurry p) := by
      funext b
      by_cases h : b.1 ∈ A
      · simp [q, Function.uncurry, h]
      · simp [q, Function.uncurry, h]
    rw [eq]
    exact mp.indicator (measurable_fst ma)
  have space (t : ℝ) : Integrable (fun x => ‖q t x‖^2) μ := by
    by_cases h : t ∈ A
    · rw [show q t = p t from indicator_of_mem h _]
      exact h
    · simp [q,h]
  have eq (a b : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
      p =ᵐ[volume.restrict (uIoc a b)] q := by
    filter_upwards [(energy a b a0 b0).prod_right_ae] with t ht
    exact (indicator_of_mem (show t ∈ A from ht) p).symm
  have sq : RenormalizedAverages μ R d u₀ u (fun t x => rootGradient (u t x) (q t x)) := by
    constructor
    · intro φ hφ kφ a b a0 b0
      refine (sol.localInt φ hφ kφ a b a0 b0).congr_ae ?_
      filter_upwards [eq a b a0 b0] with t ht
      simp only [ht]
    · intro φ hφ kφ
      filter_upwards [sol.identity φ hφ kφ] with t ht t0
      rw [ht t0]
      congr 1
      apply intervalIntegral.integral_congr_ae_restrict
      filter_upwards [eq 0 t le_rfl t0] with r hr
      simp only [hr]
  have en (a b : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
      Integrable (fun r : ℝ × Ω => ‖q r.1 r.2‖^2)
        ((volume.restrict (uIoc a b)).prod μ) := by
    refine (energy a b a0 b0).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ)).ae (eq a b a0 b0)]
      with r hr
    change p r.1 = q r.1 at hr
    simp only [hr]
  obtain ⟨T,hT,h⟩ := compactProductTest μ ν R hR d u₀ u q sq m0 mu mq space en ψ c cc sm sp
  refine ⟨T,hT,?_⟩
  intro a ha b hb a0 b0 w cw Φ ρ g
  refine Eq.trans ?_ (h a ha b hb a0 b0 w cw)
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [eq a b a0 b0] with t ht
  simp only [g, ht, Φ, ρ]

end SpatialBarrier

end

/-! ### CompactCenters -/

section

open MeasureTheory Set Filter
namespace SpatialBarrier

variable {E : Type*} [MeasurableSpace E] {s : Set E}

noncomputable def centers (μ : Measure E) (s : Set E) : Measure s :=
  (μ s)⁻¹ • μ.comap Subtype.val

theorem centersProb (μ : Measure E) (hs : MeasurableSet s) (p : μ s ≠ 0) (h : μ s ≠ ⊤) :
    IsProbabilityMeasure (centers μ s) := by
  constructor
  have e : (μ.comap (Subtype.val : s → E)) univ = μ s := by
    have m := congrArg (fun ν : Measure E => ν univ) (map_comap_subtype_coe (μ := μ) hs)
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] using m
  rw [centers,Measure.smul_apply,e,smul_eq_mul,ENNReal.inv_mul_cancel p h]

theorem centersIntegral (μ : Measure E) (hs : MeasurableSet s) (p : μ s ≠ 0) (h : μ s ≠ ⊤)
    (f : E → ℝ) (out : ∀ x, x ∉ s → f x = 0) :
    (∫ y : s, (μ s).toReal*f y ∂centers μ s) = ∫ x, f x ∂μ := by
  rw [centers,integral_smul_measure,integral_const_mul,integral_subtype_comap hs f,
    setIntegral_eq_integral_of_forall_compl_eq_zero out,smul_eq_mul,ENNReal.toReal_inv,
    inv_mul_cancel_left₀ (ENNReal.toReal_ne_zero.mpr ⟨p,h⟩)]

variable {ι S : Type*} [Fintype ι]

noncomputable def productDensity (ψ : ι → (S → ℝ) → ℝ) (z : ι → S → ℝ) :=
  ∏ i, ψ i (z i)

theorem centersConvolution (μ : Measure (ι → S → ℝ)) [Measure.IsNegInvariant μ]
    [Measure.IsAddLeftInvariant μ] {B : Set (ι → S → ℝ)}
    (hs : MeasurableSet B) (p : μ B ≠ 0) (h : μ B ≠ ⊤)
    (K : (ι → S → ℝ) → ℝ) (out : ∀ x, x ∉ B → K x = 0)
    (ψ : ι → (S → ℝ) → ℝ) (z : ι → S → ℝ) :
    mixtureKernel (centers μ B) (fun y => (μ B).toReal*K y)
      (fun y i x => ψ i (x + -(y.val i))) z =
      ∫ w, K (z-w)*productDensity ψ w ∂μ := by
  let f := fun y => K y*productDensity ψ (z-y)
  have j := centersIntegral μ hs p h f (fun y a => by simp [f,out y a])
  have a := integral_sub_left_eq_self f μ z
  rw [← a] at j
  unfold f at j
  simp only [sub_sub_cancel] at j
  simpa only [mixtureKernel,productDensity,Pi.sub_apply,sub_eq_add_neg,mul_assoc] using j

end SpatialBarrier

end

/-! ### Displacement -/

section

open MeasureTheory Filter
namespace SpatialBarrier

variable {ι S : Type*} [Fintype ι] [Fintype S] (ψ : ι → (S → ℝ) → ℝ)

noncomputable def displacement : Measure (ι → S → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (productDensity ψ z))

omit [Fintype S] in
theorem densityContinuous (c : ∀ i, Continuous (ψ i)) : Continuous (productDensity ψ) :=
  continuous_finsetProd _ fun i _ => (c i).comp (continuous_apply i)

omit [Fintype S] in
theorem densityNonneg (p : ∀ i x, 0 ≤ ψ i x) (z : ι → S → ℝ) : 0 ≤ productDensity ψ z :=
  Finset.prod_nonneg fun i _ => p i _

theorem displacementProb (p : ∀ i x, 0 ≤ ψ i x) (n : ∀ i, ∫ x, ψ i x = 1) :
    IsProbabilityMeasure (displacement ψ) := by
  have a : ∫ z, productDensity ψ z = 1 := by
    unfold productDensity
    rw [integral_fintype_prod_volume_eq_prod]
    simp [n]
  have m : Integrable (productDensity ψ) := by
    by_contra h
    rw [integral_undef h] at a
    exact zero_ne_one a
  constructor
  rw [displacement,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal m (Eventually.of_forall (densityNonneg ψ p)),
    a,ENNReal.ofReal_one]

theorem displacementSmall {r : ℝ} (rp : 0 ≤ r) (c : ∀ i, Continuous (ψ i))
    (small : ∀ i x, r < ‖x‖ → ψ i x = 0) :
    ∀ᵐ z ∂displacement ψ, ‖z‖ ≤ r := by
  apply (ae_withDensity_iff (densityContinuous ψ c).measurable.ennreal_ofReal).mpr
  refine Eventually.of_forall fun z h => (pi_norm_le_iff_of_nonneg rp).mpr fun i => ?_
  by_contra! u
  have j : productDensity ψ z = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (small i (z i) u)
  exact h (by simp [j])

theorem displacementIntegral (p : ∀ i x, 0 ≤ ψ i x) (c : ∀ i, Continuous (ψ i))
    (K : (ι → S → ℝ) → ℝ) (z : ι → S → ℝ) :
    (∫ y, K (z-y) ∂displacement ψ) = ∫ y, K (z-y)*productDensity ψ y := by
  rw [displacement,integral_withDensity_eq_integral_toReal_smul
    (densityContinuous ψ c).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (densityNonneg ψ p y),smul_eq_mul,mul_comm])

end SpatialBarrier

end

/-! ### ConvolvedTest -/

section

open MeasureTheory Set Filter
open scoped ContDiff

namespace SpatialBarrier

variable {Ω S K ι : Type*} [MeasurableSpace Ω]
    [Fintype S] [Fintype K] [Fintype ι] [DecidableEq ι]

noncomputable def slotConvolution (ψ : ι → (S → ℝ) → ℝ)
    (W : (ι → S → ℝ) → ℝ) (z : ι → S → ℝ) :=
  ∫ y, W (z-y) ∂displacement ψ

omit [DecidableEq ι] in
theorem slotNeg : Measure.IsNegInvariant (volume : Measure (ι → S → ℝ)) := by
  have : Measure.IsNegInvariant (volume : Measure ℝ) := by
    constructor
    simpa [Measure.neg] using Real.smul_map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num)
  infer_instance

theorem convolvedTest (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ)
    (sol : RenormalizedAverages μ R d u₀ u (fun t x => rootGradient (u t x) (p t x)))
    (m0 : Measurable u₀) (mu : Measurable (Function.uncurry u))
    (mp : Measurable (Function.uncurry p))
    (energy : ∀ a b, 0 ≤ a → 0 ≤ b → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (uIoc a b)).prod μ))
    (ψ : ι → (S → ℝ) → ℝ)
    (sm : ∀ i, ContDiff ℝ ∞ (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i))
    (np : ∀ i x, 0 ≤ ψ i x)
    (B : Set (ι → S → ℝ)) (cb : IsCompact B) (pb : volume B ≠ 0) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → 0 ≤ b → ∀ W : (ι → S → ℝ) → ℝ,
      Continuous W → (∀ z, z ∉ B → W z = 0) →
      let Φ := slotConvolution ψ W
      let ρ := Measure.pi (fun _ : ι => μ)
      let g := fun t x => rootGradient (u t x) (p t x)
      (∫ t in a..b, ∫ x, kernelRate Φ R d (u t ∘ x) (g t ∘ x) ∂ρ) =
        (∫ x, Φ (u b ∘ x) ∂ρ) - ∫ x, Φ (u a ∘ x) ∂ρ := by
  have : Measure.IsNegInvariant (volume : Measure (ι → S → ℝ)) := slotNeg
  let ν := centers volume B
  have : CompactSpace B := isCompact_iff_compactSpace.mp cb
  have : IsProbabilityMeasure ν := centersProb volume cb.measurableSet pb cb.measure_lt_top.ne
  let c := fun (y : B) (i : ι) => -(y.val i)
  have cc (i) : Continuous (fun y => c y i) := ((continuous_apply i).comp continuous_subtype_val).neg
  obtain ⟨T,hT,h⟩ := renormalizedKernel μ ν R hR d u₀ u p sol m0 mu mp energy ψ c cc sm sp
  refine ⟨T,hT,?_⟩
  intro a ha b hb a0 b0 W cw out
  let w := fun y : B => (volume B).toReal*W y
  have eq : slotConvolution ψ W = mixtureKernel ν w (fun y i z => ψ i (z+c y i)) := by
    funext z
    exact (displacementIntegral ψ np (fun i => (sm i).continuous) W z).trans
      (centersConvolution (volume : Measure (ι → S → ℝ)) cb.measurableSet pb cb.measure_lt_top.ne W out ψ z).symm
  rw [eq]
  exact h a ha b hb a0 b0 w (continuous_const.mul (cw.comp continuous_subtype_val))

end SpatialBarrier

end

/-! ### MixtureIntegrable -/

section

open MeasureTheory Set Filter
open scoped ContDiff
namespace SpatialBarrier

variable {X S K ι Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] [CompactSpace Y]
    [Fintype S] [Fintype K] [Fintype ι] [DecidableEq ι]

theorem mixtureIntegrable (m : Measure X) [IsFiniteMeasure m] (ν : Measure Y)
    [IsProbabilityMeasure ν] (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (z : X → ι → S → ℝ) (p : X → ι → K → S → ℝ)
    (mz : ∀ i, Measurable (fun x => z x i)) (mp : ∀ i, Measurable (fun x => p x i))
    (energy : ∀ i, Integrable (fun x => ‖p x i‖^2) m)
    (ψ : ι → (S → ℝ) → ℝ) (sm : ∀ i, ContDiff ℝ 2 (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i))
    (w : Y → ℝ) (cw : Continuous w) (c : Y → ι → S → ℝ) (cc : ∀ i, Continuous (fun y => c y i)) :
    Integrable (fun x => kernelRate (mixtureKernel ν w (fun y i a => ψ i (a+c y i))) R d (z x)
      (fun i => rootGradient (z x i) (p x i))) m := by
  have kw : HasCompactSupport w := (isClosed_tsupport w).isCompact
  let φ := fun y i a => ψ i (a+c y i)
  let f := fun i (q : X × Y) => φ q.2 i (z q.1 i)
  let D := fun i (q : X × Y) => localVelocity R d (φ q.2 i) (z q.1 i)
    (rootGradient (z q.1 i) (p q.1 i))
  have a (i) : Integrable (D i) (m.prod ν) :=
    sampledVelocityInt _ R hR d (ψ i) (sm i) (sp i) (fun y => c y i) (cc i)
      Prod.snd measurable_snd _ ((mz i).comp measurable_fst) _ ((mp i).comp measurable_fst)
      ((energy i).comp_fst ν)
  have b (i) : Measurable (f i) :=
    (sm i).continuous.measurable.comp (((mz i).comp measurable_fst).add
      ((cc i).measurable.comp measurable_snd))
  have j := integrableDifferentiatedProduct (m.prod ν) (w ∘ Prod.snd) f D
    (cw.measurable.comp measurable_snd)
    ((kw.exists_bound_of_continuous cw).imp fun _ h q => h q.2) b (fun i =>
      ((sp i).exists_bound_of_continuous (sm i).continuous).imp fun _ h q =>
        h (z q.1 i+c q.2 i)) a
  refine j.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
  have e := frozenTranslations ν w c ψ cw kw cc sm sp (z x)
  unfold kernelRate
  simp_rw [mixtureSlice]
  exact kernelSliceRate ν w φ R d (z x) (fun i => rootGradient (z x i) (p x i)) e
    (fun i => (e i).velocityInt R d _ _)

end SpatialBarrier

end

/-! ### ConvolvedIntegrable -/

section

open MeasureTheory Set Filter
open scoped ContDiff
namespace SpatialBarrier

variable {X S K ι : Type*} [MeasurableSpace X]
    [Fintype S] [Fintype K] [Fintype ι] [DecidableEq ι]

theorem convolvedIntegrable (m : Measure X) [IsFiniteMeasure m] (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (z : X → ι → S → ℝ) (p : X → ι → K → S → ℝ)
    (mz : ∀ i, Measurable (fun x => z x i)) (mp : ∀ i, Measurable (fun x => p x i))
    (energy : ∀ i, Integrable (fun x => ‖p x i‖^2) m)
    (ψ : ι → (S → ℝ) → ℝ) (sm : ∀ i, ContDiff ℝ 2 (ψ i)) (sp : ∀ i, HasCompactSupport (ψ i))
    (np : ∀ i x, 0 ≤ ψ i x)
    (B : Set (ι → S → ℝ)) (cb : IsCompact B) (pb : volume B ≠ 0)
    (W : (ι → S → ℝ) → ℝ) (cw : Continuous W) (out : ∀ z, z ∉ B → W z = 0) :
    Integrable (fun x => kernelRate (slotConvolution ψ W) R d (z x)
      (fun i => rootGradient (z x i) (p x i))) m := by
  have : Measure.IsNegInvariant (volume : Measure (ι → S → ℝ)) := slotNeg
  let ν := centers volume B
  have : CompactSpace B := isCompact_iff_compactSpace.mp cb
  have : IsProbabilityMeasure ν := centersProb volume cb.measurableSet pb cb.measure_lt_top.ne
  let c := fun (y : B) (i : ι) => -(y.val i)
  have cc (i) : Continuous (fun y => c y i) := ((continuous_apply i).comp continuous_subtype_val).neg
  let w := fun y : B => (volume B).toReal*W y
  have eq : slotConvolution ψ W = mixtureKernel ν w (fun y i z => ψ i (z+c y i)) := by
    funext z
    exact (displacementIntegral ψ np (fun i => (sm i).continuous) W z).trans
      (centersConvolution (volume : Measure (ι → S → ℝ)) cb.measurableSet pb cb.measure_lt_top.ne W out ψ z).symm
  rw [eq]
  exact mixtureIntegrable m ν R hR d z p mz mp energy ψ sm sp w
    (continuous_const.mul (cw.comp continuous_subtype_val)) c cc

end SpatialBarrier

end

/-! ### DisplacementDeriv -/

section

open MeasureTheory Set Filter Topology
namespace SpatialBarrier

variable {A U : Type*} [Fintype A] [Fintype U] (ψ : A → (U → ℝ) → ℝ)

theorem displacementDeriv [IsProbabilityMeasure (displacement ψ)]
    (W : (A → U → ℝ) → ℝ) (sm : ContDiff ℝ 1 W) (kw : HasCompactSupport W)
    (x : A → U → ℝ) :
    HasFDerivAt (slotConvolution ψ W) (∫ y, fderiv ℝ W (x-y) ∂displacement ψ) x := by
  have c := sm.continuous
  have d : Continuous (fderiv ℝ W) := sm.continuous_fderiv (by norm_num)
  obtain ⟨B,b⟩ := kw.exists_bound_of_continuous c
  obtain ⟨H,h⟩ := (kw.fderiv ℝ).exists_bound_of_continuous d
  have meas (z : A → U → ℝ) : Continuous (fun y => W (z-y)) :=
    c.comp (continuous_const.sub continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := displacement ψ) (F := fun z y => W (z-y)) (F' := fun z y => fderiv ℝ W (z-y))
    (s := univ) univ_mem (Eventually.of_forall fun z => (meas z).aestronglyMeasurable)
    ((integrable_const B).mono' (meas x).aestronglyMeasurable (Eventually.of_forall fun _ => b _))
    (d.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ => h _) (integrable_const H) ?_
  refine Eventually.of_forall fun y z _ => ?_
  have a := ((sm.differentiable (by norm_num)) (z-y)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const y)
  exact a

variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smallAverage (ν : ℕ → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (small : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ᵐ y ∂ν i, ‖y‖ < ε)
    (f : E → F) (cf : Continuous f) (kf : HasCompactSupport f) (x : E) :
    Tendsto (fun i => ∫ y, f (x-y) ∂ν i) atTop (𝓝 (f x)) := by
  obtain ⟨B,b⟩ := kf.exists_bound_of_continuous cf
  have c : Continuous (fun y => f (x-y)) := cf.comp (continuous_const.sub continuous_id)
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  obtain ⟨r,rp,h⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x := x)) (ε/2) (half_pos ep)
  filter_upwards [small r rp] with i m
  have a : Integrable (fun y => f (x-y)) (ν i) :=
    (integrable_const B).mono' c.aestronglyMeasurable (Eventually.of_forall fun _ => b _)
  rw [dist_eq_norm,← show (∫ _ : E, f x ∂ν i) = f x by simp,← integral_sub a (integrable_const _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε/2) ?_) ?_
  · filter_upwards [m] with y hy
    rw [← dist_eq_norm]
    exact (h (by simpa [dist_eq_norm] using hy : dist (x-y) x < r)).le
  · simpa using half_lt_self ep

end SpatialBarrier

end

/-! ### StaticPoisson -/

section

open ProbabilityTheory
open scoped NNReal

namespace SpatialBarrier

noncomputable def countMass (r : ℝ≥0) (n : ℕ) : ℝ := (poissonMeasure r).real {n}

lemma countMass_nonneg {r : ℝ≥0} {n : ℕ} : 0 ≤ countMass r n :=
  MeasureTheory.measureReal_nonneg

/-- Shift the derivative count without introducing a stochastic process. -/
theorem poissonShift (r : ℝ≥0) (f : ℕ → ℝ) (s : ℝ)
    (h : HasSum (fun n => countMass r n * f (n+1)) s) :
    HasSum (fun n => countMass r n * n * f n) ((r : ℝ) * s) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  refine (h.mul_left (r : ℝ)).congr_fun ?_
  intro n
  simp only [countMass, poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem poissonFirst (r : ℝ≥0) :
    HasSum (fun n => countMass r n * n) (r : ℝ) := by
  simpa only [mul_one] using poissonShift r (fun _ => 1) 1 (by
    simp only [mul_one]
    simpa only [countMass, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r)

theorem poissonSecond (r : ℝ≥0) :
    HasSum (fun n => countMass r n * n * ((n : ℝ) - 1)) ((r : ℝ) * r) := by
  apply poissonShift r (fun n => (n : ℝ) - 1)
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using poissonFirst r

/-- Uniform bound on all partial sums of the multiple-count curvature cost. -/
theorem poissonTail (r : ℝ≥0) (S : Finset ℕ) (hs : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S, countMass r n * ((n : ℝ) + 1)^2 ≤
      (9/2 : ℝ) * ((r : ℝ) * r) := by
  have h0 (n : ℕ) : 0 ≤ countMass r n * n * ((n : ℝ) - 1) := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact mul_nonneg (mul_nonneg countMass_nonneg (by positivity)) (by positivity)
  have up := ((poissonSecond r).summable.sum_le_tsum S (fun n _ => h0 n)).trans_eq (poissonSecond r).tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left up (by norm_num : (0 : ℝ) ≤ 9/2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hs n hn
  have hpoly : ((n : ℝ)+1)^2 ≤ 9/2 * ((n : ℝ) * (n-1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show (0 : ℝ) ≤ 7*n+1 by positivity)]
  convert! mul_le_mul_of_nonneg_left hpoly (countMass_nonneg (r := r) (n := n)) using 1
  ring

end SpatialBarrier

end

/-! ### JointCounts -/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

/-- The total in any one slot, including a slot with no donors. -/
theorem totalCountLaw (r : ι → ℝ≥0) (s : Finset ι) :
    HasLaw (fun n : ι → ℕ => ∑ i ∈ s, n i) (poissonMeasure (∑ i ∈ s, r i))
      (Measure.pi (fun i => poissonMeasure (r i))) := by
  classical
  let m := fun i => poissonMeasure (r i)
  let X := fun i (n : ι → ℕ) => n i
  have ind : iIndepFun X (Measure.pi m) :=
    iIndepFun_pi (μ := m) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h (i : ι) : HasLaw (X i) (m i) (Measure.pi m) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval m i).map_eq⟩
  suffices a : HasLaw (∑ i ∈ s, X i) (poissonMeasure (∑ i ∈ s, r i)) (Measure.pi m) by
    rw [show (fun n : ι → ℕ => ∑ i ∈ s, n i) = ∑ i ∈ s, X i by
      funext n; rw [Finset.sum_apply]]
    exact a
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨aemeasurable_const, ?_⟩
    change (Measure.pi m).map (fun _ => (0 : ℕ)) = _
    rw [Measure.map_const, measure_univ, one_smul]
    apply Measure.ext_of_singleton
    intro n
    cases n with
    | zero => simp [poissonMeasure_singleton]
    | succ n => simp [poissonMeasure_singleton]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ind.indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i) hi).symm.hasLaw_add_poissonMeasure
      (h i) ih

noncomputable def curvatureBudget (t : ℝ) (n : ℕ) : ℝ :=
  1 + (n : ℝ) / t + (9/2) * ((n : ℝ) * ((n : ℝ)-1)) / t^2

theorem curvatureBudget_nonneg {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 ≤ curvatureBudget t n := by
  cases n with
  | zero => simp [curvatureBudget]
  | succ n =>
    simp only [curvatureBudget, Nat.cast_succ, add_sub_cancel_right]
    positivity

theorem curvatureAverage (r : ℝ≥0) (t : ℝ) (ht : 0 < t) :
    Integrable (curvatureBudget t) (poissonMeasure r) ∧
    (∫ n, curvatureBudget t n ∂poissonMeasure r) =
      1 + (r : ℝ)/t + (9/2)*((r : ℝ)/t)^2 := by
  have one : HasSum (fun n => countMass r n) 1 := by
    simpa only [countMass, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have hs : HasSum (fun n => countMass r n * curvatureBudget t n)
      (1 + (r : ℝ)/t + (9/2)*((r : ℝ)/t)^2) := by
    rw [div_pow, sq (r : ℝ), ← mul_div_assoc]
    refine ((one.add ((poissonFirst r).div_const t)).add
      (((poissonSecond r).mul_left (9/2)).div_const (t^2))).congr_fun ?_
    intro n
    unfold curvatureBudget
    ring
  constructor
  · rw [integrable_poissonMeasure_iff]
    simpa only [countMass, poissonMeasure_real_singleton, Real.norm_eq_abs,
      abs_of_nonneg (curvatureBudget_nonneg ht _)] using hs.summable
  · rw [integral_poissonMeasure]
    simpa only [countMass, poissonMeasure_real_singleton, smul_eq_mul] using hs.tsum_eq

end SpatialBarrier

end

/-! ### JointShift -/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single-coordinate mass recurrence, valid also for zero rates. -/
theorem jointMassStep (r : ι → ℝ≥0) (i : ι) (n : ι → ℕ) :
    (Measure.pi (fun j => poissonMeasure (r j))).real {n + Pi.single i 1} *
      ((n i : ℝ) + 1) =
    (r i : ℝ) * (Measure.pi (fun j => poissonMeasure (r j))).real {n} := by
  have step : countMass (r i) (n i + 1) * ((n i : ℝ) + 1) =
      (r i : ℝ) * countMass (r i) (n i) := by
    simp only [countMass, poissonMeasure_real_singleton, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (n i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have mass (m : ι → ℕ) :
      (Measure.pi (fun j => poissonMeasure (r j))).real {m} =
        ∏ j, countMass (r j) (m j) := by
    simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, countMass]
  rw [mass, mass, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => countMass (r j) (n j)) (Finset.mem_univ i)]
  have same : (∏ j ∈ Finset.univ.erase i, countMass (r j) ((n + Pi.single i 1 : ι → ℕ) j)) =
      ∏ j ∈ Finset.univ.erase i, countMass (r j) (n j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [same, Pi.add_apply, Pi.single_eq_same, mul_assoc, step]
  ring

/-- All donor shifts are evaluated under the same joint law.
The observable may depend on all the other donors and slots. -/
theorem jointShift (r : ι → ℝ≥0) (i : ι) (f : (ι → ℕ) → ℝ)
    (hi : Integrable (fun n : ι → ℕ => (n i : ℝ) * f n) (Measure.pi (fun j => poissonMeasure (r j))))
    (hj : Integrable (fun n => f (n + Pi.single i 1))
      (Measure.pi (fun j => poissonMeasure (r j)))) :
    (∫ n : ι → ℕ, (n i : ℝ) * f n ∂Measure.pi (fun j => poissonMeasure (r j))) =
      (r i : ℝ) * ∫ n, f (n + Pi.single i 1) ∂Measure.pi (fun j => poissonMeasure (r j)) := by
  let ν := Measure.pi (fun j => poissonMeasure (r j))
  let T := fun n : ι → ℕ => n + Pi.single i 1
  let F := fun n : ι → ℕ => ν.real {n} • ((n i : ℝ) * f n)
  have inj : Function.Injective T := fun _ _ h => add_right_cancel h
  have cov : Function.support F ⊆ Set.range T := by
    intro n hn
    have h : n i ≠ 0 := by
      intro h
      exact hn (by simp [F,h])
    refine ⟨Function.update n i (n i - 1), ?_⟩
    ext j
    by_cases k : j = i
    · subst j
      simp [T, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
    · simp [T,k]
  rw [integral_countable hi, integral_countable hj, ← inj.tsum_eq cov, ← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only [F, T, ν, smul_eq_mul]
  rw [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one, ← mul_assoc,
    jointMassStep, mul_assoc]

end SpatialBarrier

end

/-! ### CountDerivative -/

section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

theorem countInt (r : ι → ℝ≥0) (i : ι) :
    Integrable (fun n : ι → ℕ => (n i : ℝ)) (Measure.pi (fun j => poissonMeasure (r j))) := by
  have h : Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure (r i)) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [countMass, poissonMeasure_real_singleton, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      using (poissonFirst (r i)).summable
  exact ((measurePreserving_eval (fun j => poissonMeasure (r j)) i).integrable_comp
    h.aestronglyMeasurable).mpr h

/-- Differentiate the active branch of a donor jump. A uniform bound
on the slope before multiplication by the count is sufficient. -/
theorem activeCountDerivative [DecidableEq ι] (r : ι → ℝ≥0) (i : ι)
    (F g : ℝ → (ι → ℕ) → ℝ) (b C : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 b)
    (hi : Integrable (F b) (Measure.pi (fun j => poissonMeasure (r j))))
    (bound : ∀ x ∈ s, ∀ n, ‖g x n‖ ≤ C)
    (diff : ∀ (n : ι → ℕ) x, x ∈ s → HasDerivAt (fun q => F q n) ((n i : ℝ) * g x n) x) :
    HasDerivAt (fun q => ∫ n, F q n ∂Measure.pi (fun j => poissonMeasure (r j)))
      ((r i : ℝ) * ∫ n, g b (n + Pi.single i 1) ∂Measure.pi (fun j => poissonMeasure (r j))) b := by
  let ν := Measure.pi (fun j => poissonMeasure (r j))
  have meas (f : (ι → ℕ) → ℝ) : AEStronglyMeasurable f ν :=
    (measurable_of_countable f).aestronglyMeasurable
  have hj : Integrable (fun n => g b (n + Pi.single i 1)) ν :=
    (integrable_const C).mono' (meas _) (Eventually.of_forall fun _ =>
      bound b (mem_of_mem_nhds hs) _)
  have dom : ∀ᵐ n ∂ν, ∀ x ∈ s, ‖(n i : ℝ) * g x n‖ ≤ (n i : ℝ) * C := by
    refine Eventually.of_forall fun n x hx => ?_
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (bound x hx n) (Nat.cast_nonneg _)
  obtain ⟨h, h'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun x (n : ι → ℕ) => (n i : ℝ) * g x n) hs
    (Eventually.of_forall fun q => meas (F q)) hi (meas _) dom
    ((countInt r i).mul_const C) (Eventually.of_forall diff)
  rw [← jointShift r i (g b) h hj]
  exact h'

end SpatialBarrier

end

/-! ### JointMassDerivative -/

section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace SpatialBarrier

noncomputable def priorMass (r : ℝ≥0) (n : ℕ) :=
  if n = 0 then 0 else countMass r (n-1)

theorem countMassDerivative {r : ℝ → ℝ≥0} {x d : ℝ}
    (h : HasDerivAt (fun y => (r y : ℝ)) d x) (n : ℕ) :
    HasDerivAt (fun y => countMass (r y) n)
      (d * (priorMass (r x) n - countMass (r x) n)) x := by
  unfold priorMass countMass
  simp only [poissonMeasure_real_singleton]
  cases n with
  | zero =>
    simp only [ite_true,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,zero_sub]
    convert! h.neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  | succ n =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    convert! ((h.neg.exp.mul (h.pow (n+1))).div_const ((n+1).factorial : ℝ)) using 1
    rw [Nat.factorial_succ,Nat.cast_mul]
    have a : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have b : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel,Pi.neg_apply,Pi.pow_apply]
    field_simp
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def jointMass (r : ι → ℝ≥0) (n : ι → ℕ) := ∏ i, countMass (r i) (n i)

noncomputable def priorJoint (r : ι → ℝ≥0) (n : ι → ℕ) (i : ι) :=
  (∏ j ∈ Finset.univ.erase i, countMass (r j) (n j)) * priorMass (r i) (n i)

omit [DecidableEq ι] in
theorem jointSingleton (r : ι → ℝ≥0) (n : ι → ℕ) :
    (Measure.pi (fun j => poissonMeasure (r j))).real {n} = jointMass r n := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, countMass,jointMass]

theorem priorStep (r : ι → ℝ≥0) (n : ι → ℕ) (i : ι) :
    priorJoint r (n + Pi.single i 1) i = jointMass r n := by
  unfold priorJoint jointMass
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have eq : (∏ j ∈ Finset.univ.erase i, countMass (r j) ((n + Pi.single i 1 : ι → ℕ) j)) =
      ∏ j ∈ Finset.univ.erase i, countMass (r j) (n j) := by
    exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [eq]
  simp [priorMass]

theorem jointMassDerivative {r : ℝ → ι → ℝ≥0} {x : ℝ} {d : ι → ℝ}
    (h : ∀ i, HasDerivAt (fun y => (r y i : ℝ)) (d i) x) (n : ι → ℕ) :
    HasDerivAt (fun y => jointMass (r y) n)
      (∑ i, d i * (priorJoint (r x) n i - jointMass (r x) n)) x := by
  have b := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => countMassDerivative (h i) (n i))
  convert! b using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold jointMass priorJoint
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),smul_eq_mul]
  ring

end SpatialBarrier

end

/-! ### JointSum -/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def countsLaw (r : ι → ℝ≥0) := Measure.pi fun j => poissonMeasure (r j)

instance (r : ι → ℝ≥0) : IsProbabilityMeasure (countsLaw r) := by unfold countsLaw; infer_instance

omit [DecidableEq ι] in
theorem jointSum {r : ι → ℝ≥0} {f : (ι → ℕ) → ℝ} (h : Integrable f (countsLaw r)) :
    HasSum (fun n => jointMass r n * f n) (∫ n, f n ∂countsLaw r) := by
  rw [← Measure.sum_smul_dirac (countsLaw r)] at h
  have a := hasSum_integral_measure h
  simp only [integral_smul_measure,integral_dirac,Measure.sum_smul_dirac,← measureReal_def,
    smul_eq_mul,countsLaw,jointSingleton] at a
  exact a

theorem priorSum {r : ι → ℝ≥0} {f : (ι → ℕ) → ℝ} (i : ι)
    (h : Integrable (fun n => f (n + Pi.single i 1)) (countsLaw r)) :
    HasSum (fun n => priorJoint r n i * f n) (∫ n, f (n + Pi.single i 1) ∂countsLaw r) := by
  let T : (ι → ℕ) → (ι → ℕ) := fun n => n + Pi.single i 1
  have inj : Function.Injective T := fun _ _ e => add_right_cancel e
  have cov (n : ι → ℕ) (hn : n ∉ Set.range T) : priorJoint r n i * f n = 0 := by
    by_cases z : n i = 0
    · simp [priorJoint,priorMass,z]
    exfalso
    refine hn ⟨Function.update n i (n i-1),?_⟩
    ext j
    by_cases e : j = i
    · subst j
      simp [T,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr z)]
    simp [T,e]
  apply (inj.hasSum_iff cov).mp
  exact (jointSum h).congr_fun fun n => by simp only [Function.comp_apply,T,priorStep]

omit [DecidableEq ι] in
theorem countsOne (r : ι → ℝ≥0) : HasSum (jointMass r) 1 := by
  simpa using jointSum (r := r) (integrable_const (1:ℝ))

theorem priorOne (r : ι → ℝ≥0) (i : ι) : HasSum (fun n => priorJoint r n i) 1 := by
  simpa using priorSum (r := r) (f := fun _ => 1) i (integrable_const _)

end SpatialBarrier

end

/-! ### CountTerm -/

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def countTerm (r : ι → ℝ≥0) (d : ι → ℝ)
    (A B : (ι → ℕ) → ℝ) (n : ι → ℕ) :=
  (∑ i, d i * (priorJoint r n i - jointMass r n)) * A n + jointMass r n * B n

omit [DecidableEq ι] in
theorem countBounded {r : ι → ℝ≥0} {A : (ι → ℕ) → ℝ} {C : ℝ}
    (h : ∀ n, |A n| ≤ C) : Integrable A (countsLaw r) :=
  (integrable_const C).mono' (measurable_of_countable A).aestronglyMeasurable
    (Eventually.of_forall fun n => (Real.norm_eq_abs _).trans_le (h n))

theorem countTermSum {r : ι → ℝ≥0} (d : ι → ℝ) {A B : (ι → ℕ) → ℝ}
    {C : ℝ} (h : ∀ n, |A n| ≤ C) (k : Integrable B (countsLaw r)) :
    HasSum (countTerm r d A B) ((∑ i, d i * ((∫ n, A (n + Pi.single i 1) ∂countsLaw r) -
      ∫ n, A n ∂countsLaw r)) + ∫ n, B n ∂countsLaw r) := by
  have t (i) (_ : i ∈ Finset.univ) : HasSum
      (fun n => d i * (priorJoint r n i - jointMass r n) * A n)
      (d i * ((∫ n, A (n + Pi.single i 1) ∂countsLaw r) - ∫ n, A n ∂countsLaw r)) := by
    have u := priorSum (r := r) (f := A) i (countBounded (fun n => h _))
    refine ((u.sub (jointSum (countBounded h))).mul_left (d i)).congr_fun fun n => ?_
    ring
  refine ((hasSum_sum t).add (jointSum k)).congr_fun fun n => ?_
  simp only [countTerm,Finset.sum_mul]

end SpatialBarrier

end

/-! ### JointDom -/

section

open Real ProbabilityTheory
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem countDom {r R : ℝ≥0} (h : r ≤ R) (n : ℕ) :
    countMass r n ≤ exp R * countMass R n := by
  simp only [countMass,poissonMeasure_real_singleton]
  rw [← mul_div_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg))).trans
    (pow_le_pow_left₀ r.coe_nonneg (show (r:ℝ) ≤ R from h) n)) (by positivity)

theorem priorNonneg (r : ι → ℝ≥0) (n : ι → ℕ) (i : ι) : 0 ≤ priorJoint r n i := by
  refine mul_nonneg (Finset.prod_nonneg fun _ _ => countMass_nonneg) ?_
  unfold priorMass
  split
  · exact le_rfl
  exact countMass_nonneg

omit [DecidableEq ι] in
theorem jointNonneg (r : ι → ℝ≥0) (n : ι → ℕ) : 0 ≤ jointMass r n :=
  Finset.prod_nonneg fun _ _ => countMass_nonneg

noncomputable def massFactor (R : ι → ℝ≥0) := ∏ i, exp (R i)

omit [DecidableEq ι] in
theorem jointDom {r R : ι → ℝ≥0} (h : r ≤ R) (n : ι → ℕ) :
    jointMass r n ≤ massFactor R * jointMass R n := by
  unfold massFactor jointMass
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => countMass_nonneg) (fun i _ => countDom (h i) _)

theorem priorDom {r R : ι → ℝ≥0} (h : r ≤ R) (n : ι → ℕ) (i : ι) :
    priorJoint r n i ≤ massFactor R * priorJoint R n i := by
  unfold massFactor priorJoint
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_mul_mul_comm,← Finset.prod_mul_distrib]
  have a : priorMass (r i) (n i) ≤ exp (R i) * priorMass (R i) (n i) := by
    unfold priorMass
    split
    · simp
    exact countDom (h i) _
  have b : 0 ≤ priorMass (r i) (n i) := by
    unfold priorMass
    split
    · exact le_rfl
    exact countMass_nonneg
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => countMass_nonneg)
    (fun j _ => countDom (h j) _)) a b
      (Finset.prod_nonneg fun _ _ => mul_nonneg (exp_pos _).le countMass_nonneg)

end SpatialBarrier

end

/-! ### CountEnvelope -/

section

open MeasureTheory
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def countEnvelope (R : ι → ℝ≥0) (M : ι → ℝ)
    (C : ℝ) (W : (ι → ℕ) → ℝ) (n : ι → ℕ) :=
  (∑ i, M i * (massFactor R * (priorJoint R n i + jointMass R n))) * C +
    massFactor R * (jointMass R n * W n)

theorem countEnvelopeSum {R : ι → ℝ≥0} (M : ι → ℝ)
    (C : ℝ) {W : (ι → ℕ) → ℝ} (k : Integrable W (countsLaw R)) :
    Summable (countEnvelope R M C W) := by
  have s (i : ι) (_ : i ∈ Finset.univ) := (((priorOne R i).add (countsOne R)).mul_left
    (massFactor R)).mul_left (M i)
  exact (((hasSum_sum s).mul_right C).add ((jointSum k).mul_left (massFactor R))).summable

theorem countTermBound {r R : ι → ℝ≥0} {M d : ι → ℝ} {A B W : (ι → ℕ) → ℝ} {C : ℝ}
    (le : r ≤ R) (dd : ∀ i, |d i| ≤ M i) (a : ∀ n, |A n| ≤ C)
    (b : ∀ n, |B n| ≤ W n) (n : ι → ℕ) :
    ‖countTerm r d A B n‖ ≤ countEnvelope R M C W n := by
  have q := (jointNonneg r n).trans (jointDom le n)
  unfold countTerm countEnvelope
  rw [Real.norm_eq_abs,← mul_assoc (massFactor R) (jointMass R n) (W n)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have l : |∑ i, d i * (priorJoint r n i - jointMass r n)| ≤
        ∑ i, M i * (massFactor R * (priorJoint R n i + jointMass R n)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul,mul_add]
      refine mul_le_mul (dd i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (dd i))
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (priorNonneg _ _ _),abs_of_nonneg (jointNonneg _ _)]
      exact add_le_add (priorDom le n i) (jointDom le n)
    exact mul_le_mul l (a n) (abs_nonneg _) ((abs_nonneg _).trans l)
  rw [abs_mul,abs_of_nonneg (jointNonneg _ _)]
  exact mul_le_mul (jointDom le n) (b n) (abs_nonneg _) q

end SpatialBarrier

end

/-! ### VaryingCounts -/

section

open MeasureTheory Filter Set
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem varyingCounts {r : ℝ → ι → ℝ≥0} {d : ℝ → ι → ℝ}
    {A B : ℝ → (ι → ℕ) → ℝ} {x C : ℝ} {R : ι → ℝ≥0}
    {M : ι → ℝ} {W : (ι → ℕ) → ℝ} {s : Set ℝ}
    (op : IsOpen s) (conn : IsPreconnected s) (p : x ∈ s)
    (dr : ∀ y ∈ s, ∀ i, HasDerivAt (fun z => (r z i : ℝ)) (d y i) y)
    (da : ∀ y ∈ s, ∀ n, HasDerivAt (fun z => A z n) (B y n) y)
    (le : ∀ y ∈ s, r y ≤ R) (dd : ∀ y ∈ s, ∀ i, |d y i| ≤ M i)
    (a : ∀ y ∈ s, ∀ n, |A y n| ≤ C) (b : ∀ y ∈ s, ∀ n, |B y n| ≤ W n)
    (k : Integrable W (countsLaw R)) (bi : Integrable (B x) (countsLaw (r x))) :
    HasDerivAt (fun y => ∫ n, A y n ∂countsLaw (r y))
      ((∑ i, d x i * ((∫ n, A x (n + Pi.single i 1) ∂countsLaw (r x)) -
        ∫ n, A x n ∂countsLaw (r x))) + ∫ n, B x n ∂countsLaw (r x)) x := by
  let F := fun n y => jointMass (r y) n * A y n
  let H := fun n y => countTerm (r y) (d y) (A y) (B y) n
  have h (n) (y) (hy : y ∈ s) : HasDerivAt (F n) (H n y) y :=
    (jointMassDerivative (r := r) (dr y hy) n).mul (da y hy n)
  have z (y) (hy : y ∈ s) := jointSum (r := r y) (countBounded (a y hy))
  have der := hasDerivAt_tsum_of_isPreconnected (countEnvelopeSum M C k) op conn h
    (fun n y hy => countTermBound (le y hy) (dd y hy) (a y hy) (b y hy) n)
    p (z x p).summable p
  rw [← (countTermSum (d x) (a x p) bi).tsum_eq]
  exact der.congr_of_eventuallyEq (Eventually.mono (op.mem_nhds p) fun y hy => (z y hy).tsum_eq.symm)

end SpatialBarrier

end
