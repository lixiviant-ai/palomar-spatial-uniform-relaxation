module

/- Adapted from spatial-global-attractor, Spatial/Part04.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring
public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.SelectorCounts

@[expose] public section

/-! ### FrozenMoves -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι) {a t : ℝ}

noncomputable def smallMove (a : ℝ) (v : ι → ℝ) (i : ι) :=
  if S.b i < S.B i*a^2 ∧ S.b i ≤ S.K i*S.x (S.slot i)*a then S.w i*v i else 0

noncomputable def largeMove (a : ℝ) (v : ι → ℝ) (i : ι) :=
  if S.b i < S.B i*a^2 ∧ S.K i*S.x (S.slot i)*a < S.b i then v i/(S.P i*a) else 0

noncomputable def yMove (a : ℝ) (m : ι → ℕ) (i : ι) :=
  if S.K i*S.x (S.slot i)*a < fullCap (S.B i) (S.b i) a then
    S.w i*S.K i*a-(m i : ℝ)*(S.K i/S.P i) else 0

theorem largeMoveRate (a : ℝ) (v d : ι → ℝ) (i : ι) :
    S.largeMove a (fun j => d j*v j) i = d i*S.largeMove a v i := by
  unfold largeMove
  split <;> simp [mul_div_assoc]

variable [Fintype ι]

theorem cloudCover (p : 0 < a) (m : ι → ℕ) (i : ι) (q : 0 < m i) :
    S.x (S.slot i)+S.sizeAt a S.x S.b i ≤ S.cloud a S.x S.b m (S.slot i) := by
  have e (j) := S.partsPos p S.pos S.bp j
  let f := fun j => (S.baseAt a S.x S.b j + m j*S.sizeAt a S.x S.b j)*
    (Pi.single (S.slot j) 1 : Fin n → ℝ) (S.slot i)
  have h (j) (_ : j ∈ Finset.univ) : 0 ≤ f j := by
    refine mul_nonneg (add_nonneg (e j).1 (mul_nonneg (by positivity) (e j).2)) ?_
    simp [Pi.single_apply]
    split <;> norm_num
  simp only [cloud,jumpPoint,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine add_le_add le_rfl (le_trans ?_ (Finset.single_le_sum h (Finset.mem_univ i)))
  unfold f
  rw [Pi.single_eq_same,mul_one]
  exact (le_mul_of_one_le_left (e i).2 (by exact_mod_cast (show 1 ≤ m i from q))).trans
    (le_add_of_nonneg_left (e i).1)

theorem countCover (tp : 0 < t) (lo : t ≤ a) (hi : a ≤ 2*t)
    (m : ι → ℕ) (i : ι) (q : 0 < m i) (uncap : S.b i < S.B i*a^2) :
    S.b i ≤ 2*(S.K i+S.P i)*t*S.cloud a S.x S.b m (S.slot i) := by
  let j := S.sizeAt a S.x S.b i
  have ap := tp.trans_le lo
  have d : S.b i ≤ S.K i*S.x (S.slot i)*a+j*(S.P i*a) := by
    unfold j sizeAt jumpSize
    rw [div_mul_cancel₀ _ (mul_pos (S.pp i) ap).ne']
    have z : shortCap (S.B i) (S.b i) (S.K i) (S.x (S.slot i)) a ≤
        S.K i*S.x (S.slot i)*a := min_le_right _ _
    rw [show fullCap (S.B i) (S.b i) a = S.b i from min_eq_left uncap.le]
    linarith
  have u := S.kp i
  have v := S.pp i
  have x := S.pos (S.slot i)
  have y : 0 ≤ j := (S.partsPos ap S.pos S.bp i).2
  have c : S.x (S.slot i)+j ≤ S.cloud a S.x S.b m (S.slot i) := S.cloudCover ap m i q
  linarith only [d,mul_le_mul_of_nonneg_left hi
    (show 0 ≤ S.K i*S.x (S.slot i)+j*S.P i by positivity),
    mul_le_mul_of_nonneg_left c (show 0 ≤ (S.K i+S.P i)*t by positivity),
    show 0 ≤ S.K i*t*j by positivity,show 0 ≤ S.P i*t*S.x (S.slot i) by positivity]

end SpatialBarrier.Frame.ScaleData

end

/-! ### MoveCost -/

section

namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι) {a t h D H : ℝ}

noncomputable def moveCost (D H : ℝ) (i : ι) :=
  ((S.w i)^2+1/(S.P i)^2)*(2*(S.K i+S.P i)*D*H)

omit [Fintype ι] in
theorem moveNonneg (dp : 0 ≤ D) (up : 0 ≤ H) (i : ι) : 0 ≤ S.moveCost D H i := by
  have k := S.kp i
  have p := S.pp i
  unfold moveCost
  positivity

theorem moveBounds (tp : 0 < t) (lo : t ≤ a) (hi : a ≤ 2*t)
    (hp : 0 ≤ h) (dp : 0 ≤ D) (up : 0 ≤ H) (m : ι → ℕ) (v : ι → ℝ) (i : ι)
    (budget : h*t*S.cloud a S.x S.b m (S.slot i) ≤ H) (rate : (v i)^2 ≤ D*S.b i) :
    h*(S.smallMove a v i)^2 ≤ S.moveCost D H i ∧
      (0 < m i → h*(S.largeMove a v i)^2 ≤ S.moveCost D H i/t^2) := by
  let Y := S.cloud a S.x S.b m (S.slot i)
  let Z := 2*(S.K i+S.P i)*D*H
  have ap := tp.trans_le lo
  have k := S.kp i
  have p := S.pp i
  have x := S.pos (S.slot i)
  have zp : 0 ≤ Z := by unfold Z; positivity
  have cp := S.moveNonneg dp up i
  have f (u : S.b i ≤ 2*(S.K i+S.P i)*t*Y) : h*(v i)^2 ≤ Z := by
    change h*t*Y ≤ H at budget
    unfold Z
    linarith only [mul_le_mul_of_nonneg_left rate hp,
      mul_le_mul_of_nonneg_left u (mul_nonneg hp dp),
      mul_le_mul_of_nonneg_left budget (show 0 ≤ 2*(S.K i+S.P i)*D by positivity)]
  constructor
  · unfold smallMove
    split
    next q =>
      have e : S.x (S.slot i) ≤ Y := (S.cloudPos ap S.pos S.bp m).1 _
      have b : S.b i ≤ 2*(S.K i+S.P i)*t*Y := by
        linarith only [q.2,mul_le_mul_of_nonneg_left hi (mul_nonneg k x.le),
          mul_le_mul_of_nonneg_left e (show 0 ≤ (S.K i+S.P i)*t by positivity),
          show 0 ≤ S.P i*t*S.x (S.slot i) by positivity]
      rw [mul_pow,mul_left_comm]
      exact mul_le_mul (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(S.P i)^2))
        (f b) (by positivity) (by positivity)
    simpa using! cp
  intro q
  unfold largeMove
  split
  next g =>
    have y := f (S.countCover tp lo hi m i q g.1)
    rw [div_pow,mul_pow,← mul_div_assoc]
    calc
      _ ≤ Z / ((S.P i)^2*t^2) :=
        (div_le_div_of_nonneg_right y (by positivity)).trans (div_le_div_of_nonneg_left zp (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le lo 2) (sq_nonneg _)))
      _ = (1/(S.P i)^2)*Z/t^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (sq_nonneg _)) zp) (sq_nonneg _)
  simpa using! div_nonneg cp (sq_nonneg t)

end SpatialBarrier.Frame.ScaleData

end

/-! ### YMove -/

section

namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι) {a t h D H : ℝ}

noncomputable def yCoeff (s : Finset ι) (a : ℝ) (m : ι → ℕ) :=
  1+∑ i ∈ s, S.yMove a m i

noncomputable def yCost (s : Finset ι) :=
  1+∑ i ∈ s, (2*S.w i*S.K i+S.K i/S.P i)

noncomputable def allMoves (s : Finset ι) (D H : ℝ) :=
  ∑ i ∈ s, S.moveCost D H i

omit [Fintype ι] in
theorem yCoeffBound (ap : 0 < a) (hi : a ≤ 2) (s : Finset ι) (m : ι → ℕ) :
    |S.yCoeff s a m| ≤ S.yCost s*(((∑ i ∈ s, m i : ℕ) : ℝ)+1) := by
  let N : ℝ := ∑ i ∈ s, (m i : ℝ)
  have np : 0 ≤ N := by unfold N; positivity
  have f (i) (b : i ∈ s) :
      |S.yMove a m i| ≤ (2*S.w i*S.K i+S.K i/S.P i)*(N+1) := by
    have w := S.wp i
    have k := S.kp i
    have p := S.pp i
    have l : (m i : ℝ) ≤ N := Finset.single_le_sum (fun i _ => Nat.cast_nonneg _) b
    unfold yMove
    split
    · refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ S.w i*S.K i*a),
        abs_of_nonneg (by positivity : 0 ≤ (m i : ℝ)*(S.K i/S.P i))]
      linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg w k),
        mul_le_mul_of_nonneg_right l (div_nonneg k p.le),div_nonneg k p.le,
        mul_nonneg (mul_nonneg w k) np]
    rw [abs_zero]; positivity
  unfold yCoeff yCost
  rw [Nat.cast_sum,add_mul,one_mul,Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum f)))
  rw [abs_one]
  exact le_add_of_nonneg_left np

theorem smallSum (s : Finset ι) (tp : 0 < t) (lo : t ≤ a) (hi : a ≤ 2*t)
    (hp : 0 ≤ h) (dp : 0 ≤ D) (up : 0 ≤ H) (m : ι → ℕ) (v : ι → ℝ)
    (budget : ∀ i ∈ s, h*t*S.cloud a S.x S.b m (S.slot i) ≤ H)
    (rate : ∀ i ∈ s, (v i)^2 ≤ D*S.b i) :
    h*(∑ i ∈ s, S.smallMove a v i)^2 ≤ (s.card : ℝ)^2*S.allMoves s D H := by
  have f (i) (b : i ∈ s) (_ : 0 < (1:ℕ)) :
      h*(S.smallMove a v i)^2 ≤ S.allMoves s D H :=
    (S.moveBounds tp lo hi hp dp up m v i (budget i b) (rate i b)).1.trans
      (Finset.single_le_sum (fun j _ => S.moveNonneg dp up j) b)
  simpa [countPair] using! countPairSq (m := fun _ => 1) hp (S.smallMove a v) f

noncomputable def rowCost (s : Finset ι) (D H : ℝ) :=
  4*((S.yCost s)^2*(D*H) + (s.card : ℝ)^2*S.allMoves s D H + S.allMoves s D H)

noncomputable def remainderMove (s : Finset ι) (a : ℝ) (m : ι → ℕ) (r : ℝ) (v : ι → ℝ) :=
  S.yCoeff s a m*r + ∑ i ∈ s, S.smallMove a v i

theorem rowTerms (s : Finset ι) (k : Fin n) (slot : ∀ i ∈ s, S.slot i = k)
    (tp : 0 < t) (tu : t ≤ 1) (lo : t ≤ a) (hi : a ≤ 2*t)
    (hp : 0 ≤ h) (dp : 0 ≤ D) (up : 0 ≤ H) (m : ι → ℕ) (v : ι → ℝ) (x r : ℝ)
    (budget : h*t*S.cloud a S.x S.b m k ≤ H)
    (rate : ∀ i ∈ s, (v i)^2 ≤ D*S.b i) (xp : x^2 ≤ D*S.x k)
    (rp : r^2 ≤ D*t*S.x k) :
    0 ≤ S.rowCost s D H ∧
    h*(S.yCoeff s a m*x)^2 ≤ S.rowCost s D H*((((∑ i ∈ s, m i : ℕ) : ℝ)+1)^2/t) ∧
    h*(S.remainderMove s a m r v)^2 ≤ S.rowCost s D H*(((∑ i ∈ s, m i : ℕ) : ℝ)+1)^2 ∧
    ∀ i ∈ s, 0 < m i → h*(S.largeMove a v i)^2 ≤ S.rowCost s D H/t^2 := by
  let z : ℝ := ((∑ i ∈ s, m i : ℕ) : ℝ)+1
  let Y := (S.yCost s)^2*(D*H)
  let M := S.allMoves s D H
  let B := (s.card : ℝ)^2*M
  let A := Y+B+M
  have yp : 0 ≤ Y := by unfold Y; positivity
  have mp : 0 ≤ M := Finset.sum_nonneg fun i _ => S.moveNonneg dp up i
  have bp : 0 ≤ B := by unfold B; positivity
  have ap : 0 ≤ A := by unfold A; positivity
  have y : Y ≤ A := by unfold A; linarith
  have b : B ≤ A := by unfold A; linarith
  have p := tp.trans_le lo
  have j := (S.cloudPos p S.pos S.bp m).1 k
  have g : h*t*S.x k ≤ H :=
    (mul_le_mul_of_nonneg_left j (mul_nonneg hp tp.le)).trans budget
  have q : (S.yCoeff s a m)^2 ≤ (S.yCost s)^2*z^2 := by
    rw [← mul_pow]
    exact sq_le_sq.mpr ((S.yCoeffBound p (by linarith) s m).trans (le_abs_self _))
  have h1 : h*t*x^2 ≤ D*H := by
    linarith only [mul_le_mul_of_nonneg_left g dp,mul_le_mul_of_nonneg_left xp (mul_nonneg hp tp.le)]
  have h2 : h*r^2 ≤ D*H := by
    linarith only [mul_le_mul_of_nonneg_left g dp,mul_le_mul_of_nonneg_left rp hp]
  have d (i) (u : i ∈ s) : h*t*S.cloud a S.x S.b m (S.slot i) ≤ H := by
    rw [slot i u]; exact budget
  change 0 ≤ 4*A ∧ _ ≤ 4*A*(z^2/t) ∧ _ ≤ 4*A*z^2 ∧ ∀ i ∈ s, 0 < m i → _ ≤ 4*A/t^2
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ tp,mul_pow]
    have u := mul_le_mul q h1 (by positivity) (by positivity)
    have e := mul_le_mul_of_nonneg_right (show Y ≤ 4*A by linarith) (sq_nonneg z)
    unfold Y at e
    linarith only [u,e]
  · have u : h*(S.yCoeff s a m*r)^2 ≤ A*z^2 := by
      rw [mul_pow]
      have e := mul_le_mul_of_nonneg_right y (sq_nonneg z)
      unfold Y at e
      linarith only [e,mul_le_mul q h2 (by positivity) (by positivity)]
    have f : 1 ≤ z := by unfold z; exact le_add_of_nonneg_left (by positivity)
    have l := S.smallSum s tp lo hi hp dp up m v d rate
    exact (addMixed hp u (l.trans (b.trans (le_mul_of_one_le_right ap (by nlinarith))))).trans_eq
      (by ring)
  intro i u mi
  have l : S.moveCost D H i ≤ M :=
    Finset.single_le_sum (fun j _ => S.moveNonneg dp up j) u
  have e : M ≤ A := by unfold A; linarith
  exact ((S.moveBounds tp lo hi hp dp up m v i (d i u) (rate i u)).2 mi).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

end SpatialBarrier.Frame.ScaleData

end

/-! ### ZeroCloud -/

section

open MeasureTheory Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : ι → ℝ}

omit [DecidableEq ι] in
theorem zeroCloud (q : x ∈ positiveCone (Fin n)) (p : 0 < a) (k : Fin n) :
    S.cloud a x b 0 k ≤ (1+∑ i, S.w i*S.K i*a)*x k := by
  simp only [cloud,jumpPoint,Pi.zero_apply,Nat.cast_zero,zero_mul,add_zero,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,add_mul,one_mul,Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  by_cases e : k = S.slot i
  · rw [e,Pi.single_eq_same,mul_one]
    have z : shortCap (S.B i) (b i) (S.K i) (x (S.slot i)) a ≤ S.K i*x (S.slot i)*a :=
      min_le_right _ _
    unfold baseAt basePart
    exact (mul_le_mul_of_nonneg_left z (S.wp i)).trans_eq (by ring)
  rw [Pi.single_eq_of_ne e,mul_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) p.le) (q k).le

theorem ownLog (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (s : SupportsCone G) (k : Fin n)
    (small : (∑ i, S.w i*S.K i*a) ≤ 1)
    (err : |S.priceAt G a x b k 0 + log (S.cloud a x b 0 k)| ≤ L) :
    exp (-(∑ i, (S.r a i : ℝ))) * (-log (x k) - log 2 - L) ≤ S.ownSlope G a x b k := by
  have mass : jointMass (S.r a) 0 = exp (-(∑ i, (S.r a i : ℝ))) := by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    simp [jointMass,countMass,ProbabilityTheory.poissonMeasure_real_singleton]
  have h := (S.ownRange p q u g s k).1
  rw [mass] at h
  have e : S.cloud a x b 0 k ≤ 2*x k := (S.zeroCloud q p k).trans
    (mul_le_mul_of_nonneg_right (by linarith) (q k).le)
  have l := log_le_log ((S.cloudPos p q u 0).2 k) e
  rw [log_mul (by norm_num) (q k).ne'] at l
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [l,(abs_le.mp err).1])
    (exp_pos _).le) h

end SpatialBarrier.Frame.ScaleData

end

/-! ### ZeroGap -/

section

open MeasureTheory Real
open scoped NNReal
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] {C : ℝ} {F : (ι → ℕ) → ℝ}

theorem zeroGap (r : ι → ℝ≥0) (h : ∀ m, F m ∈ Set.Icc 0 C) :
    |(∫ m, F m ∂countsLaw r) - F 0| ≤ (∑ i, (r i : ℝ))*C := by
  have hi := countBounded (r := r) (fun m => (abs_of_nonneg (h m).1).trans_le (h m).2)
  have mass : 1 - (∑ i, (r i : ℝ)) ≤ jointMass r 0 := by
    have e : jointMass r 0 = exp (-(∑ i, (r i : ℝ))) := by
      rw [← Finset.sum_neg_distrib,Real.exp_sum]
      simp [jointMass,countMass,ProbabilityTheory.poissonMeasure_real_singleton]
    rw [e,sub_eq_add_neg,add_comm]
    exact add_one_le_exp _
  have lo (g : (ι → ℕ) → ℝ) (p : ∀ m, 0 ≤ g m) (u : g 0 ≤ C)
      (z : Integrable g (countsLaw r)) :
      g 0 - (∑ i, (r i : ℝ))*C ≤ ∫ m, g m ∂countsLaw r := by
    have a := ((jointSum z).summable.le_tsum 0
      (fun m _ => mul_nonneg (jointNonneg _ _) (p m))).trans_eq (jointSum z).tsum_eq
    have v := mul_le_mul_of_nonneg_left u
      (show 0 ≤ ∑ i, (r i : ℝ) from Finset.sum_nonneg fun i _ => (r i).coe_nonneg)
    linarith only [v,a,mul_le_mul_of_nonneg_right mass (p 0)]
  have l := lo F (fun m => (h m).1) (h 0).2 hi
  have u := lo (fun m => C-F m) (fun m => sub_nonneg.mpr (h m).2)
    (sub_le_self _ (h 0).1) ((integrable_const _).sub hi)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at u
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩

end SpatialBarrier

end

/-! ### RelativePrice -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {H R : ℝ}

theorem relativePrice (p : x ∈ positiveCone (Fin n)) (k : Fin n) (l : x ≤ y)
    (u : ∀ j, y j ≤ (1+R)*x j) (rp : 0 ≤ R)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v, x ≤ v → v ≤ y → WeightedHessian G v H) :
    |ScaleData.slopeField G k y - ScaleData.slopeField G k x| ≤ n*(R*H) := by
  let w := y-x
  have wp : 0 ≤ w := sub_nonneg.mpr l
  let z : ℝ → Fin n → ℝ := fun r => x + r • w
  have lo (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) : x ≤ z r :=
    le_add_of_nonneg_right (smul_nonneg h.1 wp)
  have hi (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) : z r ≤ y := by
    intro j
    change x j + r*w j ≤ y j
    have z0 : x j + w j = y j := by simp [w]
    exact (add_le_add le_rfl (mul_le_of_le_one_left (wp j) h.2)).trans_eq z0
  let T := ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : Fin n → ℝ)
  let A := fun r => T.comp (fderiv ℝ (fderiv ℝ G) (z r))
  let f := fun r => ScaleData.slopeField G k (z r)
  have d (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) : HasDerivAt f (A r w) r := by
    have q : z r ∈ positiveCone (Fin n) := fun j => (p j).trans_le (lo r h j)
    have g : ContDiffAt ℝ 1 (fderiv ℝ G) (z r) := (c _ q).fderiv_right (by decide)
    have v : HasDerivAt z w r := by
      simpa [z] using! (((hasDerivAt_id' r).smul_const w).const_add x)
    exact T.hasFDerivAt.comp_hasDerivAt r
      ((g.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r v)
  obtain ⟨r,h,e⟩ := exists_hasDerivAt_eq_slope f (fun r => A r w) zero_lt_one
    (fun r hr => (d r hr).continuousAt.continuousWithinAt) (fun r hr => d r (Ioo_subset_Icc_self hr))
  have hr := Ioo_subset_Icc_self h
  have one : z 1 = y := by simp [z,w]
  have zero : z 0 = x := by simp [z]
  simp only [f,one,zero,sub_zero,div_one] at e
  rw [← e,sumPrice]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  suffices a : ∀ j, |partialPrice (A r) j * w j| ≤ R*H by
    simpa using! Finset.sum_le_sum (s := Finset.univ) (fun j _ => a j)
  intro j
  have m : w j ≤ R*max (z r j) (z r k) := by
    have v := mul_le_mul_of_nonneg_left ((lo r hr j).trans (le_max_left _ (z r k))) rp
    change y j - x j ≤ _
    linarith only [u j,v]
  rw [abs_mul,abs_of_nonneg (wp j),mul_comm]
  apply (mul_le_mul_of_nonneg_right m (abs_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b _ (lo r hr) (hi r hr) j k) rp

end SpatialBarrier.Frame

end

/-! ### OwnError -/

section

open Real Set MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a L D H : ℝ}

noncomputable def referenceError (a L H : ℝ) (k : Fin n) :=
  a*((∑ i, S.w i*(S.K i+S.P i))*(L+2-log (min (S.x k) 1)) +
    n*((∑ i, S.w i*S.K i)*H))

theorem ownError (p : 0 < a) (k : Fin n)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D)
    (b : ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H) :
    |S.ownSlope G a S.x S.b k - slopeField G k S.x| ≤ S.referenceError a L H k := by
  let C := L+2-log (min (S.x k) 1)
  let R := ∑ i, S.w i*S.K i*a
  have np := S.priceRange p S.pos S.bp g k
  have cp : 0 ≤ C := (np 0).1.trans (np 0).2
  have z := S.cloudPos p S.pos S.bp 0
  have r : 0 ≤ R := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) p.le
  have e := relativePrice S.pos k z.1 (S.zeroCloud (b := S.b) S.pos p) r c b
  have f : |S.meanPrice G a S.x S.b k - S.priceAt G a S.x S.b k 0| ≤
      (∑ i, (S.r a i : ℝ))*C := zeroGap _ np
  have upper : S.meanPrice G a S.x S.b k ≤ C := by
    have i := countBounded (r := S.r a) (fun m => (abs_of_nonneg (np m).1).trans_le (np m).2)
    simpa [meanPrice] using! integral_mono i (integrable_const _) (fun m => (np m).2)
  have diff : |S.ownSlope G a S.x S.b k - S.meanPrice G a S.x S.b k| ≤ R*C := by
    rw [ownSlope,add_sub_cancel_left]
    unfold R
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have w := mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) p.le
    have h := S.movedRange p S.pos S.bp g s i
    by_cases l : S.slot i = k
    · have hi := (sub_le_self (S.meanPrice G a S.x S.b (S.slot i)) h.1).trans
        (show S.meanPrice G a S.x S.b (S.slot i) ≤ C by rwa [l])
      rw [show (Pi.single k 1 : Fin n → ℝ) (S.slot i) = 1 by rw [l,Pi.single_eq_same],
        one_mul,abs_mul,abs_of_nonneg w,abs_of_nonneg (sub_nonneg.mpr h.2.1)]
      exact mul_le_mul_of_nonneg_left hi w
    rw [Pi.single_eq_of_ne l,zero_mul,abs_zero]
    exact mul_nonneg w cp
  have rate (i) : (S.r a i : ℝ) = S.w i*S.P i*a :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (S.wp i) (S.pp i).le) p.le)
  have split : S.referenceError a L H k = R*C + ((∑ i, (S.r a i : ℝ))*C + n*(R*H)) := by
    unfold referenceError R C
    simp only [rate,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  rw [split]
  exact (abs_sub_le _ (S.meanPrice G a S.x S.b k) _).trans
    (add_le_add diff ((abs_sub_le _ (S.priceAt G a S.x S.b k 0) _).trans (add_le_add f e)))

end SpatialBarrier.Frame.ScaleData

end

/-! ### DonorControl -/

section

open Real
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a L D : ℝ}

noncomputable def donorFloor (i : ι) :=
  min (S.b i/(S.K i+S.P i)) 1

theorem shiftFloor (p : 0 < a) (au : a ≤ 1) (i : ι) (low : S.b i ≤ S.B i*a^2) :
    S.donorFloor i ≤ S.x (S.slot i) + S.j a i := by
  have k := S.kp i
  have pp := S.pp i
  apply (min_le_left _ _).trans
  rw [div_le_iff₀ (show 0 < S.K i+S.P i by positivity)]
  have z : S.short a i + S.j a i*(S.P i*a) = S.b i := by
    rw [j,jumpSize,div_mul_cancel₀ _ (mul_pos pp p).ne']
    change S.short a i + (fullCap _ _ _ - S.short a i) = _
    rw [add_comm,sub_add_cancel]
    exact min_eq_left low
  have h : S.short a i ≤ S.K i*S.x (S.slot i)*a := min_le_right _ _
  have jp : 0 ≤ S.j a i :=
    div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (mul_pos pp p).le
  have xp := S.pos (S.slot i)
  linarith only [z,h,mul_le_mul_of_nonneg_left au (mul_nonneg k xp.le),
    mul_le_mul_of_nonneg_left au (mul_nonneg jp pp.le),mul_nonneg xp.le pp.le,mul_nonneg jp k]

noncomputable def shiftedField (G : (Fin n → ℝ) → ℝ) (a : ℝ) (i : ι) (v : Fin n → ℝ) :=
  slopeField G (S.slot i) (stepPoint v (S.slot i) (S.j a i))

theorem donorControl (p : 0 < a) (au : a ≤ 1) (i : ι) (low : S.b i ≤ S.B i*a^2)
    (bp : 0 < S.b i) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D) :
    S.SlotControl (S.slot i) (S.shiftedField G a i) (L+2-log (S.donorFloor i)) D := by
  intro v hv
  let k := S.slot i
  let r := S.j a i
  have rp : 0 ≤ r := div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (mul_pos (S.pp i) p).le
  have e : S.x ≤ stepPoint v k r := hv.trans (le_add_of_nonneg_right
    (smul_nonneg rp (fun l => by simp [Pi.single_apply]; split <;> norm_num)))
  have q : stepPoint v k r ∈ positiveCone (Fin n) := fun l => (S.pos l).trans_le (e l)
  have d : HasFDerivAt (fun x => stepPoint x k r) (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v :=
    (hasFDerivAt_id v).add_const (r • (Pi.single k 1 : Fin n → ℝ))
  have h := S.priceControl k c b _ e
  have t := h.2.1.hasFDerivAt.comp v d
  refine ⟨?_,t.differentiableAt,?_⟩
  · have u := b _ q
    have tp := lt_min (div_pos bp (add_pos_of_nonneg_of_pos (S.kp i) (S.pp i))) one_pos
    exact (abs_of_nonneg (u.1 k).1).trans_le (u.above tp (min_le_right _ _) k
      (by rw [stepDiag]; exact (S.shiftFloor p au i low).trans (add_le_add (hv k) le_rfl)))
  erw [t.fderiv]
  exact h.2.2

end SpatialBarrier.Frame.ScaleData

end

/-! ### DonorDerivative -/

section

open MeasureTheory Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a L D A : ℝ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {b : ι → ℝ}

theorem donorDerivative (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (g : RayControl G L D) (s : SupportsCone G) (bound : ∀ v, |G v| ≤ A)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (k : Fin n)
    (i : ι) (pos : 0 < b i) (ne : b i ≠ S.B i*a^2) :
    HasDerivAt (fun r : ℝ => S.valueAt G a x (b + r • Pi.single i 1))
      (S.donorSlope G a x b i) 0 := by
  let d := fun r : ℝ => b + r • (Pi.single i 1 : ι → ℝ)
  have cx : ContinuousAt d 0 := by unfold d; fun_prop
  have eq : d 0 = b := by simp [d]
  have ci : ContinuousAt (fun r => d r i) 0 := (continuous_apply i).continuousAt.comp cx
  have good : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, 0 ≤ d r j := by
    filter_upwards [ci.eventually (lt_mem_nhds (show 0 < d 0 i by rwa [eq]))] with r hr j
    by_cases l : j = i
    · exact l.symm ▸ le_of_lt hr
    simpa [d,l] using! u j
  have pc := S.priceContinuous (x := fun _ => x) p q good continuousAt_const cx g c
    (S.slot i) (fun m => m + Pi.single i 1)
  have h : ContinuousAt (fun r => S.donorSlope G a x (d r) i) 0 := by
    rcases lt_or_gt_of_ne ne with l|l
    · have ev := ci.eventually (gt_mem_nhds (show d 0 i < S.B i*a^2 by rwa [eq]))
      apply (show ContinuousAt (fun r => S.w i*S.movedPrice G a x (d r) i) 0 from
        continuousAt_const.mul pc).congr
      filter_upwards [ev] with r hr
      simp [donorSlope,le_of_lt hr]
    have ev := ci.eventually (lt_mem_nhds (show S.B i*a^2 < d 0 i by rwa [eq]))
    apply (show ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 from continuousAt_const).congr
    filter_upwards [ev] with r hr
    simp [donorSlope,not_le.mpr hr]
  have e (r t : ℝ) (hr : ∀ j, 0 ≤ d r j) (ht : ∀ j, 0 ≤ d t j) :
      S.valueAt G a x (d r) - S.valueAt G a x (d t) ≤ (r-t)*S.donorSlope G a x (d t) i := by
    have z := S.cloudTangent p q ht g s bound k q hr (t := 0) (by simp)
    rw [zero_mul,zero_add,Finset.sum_eq_single i] at z
    · simpa [d] using! z
    · intro j _ l
      simp [d,l]
    simp
  have z : HasDerivAt (fun r => S.valueAt G a x (d r)) (S.donorSlope G a x (d 0) i) 0 :=
    supportingDerivative (g := fun r => S.donorSlope G a x (d r) i) h (good.mono fun r hr =>
      ⟨e r 0 hr good.self_of_nhds,e 0 r good.self_of_nhds hr⟩)
  rw [eq] at z
  exact z

end SpatialBarrier.Frame.ScaleData

end

/-! ### DonorMixed -/

section

open MeasureTheory Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D A : ℝ} {w d : ℝ → ι → ℝ}

noncomputable def liveDonor (G : (Fin n → ℝ) → ℝ) (a : ℝ) (i : ι) (w : ι → ℝ) :=
  if S.b i ≤ S.B i*a^2 then w i*S.shifted (S.shiftedField G a i) a id w else 0

theorem liveDonor_eq [DecidableEq ι] (G : (Fin n → ℝ) → ℝ) (a : ℝ) (i : ι) :
    S.liveDonor G a i S.w = S.donorSlope G a S.x S.b i := by
  unfold liveDonor donorSlope
  split
  · congr 1
    unfold shifted movedPrice
    apply integral_congr_ae
    refine Eventually.of_forall fun m => ?_
    unfold priceAt cloud
    simp only [jumpShift]
    rfl
  rfl

theorem donorMixed (p : 0 < a) (au : a ≤ 1) (i : ι) (bp : 0 < S.b i)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D)
    (cd : ∀ j, ContinuousAt (fun r => d r j) t)
    (hw : ∀ᶠ r in 𝓝 t, (∀ j, 0 ≤ w r j ∧ HasDerivAt (fun u => w u j) (d r j) r) ∧
      (∀ j, S.slot j ≠ S.slot i → d r j = 0)) :
    DifferentiableAt ℝ (fun r => S.liveDonor G a i (w r)) t ∧
    |deriv (fun r => S.liveDonor G a i (w r)) t| ≤
      if S.b i ≤ S.B i*a^2 then
        |d t i| * (L+2-log (S.donorFloor i)) +
          |w t i| * S.rateBudget a (d t) (L+2-log (S.donorFloor i)) D else 0 := by
  by_cases h : S.b i ≤ S.B i*a^2
  · simp only [liveDonor,ite_eq_left h]
    have ctrl := S.donorControl p au i h bp c b
    have z := S.slotSpeed p _ ctrl cd hw id
    have hh := (hw.self_of_nhds.1 i).2
    rw [← hh.deriv]
    have bound : |S.shifted (S.shiftedField G a i) a id (w t)| ≤ L+2-log (S.donorFloor i) := by
      have u (m) := (ctrl _ (S.pathPosition p (S.slot i) hw.self_of_nhds.1
        hw.self_of_nhds.2 m).1).1
      unfold shifted
      apply abs_integral_le_integral_abs.trans
      simpa using! integral_mono (countBounded (r := S.rateAt a (w t)) u).abs (integrable_const _) u
    exact productSpeed hh.differentiableAt z bound
  simp [liveDonor,h]

end SpatialBarrier.Frame.ScaleData

end

/-! ### LawContinuous -/

section

open Real MeasureTheory Set
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a b A L D : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem cloudContinuous (m : ι → ℕ) :
    ContinuousOn (fun t => S.cloud t S.x S.b m) (Ioi 0) := by
  unfold cloud jumpPoint baseAt sizeAt basePart jumpSize shortCap fullCap
  have nz (i : ι) (t) (h : t ∈ Ioi (0:ℝ)) : S.P i*t ≠ 0 := (mul_pos (S.pp i) h).ne'
  fun_prop (disch := exact nz _)

theorem lawContinuous (F : ℝ → (ι → ℕ) → ℝ)
    (c : ∀ m, ContinuousOn (fun t => F t m) (Icc a b))
    (bound : ∀ t ∈ Icc a b, ∀ m, |F t m| ≤ A) :
    ContinuousOn (fun t => ∫ m, F t m ∂countsLaw (S.r t)) (Icc a b) := by
  let J := fun m t => jointMass (S.r t) m * F t m
  have mass (m) : Continuous (fun t => jointMass (S.r t) m) := by
    unfold jointMass
    apply continuous_finsetProd
    intro i _
    simp only [countMass,ProbabilityTheory.poissonMeasure_real_singleton,r,jumpRate]
    fun_prop
  have h (m) : ContinuousOn (J m) (Icc a b) :=
    (mass m).continuousOn.mul (c m)
  have u : Summable (fun m => massFactor (S.r b) * jointMass (S.r b) m * A) :=
    (((countsOne (S.r b)).mul_left (massFactor (S.r b))).mul_right A).summable
  have le (m t) (ht : t ∈ Icc a b) : ‖J m t‖ ≤ massFactor (S.r b) * jointMass (S.r b) m * A := by
    have l : S.r t ≤ S.r b := fun i => Real.toNNReal_mono
      (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (S.wp i) (S.pp i).le))
    unfold J
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (jointNonneg _ _)]
    exact mul_le_mul (jointDom l m) (bound t ht m) (abs_nonneg _)
      ((jointNonneg _ _).trans (jointDom l m))
  apply (continuousOn_tsum h u le).congr
  intro t ht
  exact (jointSum (r := S.r t) (countBounded (bound t ht))).tsum_eq.symm

theorem meanContinuous (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (k : Fin n) (M : (ι → ℕ) → ι → ℕ) :
    ContinuousOn (fun t => ∫ m, S.priceAt G t S.x S.b k (M m) ∂countsLaw (S.r t)) (Ioi 0) := by
  intro t ht
  have p : 0 < t := ht
  have h (m) : ContinuousOn (fun r => S.priceAt G r S.x S.b k (M m)) (Icc (t/2) (2*t)) := by
    intro r hr
    have rp := (half_pos p).trans_le hr.1
    have z := S.cloudPos rp S.pos S.bp (M m)
    exact ((S.priceControl k c (fun v hv => (g.2 v hv).2) _ z.1).2.1.continuousAt.tendsto.comp
      ((S.cloudContinuous (M m)).mono
        (show Icc (t/2) (2*t) ⊆ Ioi 0 from fun _ e => (half_pos p).trans_le e.1) r hr))
  have u (r) (hr : r ∈ Icc (t/2) (2*t)) (m) :=
    S.priceRange ((half_pos p).trans_le hr.1) S.pos S.bp g k (M m)
  exact ((S.lawContinuous (fun r m => S.priceAt G r S.x S.b k (M m)) h
    (fun r hr m => (abs_of_nonneg (u r hr m).1).trans_le (u r hr m).2)).continuousAt
      (Icc_mem_nhds (half_lt_self p) (by linarith))).continuousWithinAt

end SpatialBarrier.Frame.ScaleData

end

/-! ### IdealMass -/

section

open Real
namespace SpatialBarrier.Frame

variable {n : ℕ} {x : Fin n → ℝ} {t : ℝ}

theorem idealMass (p : x ∈ positiveCone (Fin n)) (tp : 0 < t) (mass : ∑ i, x i = t) :
    (1-log t)*t ≤ ideal x ∧ ideal x ≤ (1+n-log t)*t := by
  have q (i) : x i ≤ t := (Finset.single_le_sum (fun j _ => (p j).le)
    (Finset.mem_univ i)).trans_eq mass
  constructor
  · calc
      _ = ∑ i, (1-log t)*x i := by rw [← Finset.mul_sum,mass]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        linarith only [mul_le_mul_of_nonneg_left (log_le_log (p i) (q i)) (p i).le]
  calc
    _ ≤ ∑ i, ((1-log t)*x i+t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := log_le_sub_one_of_pos (div_pos tp (p i))
      rw [log_div tp.ne' (p i).ne'] at h
      have b := mul_le_mul_of_nonneg_left h (p i).le
      rw [mul_sub (x i) (t/x i),mul_div_cancel₀ _ (p i).ne'] at b
      linarith only [b,p i]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,mass,Finset.sum_const,nsmul_eq_mul,
        Finset.card_univ,Fintype.card_fin]
      ring

theorem priceMass {L s : ℝ} (p : x ∈ positiveCone (Fin n)) (tp : 0 < t) (mass : ∑ i, x i = t)
    (lp : 0 ≤ L) (err : |s - ideal x| ≤ n*L*‖x‖) :
    (1-log t-n*L)*t ≤ s ∧ s ≤ (1+n-log t+n*L)*t := by
  have u : ‖x‖ ≤ t := by
    apply (pi_norm_le_iff_of_nonneg tp.le).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_pos (p i)]
    exact (Finset.single_le_sum (fun j _ => (p j).le) (Finset.mem_univ i)).trans_eq mass
  have e := abs_le.mp (err.trans (mul_le_mul_of_nonneg_left u (by positivity)))
  obtain ⟨a,b⟩ := idealMass p tp mass
  constructor <;> linarith only [a,b,e.1,e.2]

end SpatialBarrier.Frame

end

/-! ### RayUpper -/

section

open Set Real
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D τ : ℝ} {x y : Fin n → ℝ}

theorem RayControl.rayUpper (g : RayControl G L D) (p : x ∈ positiveCone (Fin n))
    (tp : 0 < τ) (tu : τ ≤ 1) (w : Fin n → ℝ) (h : ∀ i, τ ≤ w i) :
    G (x+w) - G x ≤ (L+3-log τ) * ∑ i, w i := by
  have wp : 0 ≤ w := fun i => tp.le.trans (h i)
  let S := ∑ i, w i
  let C := L+3-log τ
  let f := fun r : ℝ => G (x + r • w) - (r*C-r*log r)*S
  let k := fun r : ℝ => (∑ i, partialPrice (fderiv ℝ G (x+r • w)) i * w i) -
    (C - (log r + 1))*S
  have c : Continuous f :=
    (g.1.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (((continuous_id.mul continuous_const).sub continuous_mul_log).mul continuous_const)
  have d (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : HasDerivAt f (k r) r := by
    have t : HasDerivAt (fun b => b*C) C r := by simpa using! (hasDerivAt_id' r).mul_const C
    exact (g.alongRay p w wp hr.1.le).sub ((t.sub (hasDerivAt_mul_log hr.1.ne')).mul_const S)
  obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope f k zero_lt_one c.continuousOn d
  have q : x + r • w ∈ positiveCone (Fin n) := fun i =>
    add_pos_of_pos_of_nonneg (p i) (mul_nonneg hr.1.le (wp i))
  have le : k r ≤ 0 := by
    unfold k S
    rw [sub_nonpos,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (wp i)
    have z : r*τ ≤ (x+r • w) i :=
      (mul_le_mul_of_nonneg_left (h i) hr.1.le).trans (le_add_of_nonneg_left (p i).le)
    have b := (g.2 _ q).2.above (mul_pos hr.1 tp)
      ((mul_le_of_le_one_left tp.le hr.2.le).trans tu) i z
    rw [log_mul hr.1.ne' tp.ne'] at b
    unfold C
    linarith
  rw [e] at le
  simp [f] at le
  change _ ≤ C*S
  linarith only [le]

theorem RayControl.excess (g : RayControl G L D) (p : x ∈ positiveCone (Fin n))
    (h : x ≤ y) (tp : 0 < τ) (tu : τ ≤ 1) :
    G y - G x ≤ (L+3-log τ) * ((∑ i, (y i-x i)) + n*τ) := by
  let w := fun i => y i - x i + τ
  have b (i) : τ ≤ w i := le_add_of_nonneg_left (sub_nonneg.mpr (h i))
  have a : y ≤ x + w := by
    intro i
    change y i ≤ x i + (y i - x i + τ)
    linarith
  have q : y ∈ positiveCone (Fin n) := fun i => (p i).trans_le (h i)
  have k := g.rayUpper p tp tu w b
  have eq : ∑ i, w i = (∑ i, (y i-x i)) + n*τ := by simp [w,Finset.sum_add_distrib]
  rw [eq] at k
  exact (sub_le_sub (g.mono q a) le_rfl).trans k

end SpatialBarrier.Frame

end

/-! ### AverageExcess -/

section

open Real MeasureTheory Filter
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D τ A : ℝ} {x : Fin n → ℝ}

theorem RayControl.averageExcess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g : RayControl G L D) (bound : ∀ z, 0 ≤ G z ∧ G z ≤ A)
    (p : x ∈ positiveCone (Fin n)) (Y : Ω → Fin n → ℝ)
    (hy : ∀ i, Integrable (fun ω => Y ω i) μ) (le : ∀ᵐ ω ∂μ, x ≤ Y ω)
    (tp : 0 < τ) (tu : τ ≤ 1) :
    Integrable (fun ω => G (Y ω)) μ ∧ G x ≤ ∫ ω, G (Y ω) ∂μ ∧
      (∫ ω, G (Y ω) ∂μ) - G x ≤ (L+3-log τ) * ((∑ i, ((∫ ω, Y ω i ∂μ)-x i)) + n*τ) := by
  have m : AEMeasurable Y μ := AEMeasurable.of_eval fun i => (hy i).aemeasurable
  have hi : Integrable (fun ω => G (Y ω)) μ :=
    (integrable_const A).mono' (g.1.measurable.comp_aemeasurable m).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (bound _).1]; exact (bound _).2)
  refine ⟨hi,?_,?_⟩
  · have l := integral_mono_ae (integrable_const (G x)) hi (le.mono fun _ h => g.mono p h)
    simpa using! l
  have r (i) (_ : i ∈ Finset.univ) : Integrable (fun ω => Y ω i - x i) μ := (hy i).sub (integrable_const (x i))
  have s : Integrable (fun ω => ∑ i, (Y ω i - x i)) μ := integrable_finsetSum _ r
  have b := integral_mono_ae (hi.sub (integrable_const (G x)))
    ((s.add (integrable_const (n*τ))).const_mul (L+3-log τ))
    (le.mono fun _ h => g.excess p h tp tu)
  simp only [Pi.sub_apply,Pi.add_apply,integral_sub hi (integrable_const _),integral_const_mul,
    integral_add s (integrable_const _),integral_finsetSum _ r,integral_const,probReal_univ,one_smul] at b
  refine b.trans_eq ?_
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [integral_sub (hy i) (integrable_const _),integral_const,probReal_univ,one_smul]

end SpatialBarrier.Frame

end

/-! ### SampledExcess -/

section

open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal

namespace SpatialBarrier.Frame
variable {ι : Type*} [Fintype ι] {n : ℕ}

noncomputable def sampledPoint (cap : Fin n → ι → ℝ) (slope denom weight : ι → ℝ)
    (x : Fin n → ℝ) (m : ι → ℕ) (j : Fin n) :=
  countInput (cap j) slope denom weight m (x j)

theorem sampledExcess {G : (Fin n → ℝ) → ℝ} {L D A t : ℝ}
    (g : RayControl G L D) (bound : ∀ z, 0 ≤ G z ∧ G z ≤ A)
    {x : Fin n → ℝ} (p : x ∈ positiveCone (Fin n))
    (cap : Fin n → ι → ℝ) (slope denom weight : ι → ℝ) (r : ι → ℝ≥0)
    (hc : ∀ j i, 0 ≤ cap j i) (hs : ∀ i, 0 ≤ slope i) (hd : ∀ i, 0 < denom i)
    (hw : ∀ i, 0 ≤ weight i) (rate : ∀ i, (r i : ℝ) = weight i * denom i)
    (tp : 0 < t) (tu : t ≤ 1) :
    G x ≤ (∫ m, G (sampledPoint cap slope denom weight x m)
      ∂Measure.pi (fun i => poissonMeasure (r i))) ∧
    (∫ m, G (sampledPoint cap slope denom weight x m)
      ∂Measure.pi (fun i => poissonMeasure (r i))) - G x ≤
      (L+3-2*log t) * ((∑ j, ∑ i, weight i * cap j i) + n*t^2) := by
  let μ := Measure.pi (fun i => poissonMeasure (r i))
  let Y := sampledPoint cap slope denom weight x
  have mean (j) := countInputMean (cap j) slope denom weight r hd rate (x j)
  have le : ∀ᵐ m ∂μ, x ≤ Y m :=
    Eventually.of_forall fun m j => countInputLower _ _ _ _ (hc j) hs hd hw m (p j).le
  obtain ⟨_,l,u⟩ := g.averageExcess bound p Y (fun j => (mean j).1) le
    (pow_pos tp 2) (pow_le_one₀ tp.le tu)
  have eq : (∑ j, ((∫ m, Y m j ∂μ)-x j)) = ∑ j, ∑ i, weight i * cap j i := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (sub_eq_iff_eq_add'.mpr (mean j).2)
  rw [eq,log_pow,Nat.cast_ofNat] at u
  exact ⟨l,u⟩

end SpatialBarrier.Frame

end

/-! ### NumeratorBounds -/

section

open Real
namespace SpatialBarrier.Frame

theorem numeratorBounds {t S F L Q Z K : ℝ} {n : ℕ}
    (tp : 0 < t) (lp : 0 ≤ L) (kp : 0 ≤ K)
    (late : 2*(1+n+n*L) ≤ -log t) (small : (L+5)*(K+n)*t ≤ 1)
    (base : (1-log t-n*L)*t ≤ S ∧ S ≤ (1+n-log t+n*L)*t)
    (gain : S ≤ F ∧ F-S ≤ (L+3-2*log t)*(Q+n*t^2))
    (cap : Q ≤ K*t^2) (bonus : 0 ≤ Z ∧ Z ≤ t + Q) :
    t*(-log t)/2 ≤ F + 4*(-log t)*Z ∧ F + 4*(-log t)*Z ≤ 11*t*(-log t) := by
  have np : 0 ≤ (n : ℝ) := by positivity
  have z : 1 ≤ -log t := by linarith [mul_nonneg np lp]
  have pp : 0 ≤ -log t := by linarith
  have h : K*t ≤ 1 := by
    have k : K ≤ (L+5)*(K+n) := by nlinarith
    exact (mul_le_mul_of_nonneg_right k tp.le).trans small
  have bu : Z ≤ 2*t := by linarith only [bonus.2,cap,mul_le_mul_of_nonneg_right h tp.le]
  have f : F-S ≤ t*(-log t) := by
    refine gain.2.trans ?_
    calc
      _ ≤ (L+3-2*log t)*((K+n)*t^2) :=
        mul_le_mul_of_nonneg_left (by linarith only [cap]) (by linarith)
      _ ≤ ((L+5)*(-log t))*((K+n)*t^2) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ L+3 by linarith)]) (by positivity)
      _ = ((L+5)*(K+n)*t)*(t*(-log t)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg tp.le pp) small
  constructor
  · linarith only [base.1,gain.1,mul_nonneg pp bonus.1,
      mul_le_mul_of_nonneg_right (show 1/2*(-log t) ≤ 1-log t-n*L by linarith) tp.le]
  linarith only [base.2,f,mul_le_mul_of_nonneg_left bu pp,
    mul_le_mul_of_nonneg_right (show 1+n-log t+n*L ≤ 2*(-log t) by linarith) tp.le]

end SpatialBarrier.Frame

end

/-! ### Credit -/

section

open Real MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι)
    {a t L D A : ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def credit (a : ℝ) (k : Fin n) (i : ι) :=
  if k = S.slot i then fullCap (S.B i) (S.b i) a else 0

variable [Fintype ι]

theorem sampleEq (p : 0 < a) (m : ι → ℕ) :
    sampledPoint (S.credit a) (fun i => S.K i*a) (fun i => S.P i*a) S.w S.x m =
      jumpPoint S.x S.slot (S.z a) (S.j a) m := by
  ext k
  simp only [sampledPoint,countInput,jumpPoint,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : k = S.slot i
  · rw [e,credit,ite_eq_left rfl,Pi.single_eq_same,mul_one,z,j,basePart,jumpSize,shortCap,
      show S.K i*a*S.x (S.slot i) = S.K i*S.x (S.slot i)*a by ring]
  have h := mul_nonneg (mul_nonneg (S.kp i) p.le) (S.pos k).le
  simp [credit,e,min_eq_left h]

noncomputable def creditBound := ∑ i, S.w i*S.B i*4

theorem creditNonneg : 0 ≤ S.creditBound :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (S.wp i) ((S.kp i).trans (S.big i).le))
    (by norm_num)

theorem creditLe (p : 0 < a) (h : a ≤ 2*t) :
    (∑ k, ∑ i, S.w i*S.credit a k i) ≤ S.creditBound*t^2 := by
  rw [Finset.sum_comm,creditBound,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [credit,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have l : fullCap (S.B i) (S.b i) a ≤ S.B i*(2*t)^2 :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h 2)
      ((S.kp i).trans (S.big i).le))
  exact (mul_le_mul_of_nonneg_left l (S.wp i)).trans_eq (by ring)

theorem averageError (p : 0 < a) (h : a ≤ 2*t) (tu : t ≤ 1) (lp : 0 ≤ L)
    (g : RayControl G L D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) :
    G S.x ≤ S.average G a ∧ S.average G a - G S.x ≤
      (L+3-2*log t)*(S.creditBound*t^2+n*t^2) := by
  have tp : 0 < t := by linarith
  have pos (k i) : 0 ≤ S.credit a k i := by
    unfold credit
    split
    · exact le_min (S.bp _) (mul_nonneg ((S.kp i).trans (S.big i).le) (sq_nonneg _))
    exact le_rfl
  have e (i) : (S.r a i : ℝ) = S.w i*(S.P i*a) := by
    rw [← mul_assoc]
    exact Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (S.wp i) (S.pp i).le) p.le)
  have z := sampledExcess g bound S.pos (S.credit a) (fun i => S.K i*a) (fun i => S.P i*a)
    S.w (S.r a) pos (fun i => mul_nonneg (S.kp i) p.le) (fun i => mul_pos (S.pp i) p)
    S.wp e tp tu
  simp only [S.sampleEq p] at z
  exact ⟨z.1,z.2.trans (mul_le_mul_of_nonneg_left (add_le_add (S.creditLe p h) le_rfl)
    (by linarith [log_nonpos tp.le tu]))⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### NumeratorRange -/

section

open Real Set MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t L D A : ℝ} {G : (Fin n → ℝ) → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem controlledRange (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow) (p : 0 < t)
    (mass : ∑ k, S.x k = t) (I : Finset (Fin n)) :
    S.controlled I ν t ∈ Icc 0 (t+S.creditBound*t^2) := by
  have h (i) : capAverage ν (S.B i) (S.b i) t ∈ Icc 0 (S.B i*(2*t)^2) := by
    have big := (S.kp i).trans (S.big i).le
    have c : Continuous (fullCap (S.B i) (S.b i)) := by unfold fullCap; fun_prop
    have hi := windowInt supp p c.continuousOn (mem_of_mem_nhds (bandMem p))
    refine ⟨integral_nonneg (fun _ => le_min (S.bp i) (mul_nonneg big (sq_nonneg _))),?_⟩
    have z := integral_mono_ae hi (integrable_const (S.B i*(2*t)^2))
      (supp.mono fun r hr => by
        have y := windowScale p hr (mem_of_mem_nhds (bandMem p))
        exact (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.trans y.1).le y.2.le 2) big))
    simpa [capAverage] using! z
  have l (i) := mul_nonneg (S.wp i) (h i).1
  unfold controlled
  refine ⟨add_nonneg (Finset.sum_nonneg fun k _ => (S.pos k).le)
    (Finset.sum_nonneg fun i _ => l i),add_le_add ?_ ?_⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => (S.pos k).le)).trans_eq mass
  rw [creditBound,Finset.sum_mul]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => l i)).trans
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (h i).2 (S.wp i)).trans_eq (by ring)

theorem numeratorRange (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow) (p : 0 < t) (tu : t ≤ 1)
    (mass : ∑ k, S.x k = t) (I : Finset (Fin n))
    (lp : 0 ≤ L) (g : RayControl G L D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A)
    (err : |G S.x - ideal S.x| ≤ n*L*‖S.x‖)
    (late : 2*(1+n+n*L) ≤ -log t) (small : (L+5)*(S.creditBound+n)*t ≤ 1) :
    S.numerator G I ν t ∈ Icc (t*(-log t)/2) (11*t*(-log t)) := by
  have z := priceMass S.pos p mass lp err
  refine numeratorBounds p lp S.creditNonneg late small z ?_ le_rfl (S.controlledRange supp p mass I)
  have b (v) := (abs_of_nonneg (bound v).1).trans_le (bound v).2
  have hi := windowInt supp p (S.continuousScale p g.1 b) (mem_of_mem_nhds (bandMem p))
  let R := (L+3-2*log t)*(S.creditBound*t^2+n*t^2)
  have e (r) (hr : r ∈ scaleWindow) := windowScale p hr (mem_of_mem_nhds (bandMem p))
  have l := integral_mono_ae (integrable_const (G S.x)) hi (supp.mono fun r hr =>
    (S.averageError (p.trans (e r hr).1) (e r hr).2.le tu lp g bound).1)
  have u := integral_mono_ae hi (integrable_const (R + G S.x)) (supp.mono fun r hr =>
    sub_le_iff_le_add.mp (S.averageError (p.trans (e r hr).1) (e r hr).2.le tu lp g bound).2)
  simp only [integral_const,probReal_univ,one_smul] at l u
  exact ⟨l,sub_le_iff_le_add.mpr u⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### BoxLaw -/

section

open MeasureTheory MeasureTheory.Measure Real Set Filter
open scoped ENNReal
namespace SpatialBarrier

noncomputable def boxLaw : Measure ℝ :=
  ENNReal.ofReal 8 • volume.restrict (Ioc (9/8:ℝ) (5/4))

instance : IsProbabilityMeasure boxLaw := by
  constructor
  rw [boxLaw,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_Ioc,smul_eq_mul,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

instance : NullSingletonClass boxLaw := by
  constructor
  intro x
  simp [boxLaw]

theorem boxSupport : ∀ᵐ r ∂boxLaw, r ∈ Ioc (9/8:ℝ) (5/4) := by
  rw [boxLaw]
  exact ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

noncomputable def boxMean (f : ℝ → ℝ) (t : ℝ) := ∫ r, f (r*t) ∂boxLaw

theorem boxIntegral (f : ℝ → ℝ) {t : ℝ} (p : 0 < t) :
    boxMean f t = 8 * (∫ x in (9/8)*t..(5/4)*t, f x) / t := by
  rw [boxMean,boxLaw,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,
    ← intervalIntegral.integral_of_le (show (9/8:ℝ) ≤ 5/4 by norm_num),
    intervalIntegral.integral_comp_mul_right f p.ne',smul_eq_mul]
  ring

noncomputable def doubleLaw :=
  Measure.map (fun v : ℝ × ℝ => v.1*v.2) (boxLaw.prod boxLaw)

instance : IsProbabilityMeasure doubleLaw := by
  unfold doubleLaw
  infer_instance

theorem doubleSupport : ∀ᵐ r ∂doubleLaw, r ∈ scaleWindow := by
  apply (ae_map_iff (f := fun v : ℝ × ℝ => v.1*v.2) (μ := boxLaw.prod boxLaw)
    (p := fun r => r ∈ scaleWindow) (by fun_prop) measurableSet_Icc).mpr
  filter_upwards [quasiMeasurePreserving_fst.ae boxSupport,
    quasiMeasurePreserving_snd.ae boxSupport] with v l h
  exact ⟨by nlinarith [l.1,h.1,mul_le_mul l.1.le h.1.le (by norm_num) (by linarith [l.1])],
    by nlinarith [mul_le_mul l.2 h.2 (by linarith [h.1]) (by norm_num)]⟩

end SpatialBarrier

end

/-! ### BoxDerivative -/

section

open MeasureTheory Real Set Filter Topology
namespace SpatialBarrier

noncomputable def edgeMean (f : ℝ → ℝ) (t : ℝ) :=
  10*f (5/4*t) - 9*f (9/8*t)

variable {f : ℝ → ℝ} {t : ℝ}

theorem boxDerivative (c : ContinuousOn f (Ioi 0)) (p : 0 < t) :
    HasDerivAt (boxMean f) ((edgeMean f t - boxMean f t)/t) t := by
  have lo : 9/8*t ∈ Ioi (0:ℝ) := by simp; positivity
  have hi : 5/4*t ∈ Ioi (0:ℝ) := by simp; positivity
  have i : IntervalIntegrable f volume (9/8*t) (5/4*t) :=
    (c.mono (ordConnected_Ioi.uIcc_subset lo hi)).intervalIntegrable
  have d := intervalIntegral.integral_hasFDerivAt i
    (c.stronglyMeasurableAtFilter isOpen_Ioi _ lo)
    (c.stronglyMeasurableAtFilter isOpen_Ioi _ hi)
    (c.continuousAt (isOpen_Ioi.mem_nhds lo)) (c.continuousAt (isOpen_Ioi.mem_nhds hi))
  have u (k : ℝ) : HasDerivAt (fun r => k*r) k t := by
    simpa using! (hasDerivAt_id' t).const_mul k
  have j : HasDerivAt (fun r => ∫ x in 9/8*r..5/4*r, f x)
      (5/4*f (5/4*t) - 9/8*f (9/8*t)) t :=
    d.comp_hasDerivAt (f := fun r : ℝ => (9/8*r,5/4*r)) t ((u (9/8)).prodMk (u (5/4)))
  have z := (j.const_mul 8).div (hasDerivAt_id' t) p.ne'
  rw [edgeMean,boxIntegral f p]
  apply HasDerivAt.congr_of_eventuallyEq _ (show boxMean f =ᶠ[𝓝 t]
    (fun r => 8*(∫ x in 9/8*r..5/4*r, f x)/r) from
    (lt_mem_nhds p).mono fun _ h => boxIntegral f h)
  convert! z using 1
  field_simp
  ring

end SpatialBarrier

end

/-! ### BoxSecond -/

section

open Set Filter Topology
namespace SpatialBarrier

variable {f : ℝ → ℝ} {t : ℝ}

theorem boxContinuous (c : ContinuousOn f (Ioi 0)) :
    ContinuousOn (boxMean f) (Ioi 0) :=
  fun _ h => (boxDerivative c h).continuousAt.continuousWithinAt

theorem edgeDerivative (c : ContinuousOn f (Ioi 0)) (p : 0 < t) :
    HasDerivAt (edgeMean (boxMean f)) ((edgeMean (edgeMean f) t - edgeMean (boxMean f) t)/t) t := by
  have d (k : ℝ) (kp : 0 < k) :
      HasDerivAt (fun r => boxMean f (k*r)) ((edgeMean f (k*t)-boxMean f (k*t))/t) t := by
    have z : HasDerivAt (fun r => k*r) k t := by simpa using! (hasDerivAt_id' t).const_mul k
    convert! (boxDerivative c (mul_pos kp p)).comp t z using 1
    field_simp
  convert! ((d (5/4) (by norm_num)).const_mul 10).sub ((d (9/8) (by norm_num)).const_mul 9) using 1
  unfold edgeMean
  ring

theorem boxSecond (c : ContinuousOn f (Ioi 0)) (p : 0 < t) :
    HasDerivAt (deriv (boxMean (boxMean f)))
      ((edgeMean (edgeMean f) t - 3*edgeMean (boxMean f) t + 2*boxMean (boxMean f) t)/t^2) t := by
  have e : deriv (boxMean (boxMean f)) =ᶠ[𝓝 t]
      fun r => (edgeMean (boxMean f) r - boxMean (boxMean f) r)/r :=
    (lt_mem_nhds p).mono fun _ h => (boxDerivative (boxContinuous c) h).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert! ((edgeDerivative c p).sub (boxDerivative (boxContinuous c) p)).div (hasDerivAt_id' t)
    p.ne' using 1
  rw [Pi.sub_apply]
  field_simp
  ring

end SpatialBarrier

end

/-! ### DoubleLaw -/

section

open MeasureTheory Real Set Filter
namespace SpatialBarrier

instance : NullSingletonClass doubleLaw := by
  constructor
  intro x
  have m : Measurable (fun v : ℝ × ℝ => v.1*v.2) := by fun_prop
  have s := measurableSet_singleton x
  rw [doubleLaw,Measure.map_apply m s,Measure.prod_apply (m s)]
  refine Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) (by simp)
  filter_upwards [boxSupport] with a h
  have p : a ≠ 0 := by linarith [h.1]
  exact measure_mono_null (t := {x/a}) (fun b (e : a*b = x) =>
    show b = x/a from (eq_div_iff p).mpr ((mul_comm b a).trans e)) (measure_singleton _)

theorem doubleIntegral {f : ℝ → ℝ} {t : ℝ}
    (c : ContinuousOn f (Ioi 0)) (p : 0 < t) :
    (∫ r, f (r*t) ∂doubleLaw) = boxMean (boxMean f) t := by
  have hi := windowInt doubleSupport p (c.mono (fun _ h => p.trans_le h.1)) (mem_of_mem_nhds (bandMem p))
  have m : Measurable (fun v : ℝ × ℝ => v.1*v.2) := by fun_prop
  have i := (integrable_map_measure hi.aestronglyMeasurable m.aemeasurable).mp hi
  rw [doubleLaw,integral_map m.aemeasurable hi.aestronglyMeasurable]
  erw [integral_prod _ i]
  unfold boxMean
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun b => ?_
  simp only [Function.comp_apply]
  rw [mul_comm a b,mul_assoc]

end SpatialBarrier

end

/-! ### DoubleError -/

section

open MeasureTheory Real Set
namespace SpatialBarrier

variable {f : ℝ → ℝ} {t b M : ℝ}

def boxRange := Icc (9/8:ℝ) (5/4)

theorem edgeError (u : ∀ r ∈ boxRange, |f (r*t)-b| ≤ M) :
    |edgeMean f t-b| ≤ 19*M := by
  have h := abs_le.mp (u _ (show (5/4:ℝ) ∈ boxRange by unfold boxRange; norm_num))
  have l := abs_le.mp (u _ (show (9/8:ℝ) ∈ boxRange by unfold boxRange; norm_num))
  unfold edgeMean
  exact abs_le.mpr ⟨by linarith only [h.1,l.2],by linarith only [h.2,l.1]⟩

theorem boxError (c : ContinuousOn f (Ioi 0)) (p : 0 < t)
    (u : ∀ r ∈ boxRange, |f (r*t)-b| ≤ M) : |boxMean f t-b| ≤ M := by
  have ct : ContinuousOn (fun r => f (r*t)) boxRange :=
    c.comp (continuousOn_id.mul continuousOn_const) (fun r h =>
      mul_pos (lt_of_lt_of_le (by norm_num) h.1) p)
  have sub := boxSupport.mono fun _ h => Ioc_subset_Icc_self h
  have i : Integrable (fun r => f (r*t)) boxLaw := by
    have v : IntegrableOn (fun r => f (r*t)) boxRange boxLaw :=
      ct.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,boxRange,Measure.restrict_eq_self_of_ae_mem sub] at v
  have a := integral_mono_ae (integrable_const (b-M)) i
    (sub.mono fun r hr => by linarith only [(abs_le.mp (u r hr)).1])
  have d := integral_mono_ae i (integrable_const (b+M))
    (sub.mono fun r hr => by linarith only [(abs_le.mp (u r hr)).2])
  simp only [integral_const,probReal_univ,one_smul] at a d
  unfold boxMean
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem doubleError (c : ContinuousOn f (Ioi 0)) (p : 0 < t)
    (u : ∀ v ∈ Icc t (2*t), |f v-b| ≤ M) :
    |deriv (boxMean (boxMean f)) t| ≤ 20*M/t ∧
    |deriv (deriv (boxMean (boxMean f))) t| ≤ 420*M/t^2 := by
  have h (r) (hr : r ∈ boxRange) (s) (hs : s ∈ boxRange) : |f (s*(r*t))-b| ≤ M := by
    have rp : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have l := mul_le_mul hs.1 hr.1 (by norm_num) (by linarith [hs.1])
    have v := mul_le_mul hs.2 hr.2 rp.le (by norm_num)
    apply u
    rw [← mul_assoc]
    exact ⟨le_mul_of_one_le_left p.le (by linarith only [l]),
      mul_le_mul_of_nonneg_right (by linarith only [v]) p.le⟩
  have a (r) (hr : r ∈ boxRange) := boxError c
    (mul_pos (lt_of_lt_of_le (by norm_num) hr.1) p) (h r hr)
  have x := abs_le.mp (boxError (boxContinuous c) p a)
  have y := abs_le.mp (edgeError a)
  have z := abs_le.mp (edgeError (fun r hr => edgeError (h r hr)))
  rw [(boxDerivative (boxContinuous c) p).deriv,(boxSecond c p).deriv,abs_div,
    abs_of_pos p,abs_div,abs_of_pos (sq_pos_of_pos p)]
  constructor
  · apply div_le_div_of_nonneg_right _ p.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SpatialBarrier

end

/-! ### BoxCost -/

section

open MeasureTheory Filter Real Set Topology
namespace SpatialBarrier

theorem doubleEstimate {f : ℝ → ℝ} {t b M : ℝ} (c : ContinuousOn f (Ioi 0)) (p : 0 < t)
    (u : ∀ v ∈ Icc t (2*t), |f v-b| ≤ M) :
    DifferentiableAt ℝ (deriv (fun x => ∫ r, f (r*x) ∂doubleLaw)) t ∧
    |deriv (fun x => ∫ r, f (r*x) ∂doubleLaw) t| ≤ 20*M/t ∧
    |deriv (deriv (fun x => ∫ r, f (r*x) ∂doubleLaw)) t| ≤ 420*M/t^2 := by
  have e : (fun x => ∫ r, f (r*x) ∂doubleLaw) =ᶠ[𝓝 t] boxMean (boxMean f) :=
    (lt_mem_nhds p).mono fun _ h => doubleIntegral c h
  have h := (boxSecond c p).differentiableAt.congr_of_eventuallyEq e.deriv
  exact ⟨h,by rw [e.deriv_eq,e.deriv.deriv_eq]; exact doubleError c p u⟩

namespace Frame

theorem capSecond {t B b : ℝ} (p : 0 < t) (bp : 0 ≤ b) (big : 0 ≤ B) :
    DifferentiableAt ℝ (deriv (capAverage doubleLaw B b)) t ∧
    |deriv (deriv (capAverage doubleLaw B b)) t| ≤ 1680*B := by
  have c : Continuous (fullCap B b) := by unfold fullCap; fun_prop
  have h (v) (hv : v ∈ Icc t (2*t)) : |fullCap B b v - 0| ≤ B*(2*t)^2 := by
    have e : 0 ≤ fullCap B b v := le_min bp (mul_nonneg big (sq_nonneg _))
    rw [sub_zero,abs_of_nonneg e]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (p.le.trans hv.1) hv.2 2) big)
  have z := doubleEstimate c.continuousOn p h
  refine ⟨z.1,z.2.2.trans_eq ?_⟩
  field_simp
  ring

namespace ScaleData
variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t L D A : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem priceSecond (p : 0 < t) (tu : t ≤ 1) (lp : 0 ≤ L)
    (g : RayControl G L D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) :
    DifferentiableAt ℝ (deriv (S.averagedPrice G doubleLaw)) t ∧
    |deriv (deriv (S.averagedPrice G doubleLaw)) t| ≤
      420*(L+3-2*log t)*(S.creditBound+n) := by
  have b (v) := (abs_of_nonneg (bound v).1).trans_le (bound v).2
  have c : ContinuousOn (S.average G) (Ioi 0) := by
    intro v hv
    have z : 0 < v := hv
    exact ((S.continuousScale (half_pos z) g.1 b (b := 2*v)).continuousAt
      (Icc_mem_nhds (half_lt_self z) (by linarith))).continuousWithinAt
  have h (v) (hv : v ∈ Icc t (2*t)) : |S.average G v - G S.x| ≤
      (L+3-2*log t)*(S.creditBound*t^2+n*t^2) := by
    have z := S.averageError (p.trans_le hv.1) hv.2 tu lp g bound
    exact (abs_of_nonneg (sub_nonneg.mpr z.1)).trans_le z.2
  have z := doubleEstimate c p h
  refine ⟨z.1,z.2.2.trans_eq ?_⟩
  field_simp

end ScaleData
end Frame
end SpatialBarrier

end

/-! ### CutContinuous -/

section

open MeasureTheory Real Set Filter Topology
namespace SpatialBarrier

variable {f : ℝ → ℝ} {s : Set ℝ} {t b M : ℝ}

theorem cutInt (c : ContinuousOn f (Ioi 0)) (ms : MeasurableSet s)
    {u v : ℝ} (p : 0 < u) (q : 0 < v) :
    IntervalIntegrable (s.indicator f) volume u v := by
  have h : IntegrableOn f (uIcc u v) volume :=
    (c.mono (ordConnected_Ioi.uIcc_subset p q)).integrableOn_compact isCompact_uIcc
  exact (show IntegrableOn (s.indicator f) (uIcc u v) volume from
    Integrable.indicator h ms).intervalIntegrable

theorem cutContinuous (c : ContinuousOn f (Ioi 0)) (ms : MeasurableSet s) :
    ContinuousOn (boxMean (s.indicator f)) (Ioi 0) := by
  intro t ht
  have p : 0 < t := ht
  let F := fun x => ∫ r in t..x, s.indicator f r
  have cc : ContinuousOn F (Icc t (2*t)) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (cutInt c ms p (show 0 < 2*t by positivity)) left_mem_uIcc
    rwa [uIcc_of_le (show t ≤ 2*t by linarith)] at h
  have v (a : ℝ) (ap : 1 < a) (au : a < 2) : ContinuousAt (fun x => F (a*x)) t :=
    (cc.continuousAt (Icc_mem_nhds (by nlinarith : t < a*t)
      (by nlinarith : a*t < 2*t))).comp (continuousAt_const.mul continuousAt_id)
  have h : ContinuousAt (fun x => 8*(F (5/4*x)-F (9/8*x))/x) t :=
    (continuousAt_const.mul ((v _ (by norm_num) (by norm_num)).sub
      (v _ (by norm_num) (by norm_num)))).div continuousAt_id p.ne'
  apply ContinuousAt.continuousWithinAt
  apply h.congr
  filter_upwards [lt_mem_nhds p] with x hx
  have e := intervalIntegral.integral_add_adjacent_intervals
    (cutInt c ms p (show 0 < 9/8*x by positivity))
    (cutInt c ms (show 0 < 9/8*x by positivity) (show 0 < 5/4*x by positivity))
  rw [boxIntegral _ hx]
  unfold F
  rw [← e,add_sub_cancel_left]

theorem cutDouble (c : ContinuousOn f (Ioi 0)) (ms : MeasurableSet s) (p : 0 < t) :
    (∫ r, s.indicator f (r*t) ∂doubleLaw) = boxMean (boxMean (s.indicator f)) t := by
  have hi : Integrable (fun r => s.indicator f (r*t)) doubleLaw :=
    (windowInt doubleSupport p (c.mono fun _ h => p.trans_le h.1)
      (mem_of_mem_nhds (bandMem p))).indicator (ms.preimage (measurable_id.mul_const t))
  have m : Measurable (fun v : ℝ × ℝ => v.1*v.2) := by fun_prop
  have i := (integrable_map_measure hi.aestronglyMeasurable m.aemeasurable).mp hi
  rw [doubleLaw,integral_map m.aemeasurable hi.aestronglyMeasurable]
  erw [integral_prod _ i]
  unfold boxMean
  apply integral_congr_ae
  refine Eventually.of_forall fun a => ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun b => ?_
  simp only [Function.comp_apply]
  rw [mul_comm a b,mul_assoc]

end SpatialBarrier

end

/-! ### CutSpeed -/

section

open MeasureTheory Real Set Filter Topology
namespace SpatialBarrier

variable {f : ℝ → ℝ} {s : Set ℝ} {t b M : ℝ}

theorem cutError (c : ContinuousOn f (Ioi 0)) (ms : MeasurableSet s) (p : 0 < t)
    (u : ∀ r ∈ boxRange, |s.indicator f (r*t)-b| ≤ M) :
    |boxMean (s.indicator f) t-b| ≤ M := by
  have ct : ContinuousOn (fun r => f (r*t)) boxRange :=
    c.comp (continuousOn_id.mul continuousOn_const) (fun _ h =>
      mul_pos (lt_of_lt_of_le (by norm_num) h.1) p)
  have sub := boxSupport.mono fun _ h => Ioc_subset_Icc_self h
  have i : Integrable (fun r => s.indicator f (r*t)) boxLaw := by
    have v : IntegrableOn (fun r => f (r*t)) boxRange boxLaw :=
      ct.integrableOn_compact isCompact_Icc
    rw [IntegrableOn,boxRange,Measure.restrict_eq_self_of_ae_mem sub] at v
    exact v.indicator (ms.preimage (measurable_id.mul_const t))
  have a := integral_mono_ae (integrable_const (b-M)) i
    (sub.mono fun r hr => by linarith only [(abs_le.mp (u r hr)).1])
  have d := integral_mono_ae i (integrable_const (b+M))
    (sub.mono fun r hr => by linarith only [(abs_le.mp (u r hr)).2])
  simp only [integral_const,probReal_univ,one_smul] at a d
  unfold boxMean
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cutSpeed (c : ContinuousOn f (Ioi 0)) (ms : MeasurableSet s) (p : 0 < t)
    (u : ∀ v ∈ Icc t (2*t), |s.indicator f v-b| ≤ M) :
    DifferentiableAt ℝ (fun x => ∫ r, s.indicator f (r*x) ∂doubleLaw) t ∧
    |deriv (fun x => ∫ r, s.indicator f (r*x) ∂doubleLaw) t| ≤ 20*M/t := by
  have h (r) (hr : r ∈ boxRange) (z) (hs : z ∈ boxRange) :
      |s.indicator f (z*(r*t))-b| ≤ M := by
    have rp : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have l := mul_le_mul hs.1 hr.1 (by norm_num) (by linarith [hs.1])
    have v := mul_le_mul hs.2 hr.2 rp.le (by norm_num)
    apply u
    rw [← mul_assoc]
    exact ⟨le_mul_of_one_le_left p.le (by linarith only [l]),
      mul_le_mul_of_nonneg_right (by linarith only [v]) p.le⟩
  have a (r) (hr : r ∈ boxRange) := cutError c ms
    (mul_pos (lt_of_lt_of_le (by norm_num) hr.1) p) (h r hr)
  have x := abs_le.mp (boxError (cutContinuous c ms) p a)
  have y := abs_le.mp (edgeError a)
  have e : (fun x => ∫ r, s.indicator f (r*x) ∂doubleLaw) =ᶠ[𝓝 t]
      boxMean (boxMean (s.indicator f)) :=
    (lt_mem_nhds p).mono fun _ h => cutDouble c ms h
  have der := (boxDerivative (cutContinuous c ms) p).congr_of_eventuallyEq e
  refine ⟨der.differentiableAt,?_⟩
  rw [der.deriv,abs_div,abs_of_pos p]
  apply div_le_div_of_nonneg_right _ p.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SpatialBarrier

end

/-! ### SlopeScale -/

section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H : ℝ}

theorem ownContinuous (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (k : Fin n) :
    ContinuousOn (fun a => S.ownSlope G a S.x S.b k) (Ioi 0) := by
  unfold ownSlope
  apply ContinuousOn.add (S.meanContinuous c g k id)
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((continuousOn_const.mul continuousOn_id).mul ?_)
  exact (S.meanContinuous c g _ id).sub (S.meanContinuous c g _ (fun m => m + Pi.single i 1))

noncomputable def ownMean (G : (Fin n → ℝ) → ℝ) (k : Fin n) (t : ℝ) :=
  ∫ r, S.ownSlope G (r*t) S.x S.b k ∂doubleLaw

noncomputable def donorMean (G : (Fin n → ℝ) → ℝ) (i : ι) (t : ℝ) :=
  ∫ r, S.donorSlope G (r*t) S.x S.b i ∂doubleLaw

theorem ownScale (p : 0 < t) (k : Fin n) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H) :
    DifferentiableAt ℝ (S.ownMean G k) t ∧
    |deriv (S.ownMean G k) t| ≤ 40*S.referenceError 1 L H k := by
  have z (a) (ha : a ∈ Icc t (2*t)) := S.ownError (p.trans_le ha.1) k s c g (b a ha)
  have le (a) (ha : a ∈ Icc t (2*t)) : S.referenceError a L H k ≤
      2*t*S.referenceError 1 L H k := by
    have hp := (abs_nonneg _).trans (z a ha)
    unfold referenceError at hp ⊢
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right ha.2 (nonneg_of_mul_nonneg_right hp (p.trans_le ha.1))
  have d := doubleEstimate (S.ownContinuous c g k) p
    (fun a ha => (z a ha).trans (le a ha))
  have eq : S.ownMean G k =ᶠ[nhds t]
      boxMean (boxMean (fun a => S.ownSlope G a S.x S.b k)) :=
    (lt_mem_nhds p).mono fun _ h => doubleIntegral (S.ownContinuous c g k) h
  refine ⟨(boxDerivative (boxContinuous (S.ownContinuous c g k)) p).differentiableAt.congr_of_eventuallyEq eq,
    d.2.1.trans_eq ?_⟩
  field_simp
  ring

theorem donorScale (p : 0 < t) (small : 2*t ≤ 1) (i : ι) (bp : 0 < S.b i)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D) :
    DifferentiableAt ℝ (S.donorMean G i) t ∧
    |deriv (S.donorMean G i) t| ≤ 20*(S.w i*(L+2-log (S.donorFloor i)))/t := by
  let s := {a : ℝ | S.b i ≤ S.B i*a^2}
  let f := fun a => S.w i*S.movedPrice G a S.x S.b i
  have e : S.donorMean G i = fun x => ∫ r, s.indicator f (r*x) ∂doubleLaw := by
    funext x
    simp only [donorMean,s,f,indicator,mem_ofPred_eq,donorSlope]
  have ms : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
  have h : ContinuousOn f (Ioi 0) :=
    continuousOn_const.mul (S.meanContinuous c g _ (fun m => m + Pi.single i 1))
  rw [e]
  apply cutSpeed h ms p (b := 0)
  intro a ha
  rw [sub_zero]
  have ap := p.trans_le ha.1
  by_cases u : a ∈ s
  · rw [indicator_of_mem u]
    have ctrl := S.donorControl ap (ha.2.trans small) i u bp c (fun v hv => (g.2 v hv).2)
    have z (m) := (ctrl _ (S.cloudPos ap S.pos S.bp m).1).1
    have v : |S.movedPrice G a S.x S.b i| ≤ L+2-log (S.donorFloor i) := by
      unfold movedPrice priceAt cloud
      simp only [jumpShift]
      apply abs_integral_le_integral_abs.trans
      simpa using! integral_mono (countBounded (r := S.r a) z).abs (integrable_const _) z
    unfold f
    rw [abs_mul,abs_of_nonneg (S.wp i)]
    exact mul_le_mul_of_nonneg_left v (S.wp i)
  rw [indicator_of_notMem u,abs_zero]
  have l : 0 < S.donorFloor i := lt_min (div_pos bp
    (add_pos_of_nonneg_of_pos (S.kp i) (S.pp i))) one_pos
  have x := (g.2 _ S.pos).2.1 (S.slot i)
  have ll : 0 ≤ L+2 := (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)).trans x.2.2
  exact mul_nonneg (S.wp i) (sub_nonneg.mpr ((log_nonpos l.le (min_le_right _ _)).trans ll))

end SpatialBarrier.Frame.ScaleData

end

/-! ### IntegralSlope -/

section

open MeasureTheory Filter Topology Set Real
namespace SpatialBarrier

theorem integralSlope {t C : ℝ} {F d : ℝ → ℝ → ℝ} {s : Set ℝ}
    (p : 0 < t) (hs : s ∈ 𝓝 0)
    (c : ∀ z ∈ s, ContinuousOn (F z) (Icc t (2*t)))
    (b : ∀ a ∈ Ioo t (2*t), ∀ z ∈ s, |d z a| ≤ C)
    (h : ∀ a ∈ Ioo t (2*t), ∀ z ∈ s, ∀ w ∈ s, F z a-F w a ≤ (z-w)*d w a)
    (m : AEStronglyMeasurable (fun r => d 0 (r*t)) doubleLaw)
    (l : ∀ᵐ r ∂doubleLaw, HasDerivAt (fun z => F z (r*t)) (d 0 (r*t)) 0) :
    HasDerivAt (fun z => ∫ r, F z (r*t) ∂doubleLaw) (∫ r, d 0 (r*t) ∂doubleLaw) 0 := by
  have i (z) (hz : z ∈ s) := windowInt doubleSupport p (c z hz) (mem_of_mem_nhds (bandMem p))
  have u (r) (hr : r ∈ scaleWindow) :
      LipschitzOnWith (Real.nnabs C) (fun z => F z (r*t)) s := by
    have a := windowScale p hr (mem_of_mem_nhds (bandMem p))
    have aux (z) (hz : z ∈ s) (w) (hw : w ∈ s) : F z (r*t)-F w (r*t) ≤ |C| * |z-w| := by
      apply (h _ a z hz w hw).trans
      apply (le_abs_self _).trans
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((b _ a w hw).trans (le_abs_self _)) (abs_nonneg _)
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [Real.dist_eq,Real.dist_eq]
    refine abs_le.mpr ⟨?_,aux z hz w hw⟩
    have v := aux w hw z hz
    rw [abs_sub_comm] at v
    exact neg_le.mp (by rw [neg_sub]; exact v)
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun z r => F z (r*t)) (bound := fun _ => C) hs
    (Eventually.mono hs fun z hz => (i z hz).aestronglyMeasurable)
    (i 0 (mem_of_mem_nhds hs)) m (doubleSupport.mono u) (integrable_const _) l).2

end SpatialBarrier

end

/-! ### OwnIntegral -/

section

open Set Real MeasureTheory Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D A : ℝ}

noncomputable def totalPrice (G : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (b : ι → ℝ) :=
  ∫ r, S.valueAt G (r*t) x b ∂doubleLaw

theorem valueContinuous (p : 0 < t) (c : Continuous G) (bound : ∀ y, |G y| ≤ A)
    {x : Fin n → ℝ} {b : ι → ℝ} (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i) :
    ContinuousOn (fun a => S.valueAt G a x b) (Icc t (2*t)) := by
  let T : ScaleData n ι := {S with x := x, b := b, pos := q, bp := u}
  exact T.continuousScale p c bound

variable [DecidableEq ι]

theorem ownIntegral (p : 0 < t) (k : Fin n)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) :
    HasDerivAt (fun z => S.totalPrice G t (stepPoint S.x k z) S.b) (S.ownMean G k t) 0 := by
  let y := stepPoint S.x k
  let τ := min (S.x k/2) 1
  have tp : 0 < τ := lt_min (half_pos (S.pos k)) one_pos
  let C := (1+∑ i, S.w i*S.K i*(2*t))*(L+2-log τ)
  let U := Ioi (-(S.x k/2))
  have m : U ∈ 𝓝 0 := Ioi_mem_nhds (neg_neg_of_pos (half_pos (S.pos k)))
  have low (z) (hz : z ∈ U) : S.x k/2 < y z k := by
    unfold y
    rw [stepDiag]
    change -(S.x k/2) < z at hz
    linarith
  have q (z) (hz : z ∈ U) : y z ∈ positiveCone (Fin n) := by
    intro l
    by_cases e : l = k
    · rw [e]
      exact (half_pos (S.pos k)).trans (low z hz)
    simpa [y,stepPoint,e] using! S.pos l
  have eq : y 0 = S.x := by simp [y,stepPoint]
  have out : S.ownMean G k t = ∫ r, S.ownSlope G (r*t) (y 0) S.b k ∂doubleLaw := by rw [eq]; rfl
  rw [out]
  refine integralSlope (F := fun z a => S.valueAt G a (y z) S.b)
    (d := fun z a => S.ownSlope G a (y z) S.b k) (C := C) p m
    (fun z hz => S.valueContinuous p g.1 bound (q z hz) S.bp) ?_ ?_ ?_ ?_
  · intro a ha z hz
    have ap := p.trans ha.1
    have w := S.ownRange ap (q z hz) S.bp g s k
    have r := S.priceRange ap (q z hz) S.bp g k 0
    rw [abs_of_nonneg ((mul_nonneg (jointNonneg _ _) r.1).trans w.1)]
    apply w.2.trans
    have v := min_le_min (low z hz).le (le_refl (1:ℝ))
    have l := log_le_log tp v
    exact mul_le_mul (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ha.2.le (mul_nonneg (S.wp i) (S.kp i))))
      (sub_le_sub le_rfl l) (r.1.trans r.2) (add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) (by positivity)))
  · intro a ha z hz w hw
    have e : y z - y w = (z-w) • Pi.single k 1 := by
      simp [y,stepPoint,sub_smul]
    simpa only [sub_self,zero_mul,Finset.sum_const_zero,add_zero] using!
      S.cloudTangent (p.trans ha.1) (q w hw) S.bp g s bound k (q z hz) S.bp e
  · simp only [eq]
    exact (windowInt doubleSupport p ((S.ownContinuous c g k).mono
      (fun _ h => p.trans_le h.1)) (mem_of_mem_nhds (bandMem p))).aestronglyMeasurable
  filter_upwards [doubleSupport] with r hr
  simp only [eq]
  exact S.ownDerivative (p.trans (windowScale p hr (mem_of_mem_nhds (bandMem p))).1)
    S.pos S.bp g s bound c k

end SpatialBarrier.Frame.ScaleData

end

/-! ### DiagonalDerivative -/

section

open Filter Topology
namespace SpatialBarrier

theorem diagonalDerivative {F g h : ℝ → ℝ} {a C : ℝ}
    (d : HasDerivAt F a 0) (c : ContinuousAt g 0)
    (b : ∀ᶠ z in 𝓝 (0:ℝ), |h z - F z - z*g z| ≤ C*z^2) :
    HasDerivAt h (a + g 0) 0 := by
  have e : h 0 = F 0 := by
    have t := b.self_of_nhds
    simpa [sub_eq_zero] using! t
  have l := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have u : Tendsto (fun z : ℝ => C*|z|) (𝓝[≠] 0) (𝓝 0) := by
    have p : ContinuousAt (fun z : ℝ => C*|z|) 0 := by fun_prop
    simpa using! p.continuousWithinAt (s := {(0:ℝ)}ᶜ) |>.tendsto
  have r : Tendsto (fun z => slope h 0 z - (slope F 0 z + g z)) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ u
    filter_upwards [b.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz nz
    have ne : z ≠ 0 := nz
    rw [Real.norm_eq_abs,slope_def_field,slope_def_field,sub_zero,e]
    rw [show (h z - F 0)/z - ((F z - F 0)/z + g z) = (h z - F z - z*g z)/z by
      field_simp; ring,abs_div,div_le_iff₀ (abs_pos.mpr ne),mul_assoc,abs_mul_abs_self]
    simpa [sq] using! hz
  have v := r.add (d.tendsto_slope.add l)
  simp only [sub_add_cancel,zero_add] at v
  exact hasDerivAt_iff_tendsto_slope.mpr v

end SpatialBarrier

end

/-! ### OwnQuad -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {a L D A z m : ℝ}

noncomputable def curveCost (D a : ℝ) :=
  (1+∑ i, 2*(S.w i*S.K i*a))*(D*S.loadBound a)

theorem slopeDrop (p : 0 < a) (k : Fin n) (q : x ∈ positiveCone (Fin n))
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) (dp : 0 ≤ D)
    (e : y-x = z • Pi.single k 1) (mp : 0 < m) (l : m ≤ x k) (h : 0 ≤ z) :
    S.ownSlope G a x S.b k - S.ownSlope G a y S.b k ≤ S.curveCost D a/m*z := by
  have v := S.ownSpace p q S.bp g s bound c dp k h e
  have lo := nonneg_of_mul_nonneg_right v.1 (q k)
  apply le_of_mul_le_mul_left _ mp
  apply ((mul_le_mul_of_nonneg_right l lo).trans v.2).trans_eq
  unfold curveCost
  rw [← mul_assoc m,mul_div_cancel₀ _ mp.ne']
  ring

theorem ownQuad (p : 0 < a) (k : Fin n) (q : x ∈ positiveCone (Fin n))
    (u : y ∈ positiveCone (Fin n)) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) (dp : 0 ≤ D)
    (e : y-x = z • Pi.single k 1) (mp : 0 < m) (l : m ≤ x k) (r : m ≤ y k) :
    |S.valueAt G a y S.b - S.valueAt G a x S.b - z*S.ownSlope G a x S.b k| ≤
      S.curveCost D a/m*z^2 := by
  have f := S.cloudTangent p q S.bp g s bound k u S.bp e
  have en : x-y = -z • Pi.single k 1 := by rw [neg_smul,← e]; abel
  have b := S.cloudTangent p u S.bp g s bound k q S.bp en
  simp only [sub_self,zero_mul,Finset.sum_const_zero,add_zero] at f b
  rw [abs_of_nonpos (sub_nonpos.mpr f)]
  rcases le_total 0 z with h|h
  · have v := S.slopeDrop p k q s c g bound dp e mp l h
    linarith only [b,mul_le_mul_of_nonneg_left v h]
  have v := S.slopeDrop p k u s c g bound dp en mp r (neg_nonneg.mpr h)
  linarith only [b,mul_le_mul_of_nonneg_left v (neg_nonneg.mpr h)]

end SpatialBarrier.Frame.ScaleData

end

/-! ### JointPrice -/

section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D A : ℝ}

theorem jointPrice (p : 0 < t) (k : Fin n)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) (dp : 0 ≤ D)
    (d : DifferentiableAt ℝ (S.averagedPrice G doubleLaw) t) :
    HasDerivAt (fun z => S.totalPrice G (t+z) (stepPoint S.x k z) S.b)
      (deriv (S.averagedPrice G doubleLaw) t + S.ownMean G k t) 0 := by
  have u : HasDerivAt (fun z : ℝ => t+z) 1 0 := (hasDerivAt_id' _).const_add _
  have dc : HasDerivAt (fun z => S.totalPrice G (t+z) S.x S.b)
      (deriv (S.averagedPrice G doubleLaw) t) 0 := by
    have h : HasDerivAt (S.averagedPrice G doubleLaw)
        (deriv (S.averagedPrice G doubleLaw) t) (t+0) := by rw [add_zero]; exact d.hasDerivAt
    simpa only [mul_one] using! h.comp 0 u
  have cc : ContinuousAt (fun z => S.ownMean G k (t+z)) 0 := by
    have h : ContinuousAt (S.ownMean G k) (t+0) := by
      rw [add_zero]
      have e : S.ownMean G k =ᶠ[𝓝 t]
          boxMean (boxMean (fun a => S.ownSlope G a S.x S.b k)) :=
        (lt_mem_nhds p).mono fun _ w => doubleIntegral (S.ownContinuous c g k) w
      exact (boxDerivative (boxContinuous (S.ownContinuous c g k)) p).continuousAt.congr e.symm
    exact h.comp u.continuousAt
  let m := S.x k/2
  have mp : 0 < m := half_pos (S.pos k)
  have b : Continuous (fun r => S.curveCost D r/m) := by unfold curveCost loadBound; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t) (b := 2*t)).exists_bound_of_continuousOn b.continuousOn
  rw [show S.ownMean G k t = (fun z => S.ownMean G k (t+z)) 0 by simp]
  refine diagonalDerivative (C := C) dc cc ?_
  have ev : ∀ᶠ z in 𝓝 (0:ℝ), t+z ∈ scaleBand t :=
    u.continuousAt (by rw [add_zero]; exact bandMem p)
  filter_upwards [ev,lt_mem_nhds (neg_neg_of_pos mp)] with z hz l
  let y := stepPoint S.x k z
  have low : m ≤ y k := by
    unfold y
    rw [stepDiag]
    unfold m at *
    linarith
  have q : y ∈ positiveCone (Fin n) := by
    intro i
    by_cases e : i = k
    · rw [e]
      exact mp.trans_le low
    simpa [y,stepPoint,e] using! S.pos i
  have i := windowInt doubleSupport p (S.valueContinuous p g.1 bound q S.bp) hz
  have j := windowInt doubleSupport p (S.valueContinuous p g.1 bound S.pos S.bp) hz
  have w := windowInt doubleSupport p ((S.ownContinuous c g k).mono
    (fun _ h => p.trans_le h.1)) hz
  change |S.totalPrice G (t+z) y S.b - S.totalPrice G (t+z) S.x S.b -
    z*S.ownMean G k (t+z)| ≤ _
  unfold totalPrice ownMean
  have ij : Integrable (fun r => S.valueAt G (r*(t+z)) y S.b -
      S.valueAt G (r*(t+z)) S.x S.b) doubleLaw := i.sub j
  rw [← integral_sub i j,← integral_const_mul,← integral_sub ij (w.const_mul z)]
  apply abs_integral_le_integral_abs.trans
  have e : y-S.x = z • Pi.single k 1 := add_sub_cancel_left _ _
  have a := integral_mono_ae (ij.sub (w.const_mul z)).abs (integrable_const (C*z^2))
    (doubleSupport.mono fun r hr => by
      have h := windowScale p hr hz
      have v := hC _ (Ioo_subset_Icc_self h)
      exact (S.ownQuad (p.trans h.1) k S.pos q s c g bound dp e mp (half_le_self (S.pos k).le)
        low).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans v) (sq_nonneg _)))
  simpa only [integral_const,probReal_univ,one_smul] using! a

end SpatialBarrier.Frame.ScaleData

end

/-! ### JointNumerator -/

section

open Real MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D A : ℝ}

noncomputable def actual (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (x : Fin n → ℝ) (b : ι → ℝ) :=
  S.totalPrice G t x b + 4*(-log t)*((∑ k ∈ I, x k) +
    ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I),
      S.w i * capAverage doubleLaw (S.B i) (b i) t)

noncomputable def selectedStep (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) (z : ℝ) :=
  S.actual G I (t+z) (stepPoint S.x k z) S.b

theorem stepZero (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ) (k : Fin n) :
    S.selectedStep G I t k 0 = S.numerator G I doubleLaw t := by
  simp only [selectedStep,add_zero,stepPoint,zero_smul]
  rfl

theorem jointNumerator [DecidableEq ι] (p : 0 < t) (k : Fin n) (I : Finset (Fin n))
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) (dp : 0 ≤ D)
    (d : DifferentiableAt ℝ (S.averagedPrice G doubleLaw) t)
    (h : DifferentiableAt ℝ (S.numerator G I doubleLaw) t) :
    HasDerivAt (S.selectedStep G I t k)
      (deriv (S.numerator G I doubleLaw) t + S.ownMean G k t +
        4*(-log t)*(if k ∈ I then 1 else 0)) 0 := by
  have u : HasDerivAt (fun z : ℝ => t+z) 1 0 := (hasDerivAt_id' _).const_add _
  have dt (f : ℝ → ℝ) (df : DifferentiableAt ℝ f t) :
      HasDerivAt (fun z => f (t+z)) (deriv f t) 0 := by
    have j : HasDerivAt f (deriv f t) (t+0) := by rw [add_zero]; exact df.hasDerivAt
    simpa only [mul_one] using! j.comp 0 u
  have l := ((u.log (by linarith)).neg.const_mul 4).mul
    ((hasDerivAt_id' (0:ℝ)).mul_const (if k ∈ I then (1:ℝ) else 0))
  have a := ((S.jointPrice p k s c g bound dp d).add
    ((dt _ h).sub (dt _ d))).add l
  convert! a using 1
  · ext z
    have e : (∑ j ∈ I, stepPoint S.x k z j) = (∑ j ∈ I, S.x j) +
        z * (if k ∈ I then 1 else 0) := by
      simp only [stepPoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,Pi.single_apply,Finset.sum_ite_eq']
    simp only [selectedStep,actual,e,numerator,controlled,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
      Pi.neg_apply]
    ring
  simp only [zero_mul,mul_zero,one_mul,add_zero,zero_add,Pi.neg_apply]
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### StepGap -/

section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D A : ℝ}

noncomputable def selectedBase (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (k : Fin n) (t : ℝ) :=
  S.ownMean G k t + 4*(-log t)*(if k ∈ I then 1 else 0)

noncomputable def swing (D t : ℝ) (k : Fin n) := S.curveCost D (2*t)/(S.x k/2)

theorem stepGap (p : 0 < t) (k : Fin n) (I : Finset (Fin n))
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) (dp : 0 ≤ D)
    : ∀ᶠ z in 𝓝 (0:ℝ), S.selectedStep G I t k z - S.numerator G I doubleLaw (t+z) -
      z*S.selectedBase G I k (t+z) ∈ Icc (-(S.swing D t k*z^2)) 0 := by
  have u : HasDerivAt (fun z : ℝ => t+z) 1 0 := (hasDerivAt_id' _).const_add _
  let m := S.x k/2
  have mp : 0 < m := half_pos (S.pos k)
  let C := S.swing D t k
  have hC (r : ℝ) (hr : r ∈ Icc t (2*t)) : S.curveCost D r/m ≤ C := by
    have rp := p.trans_le hr.1
    have w := S.wp
    have l := S.kp
    have pp := S.pp
    have hi := hr.2
    unfold C swing m curveCost loadBound
    gcongr
    · exact mul_nonneg dp (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
        add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (w i) (l i)) rp.le))
          (div_nonneg (l i) (pp i).le)))
    · exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
        mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (w i) (l i)) (by positivity)))
    all_goals exact mul_nonneg (w _) (l _)
  have ev : ∀ᶠ z in 𝓝 (0:ℝ), t+z ∈ scaleBand t :=
    u.continuousAt (by rw [add_zero]; exact bandMem p)
  filter_upwards [ev,lt_mem_nhds (neg_neg_of_pos mp)] with z hz l
  let y := stepPoint S.x k z
  have low : m ≤ y k := by
    unfold y
    rw [stepDiag]
    unfold m at *
    linarith
  have q : y ∈ positiveCone (Fin n) := by
    intro i
    by_cases e : i = k
    · rw [e]
      exact mp.trans_le low
    simpa [y,stepPoint,e] using! S.pos i
  have i := windowInt doubleSupport p (S.valueContinuous p g.1 bound q S.bp) hz
  have j := windowInt doubleSupport p (S.valueContinuous p g.1 bound S.pos S.bp) hz
  have w := windowInt doubleSupport p ((S.ownContinuous c g k).mono
    (fun _ h => p.trans_le h.1)) hz
  have es : (∑ j ∈ I, stepPoint S.x k z j) = (∑ j ∈ I, S.x j) +
      z * (if k ∈ I then 1 else 0) := by
    simp only [stepPoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,Pi.single_apply,Finset.sum_ite_eq']
  have eq : S.selectedStep G I t k z - S.numerator G I doubleLaw (t+z) -
      z*S.selectedBase G I k (t+z) = S.totalPrice G (t+z) y S.b -
      S.totalPrice G (t+z) S.x S.b - z*S.ownMean G k (t+z) := by
    simp only [selectedStep,actual,es,numerator,controlled,selectedBase,y]
    ring_nf
    rfl
  rw [eq]
  unfold totalPrice ownMean
  have ij : Integrable (fun r => S.valueAt G (r*(t+z)) y S.b -
      S.valueAt G (r*(t+z)) S.x S.b) doubleLaw := i.sub j
  rw [← integral_sub i j,← integral_const_mul,← integral_sub ij (w.const_mul z)]
  have e : y-S.x = z • Pi.single k 1 := add_sub_cancel_left _ _
  constructor
  · apply (abs_le.mp (show |∫ r, (S.valueAt G (r*(t+z)) y S.b -
        S.valueAt G (r*(t+z)) S.x S.b - z*S.ownSlope G (r*(t+z)) S.x S.b k) ∂doubleLaw| ≤ C*z^2 from ?_)).1
    apply abs_integral_le_integral_abs.trans
    have a := integral_mono_ae (ij.sub (w.const_mul z)).abs (integrable_const (C*z^2))
      (doubleSupport.mono fun r hr => by
        have h := windowScale p hr hz
        have v := hC _ (Ioo_subset_Icc_self h)
        exact (S.ownQuad (p.trans h.1) k S.pos q s c g bound dp e mp (half_le_self (S.pos k).le)
          low).trans (mul_le_mul_of_nonneg_right v (sq_nonneg _)))
    simpa only [integral_const,probReal_univ,one_smul] using! a
  · apply integral_nonpos_of_ae
    apply doubleSupport.mono
    intro r hr
    have h := windowScale p hr hz
    apply sub_nonpos.mpr
    simpa using! S.cloudTangent (p.trans h.1) S.pos S.bp g s bound k q S.bp e

end SpatialBarrier.Frame.ScaleData

end

/-! ### BonusSecond -/

section

open Real Filter Topology
namespace SpatialBarrier

variable {P Z : ℝ → ℝ} {t : ℝ}

noncomputable def withBonus (P Z : ℝ → ℝ) (x : ℝ) := P x + 4*(-log x)*Z x

theorem bonusFirst (p : 0 < t) (a : DifferentiableAt ℝ P t) (b : DifferentiableAt ℝ Z t) :
    HasDerivAt (withBonus P Z) (deriv P t + (-4/t*Z t + 4*(-log t)*deriv Z t)) t := by
  have u := a.hasDerivAt.add
    ((((hasDerivAt_id' t).log p.ne').neg.const_mul 4).mul b.hasDerivAt)
  convert! u using 1
  simp only [Pi.neg_apply]
  ring

theorem bonusSecond (p : 0 < t) (a : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ P x)
    (b : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ Z x) (c : DifferentiableAt ℝ (deriv P) t)
    (d : DifferentiableAt ℝ (deriv Z) t) :
    HasDerivAt (deriv (withBonus P Z)) (deriv (deriv P) t +
      4*(Z t/t^2 - 2*deriv Z t/t - log t*deriv (deriv Z) t)) t := by
  have e : deriv (withBonus P Z) =ᶠ[𝓝 t] fun x =>
      deriv P x + (-4/x*Z x + 4*(-log x)*deriv Z x) := by
    filter_upwards [lt_mem_nhds p,a,b] with x hx ha hb
    exact (bonusFirst hx ha hb).deriv
  have j := (hasDerivAt_const t (-4:ℝ)).div (hasDerivAt_id' t) p.ne'
  have l := ((hasDerivAt_id' t).log p.ne').neg.const_mul 4
  have u := c.hasDerivAt.add ((j.mul b.self_of_nhds.hasDerivAt).add (l.mul d.hasDerivAt))
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert! u using 1
  simp only [Pi.neg_apply,Pi.div_apply]
  ring

theorem bonusCost {u v w m : ℝ} (p : 0 < t) (s : t ≤ 1)
    (h : |u| ≤ t+m*t^2) {B : ℝ} (i : |v| ≤ 8*t*B) (j : |w| ≤ 1680*B) :
    |4*(u/t^2 - 2*v/t - log t*w)| ≤ 4*(1/t+m + 16*B - log t*(1680*B)) := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have a : |u/t^2| ≤ 1/t+m := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos p)]
    exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq (by field_simp)
  have b : |2*v/t| ≤ 16*B := by
    rw [abs_div,abs_mul,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left i (by norm_num : (0:ℝ) ≤ 2))
      p.le).trans_eq (by field_simp; ring)
  have c : |log t*w| ≤ -log t*(1680*B) := by
    rw [abs_mul,abs_of_nonpos (log_nonpos p.le s)]
    exact mul_le_mul_of_nonneg_left j (neg_nonneg.mpr (log_nonpos p.le s))
  rw [sub_eq_add_neg (1/t+m+16*B),← neg_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a b)) c)

end SpatialBarrier

end

/-! ### ControlledSecond -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι) {t : ℝ}

noncomputable def capMass (I : Finset (Fin n)) :=
  ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I), S.w i * S.B i

theorem controlledSecond (p : 0 < t) (I : Finset (Fin n)) :
    DifferentiableAt ℝ (deriv (S.controlled I doubleLaw)) t ∧
    |deriv (S.controlled I doubleLaw) t| ≤ 8*t*S.capMass I ∧
    |deriv (deriv (S.controlled I doubleLaw)) t| ≤ 1680*S.capMass I := by
  let T := Finset.univ.filter (fun i => S.slot i ∈ I)
  let f i := capAverage doubleLaw (S.B i) (S.b i)
  have big i := (S.kp i).trans_lt (S.big i)
  have h {r : ℝ} (pr : 0 < r) (i) := capAverageDeriv (b := S.b i) doubleSupport pr (big i)
  have e : deriv (S.controlled I doubleLaw) =ᶠ[𝓝 t] fun r => ∑ i ∈ T, S.w i * deriv (f i) r := by
    filter_upwards [lt_mem_nhds p] with r pr
    have d (i) (_ : i ∈ T) := (h pr i).1.hasDerivAt.const_mul (S.w i)
    have a : HasDerivAt (S.controlled I doubleLaw) _ r :=
      (HasDerivAt.fun_sum d).const_add (∑ k ∈ I, S.x k)
    exact a.deriv
  have j i := capSecond p (S.bp i) (big i).le
  have d2 := HasDerivAt.fun_sum (fun i (_ : i ∈ T) =>
    (j i).1.hasDerivAt.const_mul (S.w i))
  have a := d2.congr_of_eventuallyEq e
  refine ⟨a.differentiableAt,?_,?_⟩
  · rw [e.eq_of_nhds,capMass,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (S.wp i),abs_of_nonneg (h p i).2.1]
    apply (mul_le_mul_of_nonneg_left (h p i).2.2 (S.wp i)).trans
    split
    · exact le_of_eq (by ring)
    rw [mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (S.wp i) (big i).le)
  rw [a.deriv,capMass,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (S.wp i)]
  exact (mul_le_mul_of_nonneg_left (j i).2 (S.wp i)).trans_eq (by ring)

end SpatialBarrier.Frame.ScaleData

end

/-! ### ExternalSecond -/

section

open MeasureTheory Filter Real Set Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t L D A : ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def externalCost (I : Finset (Fin n)) (L t : ℝ) :=
  420*(L+3-2*log t)*(S.creditBound+n) +
    4*(1/t+S.creditBound + 16*S.capMass I - log t*(1680*S.capMass I))

theorem externalFirst (p : 0 < t) (I : Finset (Fin n))
    (g : RayControl G L D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) :
    DifferentiableAt ℝ (S.averagedPrice G doubleLaw) t ∧
    DifferentiableAt ℝ (S.numerator G I doubleLaw) t := by
  have b (v) := (abs_of_nonneg (bound v).1).trans_le (bound v).2
  have c : ContinuousOn (S.average G) (Ioi 0) := by
    intro v hv
    have z : 0 < v := hv
    exact ((S.continuousScale (half_pos z) g.1 b (b := 2*v)).continuousAt
      (Icc_mem_nhds (half_lt_self z) (by linarith))).continuousWithinAt
  have e : S.averagedPrice G doubleLaw =ᶠ[𝓝 t] boxMean (boxMean (S.average G)) :=
    (lt_mem_nhds p).mono fun _ w => doubleIntegral c w
  have a := ((boxDerivative (boxContinuous c) p).congr_of_eventuallyEq e).differentiableAt
  exact ⟨a,(bonusFirst p a (S.controlledDerivative I doubleSupport p).1).differentiableAt⟩

theorem externalSecond (p : 0 < t) (tu : t ≤ 1) (lp : 0 ≤ L) (I : Finset (Fin n))
    (mass : ∑ k, S.x k = t) (g : RayControl G L D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) :
    DifferentiableAt ℝ (deriv (S.numerator G I doubleLaw)) t ∧
    |deriv (deriv (S.numerator G I doubleLaw)) t| ≤ S.externalCost I L t := by
  have a := S.priceSecond p tu lp g bound
  have b := S.controlledSecond p I
  have z := S.controlledRange doubleSupport p mass I
  have d := bonusSecond p ((lt_mem_nhds p).mono fun _ w => (S.externalFirst w I g bound).1)
    ((lt_mem_nhds p).mono fun _ w => (S.controlledDerivative I doubleSupport w).1) a.1 b.1
  change DifferentiableAt ℝ (deriv (withBonus (S.averagedPrice G doubleLaw)
      (S.controlled I doubleLaw))) t ∧ |deriv (deriv (withBonus (S.averagedPrice G doubleLaw)
      (S.controlled I doubleLaw))) t| ≤ _
  refine ⟨d.differentiableAt,?_⟩
  rw [d.deriv]
  exact (abs_add_le _ _).trans (add_le_add a.2
    (bonusCost p tu ((abs_of_nonneg z.1).trans_le z.2) b.2.1 b.2.2))

end SpatialBarrier.Frame.ScaleData

end

/-! ### QuadraticLimit -/

section

open Filter Topology Set
namespace SpatialBarrier

variable {f : ℝ → ℝ} {a d : ℝ}

noncomputable def quadraticRemainder (f : ℝ → ℝ) (a z : ℝ) :=
  (f (a+z)-f a-z*deriv f a)/z^2

theorem quadraticLimit (h : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (d2 : HasDerivAt (deriv f) d a) :
    Tendsto (quadraticRemainder f a) (𝓝[≠] 0) (𝓝 (d/2)) := by
  let F := fun z => f (a+z)-f a-z*deriv f a
  have u (z : ℝ) : HasDerivAt (fun t => a+t) 1 z := (hasDerivAt_id' _).const_add _
  have e : ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt F (deriv f (a+z)-deriv f a) z := by
    have v : Tendsto (fun t => a+t) (𝓝 0) (𝓝 a) := by simpa using! (u 0).continuousAt.tendsto
    filter_upwards [v.eventually h] with z hz
    simpa only [mul_one,one_mul] using!
      (((hz.hasDerivAt.comp z (u z)).sub_const (f a)).sub ((hasDerivAt_id' z).mul_const (deriv f a)))
  have k (z : ℝ) : HasDerivAt (fun t => t^2) (2*z) z := by
    simpa using! (hasDerivAt_id' z).pow 2
  have l : Tendsto F (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa [F] using! e.self_of_nhds.continuousAt.tendsto
  have r : Tendsto (fun z : ℝ => z^2) (𝓝 0) (𝓝 0) := by
    simpa using! (k 0).continuousAt.tendsto
  refine HasDerivAt.lhopital_zero_nhdsNE (e.filter_mono nhdsWithin_le_nhds)
    (Eventually.of_forall k) ?_ (l.mono_left nhdsWithin_le_nhds) (r.mono_left nhdsWithin_le_nhds) ?_
  · exact Eventually.mono self_mem_nhdsWithin fun z hz => mul_ne_zero (by norm_num) hz
  have j := d2.tendsto_slope_zero.div_const 2
  refine j.congr (fun z => ?_)
  simp only [smul_eq_mul]
  ring

end SpatialBarrier

end

/-! ### DiagonalQuad -/

section

open Filter Topology Set
namespace SpatialBarrier

variable {F g h : ℝ → ℝ} {t C A B : ℝ}

theorem diagonalQuad (df : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ F x)
    (d2 : DifferentiableAt ℝ (deriv F) t) (dg : DifferentiableAt ℝ g t)
    (dh : HasDerivAt h (deriv F t + g t) 0) (e : h 0 = F t)
    (b : ∀ᶠ z in 𝓝 (0:ℝ), h z - F (t+z) - z*g (t+z) ∈ Icc (-(C*z^2)) 0)
    (a : |deriv (deriv F) t| ≤ A) (v : |deriv g t| ≤ B) :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder h 0 z ∈ Icc (-(C+A/2+B+1)) (A/2+B+1) := by
  have u := (quadraticLimit df d2.hasDerivAt).add dg.hasDerivAt.tendsto_slope_zero
  have l : -(A/2+B+1) < deriv (deriv F) t/2 + deriv g t := by
    linarith only [(abs_le.mp a).1,(abs_le.mp v).1]
  have r : deriv (deriv F) t/2 + deriv g t < A/2+B+1 := by
    linarith only [(abs_le.mp a).2,(abs_le.mp v).2]
  filter_upwards [b.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    u.eventually (Ioo_mem_nhds l r)] with z hz nz hw
  have p := sq_pos_of_ne_zero (show z ≠ 0 from nz)
  have hl := (lt_div_iff₀ p).mp (show (-(A/2+B+1)-z⁻¹*(g (t+z)-g t)) <
      (F (t+z)-F t-z*deriv F t)/z^2 from by
    have h1 := hw.1
    simp only [smul_eq_mul,quadraticRemainder] at h1
    linarith only [h1])
  have hr := (div_lt_iff₀ p).mp (show (F (t+z)-F t-z*deriv F t)/z^2 <
      (A/2+B+1-z⁻¹*(g (t+z)-g t)) from by
    have h1 := hw.2
    simp only [smul_eq_mul,quadraticRemainder] at h1
    linarith only [h1])
  have k : z⁻¹*z^2 = z := by rw [sq,← mul_assoc,inv_mul_cancel₀ (show z ≠ 0 from nz),one_mul]
  have j := congrArg (fun a => a*(g (t+z)-g t)) k
  unfold quadraticRemainder
  rw [zero_add,e,dh.deriv]
  refine ⟨(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩
  · linarith only [hl,j,hz.1]
  linarith only [hr,j,hz.2]

end SpatialBarrier

end

/-! ### OuterChange -/

section

open Real Set Filter Topology
namespace SpatialBarrier

variable {H : ℝ → ℝ} {δ x v : ℝ}

theorem outerRemainder (p : 0 < δ) (q : 0 < x) :
    Tendsto (quadraticRemainder (outer δ) x) (𝓝[≠] 0) (𝓝 (outerCurv δ x/2)) := by
  have e : deriv (outer δ) =ᶠ[𝓝 x] fun r => -outerWeight δ r :=
    (lt_mem_nhds q).mono fun _ h => (outerDerivative p h).deriv
  apply quadraticLimit ((lt_mem_nhds q).mono fun _ h => (outerDerivative p h).differentiableAt)
  apply HasDerivAt.congr_of_eventuallyEq _ e
  simpa using! (weightDerivative p q).neg

theorem outerChange (p : 0 < δ) (q : 0 < H 0) (d : HasDerivAt H v 0) (vp : 0 < v) :
    Tendsto (fun z => quadraticRemainder (outer δ ∘ H) 0 z +
      outerWeight δ (H 0)*quadraticRemainder H 0 z)
      (𝓝[≠] 0) (𝓝 (outerCurv δ (H 0)/2*v^2)) := by
  let w := fun z => H z-H 0
  have ht : Tendsto (fun z => w z/z) (𝓝[≠] 0) (𝓝 v) := by
    exact d.tendsto_slope.congr fun z => by simp [w,slope_def_field]
  have ne : ∀ᶠ z in 𝓝[≠] (0:ℝ), w z ≠ 0 := by
    filter_upwards [ht.eventually (lt_mem_nhds vp)] with z hz
    exact fun h => hz.ne (by simp [h])
  have t : Tendsto w (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,ne⟩
    have c : ContinuousAt w 0 := d.continuousAt.sub continuousAt_const
    simpa [w] using! c.continuousWithinAt (s := {(0:ℝ)}ᶜ) |>.tendsto
  have a := ((outerRemainder p q).comp t).mul (ht.pow 2)
  have h := (outerDerivative p q).comp 0 d
  apply a.congr'
  filter_upwards [ne,self_mem_nhdsWithin] with z nz n
  have zn : z ≠ 0 := n
  simp only [Function.comp_apply,quadraticRemainder,zero_add,h.deriv,d.deriv,
    (outerDerivative p q).deriv,show H 0 + w z = H z by unfold w; abel]
  unfold w at nz ⊢
  field_simp
  ring

end SpatialBarrier

end

/-! ### OuterEight -/

section

open Real Set Filter Topology
namespace SpatialBarrier

variable {H : ℝ → ℝ} {δ v A B : ℝ}

theorem outerEight (p : 0 < δ) (q : 0 < H 0) (d : HasDerivAt H v 0) (vp : 0 < v)
    (small : H 0*A ≤ v^2/16)
    (b : ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder H 0 z ∈ Icc (-B) A) :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder (outer δ ∘ H) 0 z ∈
      Icc (outerWeight δ (H 0)/H 0*v^2/16)
        (outerWeight δ (H 0)/H 0*v^2 + outerWeight δ (H 0)*B) := by
  let W := outerWeight δ (H 0)
  let R := W/H 0*v^2
  obtain ⟨wp,_,lo,hi,_⟩ := outerBounds p q
  have rp : 0 < R := mul_pos (div_pos wp q) (sq_pos_of_pos vp)
  have l : R/8 < outerCurv δ (H 0)/2*v^2 := by
    rw [mul_comm 2,div_mul_eq_div_div] at lo
    unfold R W at *
    linarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg v),rp]
  have h : outerCurv δ (H 0)/2*v^2 < R := by
    unfold R W at *
    linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg v),rp]
  have pay : W*A ≤ R/16 := by
    have w := mul_le_mul_of_nonneg_left small (div_pos wp q).le
    rw [← mul_assoc,div_mul_cancel₀ _ q.ne'] at w
    unfold R W
    linarith only [w]
  have limit := outerChange p q d vp
  filter_upwards [b,limit.eventually (Ioo_mem_nhds l h)] with z hz he
  change _ ∈ Icc (R/16) (R+W*B)
  refine ⟨?_,?_⟩
  · linarith only [he.1,pay,mul_le_mul_of_nonneg_left hz.2 wp.le]
  linarith only [he.2,mul_le_mul_of_nonneg_left hz.1 wp.le]

end SpatialBarrier

end

/-! ### SelectedQuad -/

section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H A δ : ℝ}

noncomputable def crossCost (k : Fin n) (L H t : ℝ) :=
  40*S.referenceError 1 L H k + 4/t

theorem baseDerivative (p : 0 < t) (k : Fin n) (I : Finset (Fin n)) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H) :
    DifferentiableAt ℝ (S.selectedBase G I k) t ∧
    |deriv (S.selectedBase G I k) t| ≤ S.crossCost k L H t := by
  have h := S.ownScale p k s c g b
  have d := h.1.hasDerivAt.add ((((hasDerivAt_id' t).log p.ne').neg.const_mul 4).mul_const
    (if k ∈ I then (1:ℝ) else 0))
  have e : HasDerivAt (S.selectedBase G I k) _ t := d
  refine ⟨e.differentiableAt,?_⟩
  rw [e.deriv]
  unfold crossCost
  refine (abs_add_le _ _).trans (add_le_add h.2 ?_)
  split
  · rw [mul_one,mul_neg,abs_neg,abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  rw [mul_zero,abs_zero]
  positivity

noncomputable def rise (k : Fin n) (I : Finset (Fin n)) (L H t : ℝ) :=
  S.externalCost I L t/2 + S.crossCost k L H t + 1

theorem selectedQuad (p : 0 < t) (tu : t ≤ 1) (k : Fin n) (I : Finset (Fin n))
    (mass : ∑ k, S.x k = t) (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H) :
    DifferentiableAt ℝ (S.selectedStep G I t k) 0 ∧
    ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder (S.selectedStep G I t k) 0 z ∈
      Icc (-(S.swing D t k + S.rise k I L H t)) (S.rise k I L H t) := by
  have a := S.externalFirst p I g bound
  have u := S.externalSecond p tu lp I mass g bound
  have v := S.baseDerivative p k I s c g b
  have w (x) := (abs_of_nonneg (bound x).1).trans_le (bound x).2
  have d := S.jointNumerator p k I s c g w dp a.1 a.2
  rw [add_assoc] at d
  have j := diagonalQuad ((lt_mem_nhds p).mono fun _ r => (S.externalFirst r I g bound).2)
    u.1 v.1 d (S.stepZero G I t k) (S.stepGap p k I s c g w dp) u.2 v.2
  unfold rise
  rw [← add_assoc (S.swing D t k),← add_assoc (S.swing D t k)]
  exact ⟨d.differentiableAt,j⟩

theorem selectedEight (p : 0 < t) (tu : t ≤ 1) (k : Fin n) (I : Finset (Fin n))
    (mass : ∑ k, S.x k = t) (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H)
    (r : 0 < δ) (q : 0 < S.numerator G I doubleLaw t)
    (vp : 0 < deriv (S.selectedStep G I t k) 0)
    (small : S.numerator G I doubleLaw t*S.rise k I L H t ≤
      (deriv (S.selectedStep G I t k) 0)^2/16) :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder (outer δ ∘ S.selectedStep G I t k) 0 z ∈
      Icc (outerWeight δ (S.numerator G I doubleLaw t)/S.numerator G I doubleLaw t*
        (deriv (S.selectedStep G I t k) 0)^2/16)
        (outerWeight δ (S.numerator G I doubleLaw t)/S.numerator G I doubleLaw t*
          (deriv (S.selectedStep G I t k) 0)^2 +
          outerWeight δ (S.numerator G I doubleLaw t)*(S.swing D t k + S.rise k I L H t)) := by
  have j := S.selectedQuad p tu k I mass lp dp s c g bound b
  rw [← S.stepZero G I t k] at q small ⊢
  exact outerEight r q j.1.hasDerivAt vp small j.2

end SpatialBarrier.Frame.ScaleData

end

/-! ### SelectedError -/

section

open MeasureTheory Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H A : ℝ}

theorem ownMeanError (p : 0 < t) (k : Fin n) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H) :
    |S.ownMean G k t - slopeField G k S.x| ≤ 2*t*S.referenceError 1 L H k := by
  have i := windowInt doubleSupport p ((S.ownContinuous c g k).mono fun _ h => p.trans_le h.1)
    (mem_of_mem_nhds (bandMem p))
  let f := fun r => S.ownSlope G (r*t) S.x S.b k
  let v := slopeField G k S.x
  let M := 2*t*S.referenceError 1 L H k
  have e : ∀ᵐ r ∂doubleLaw, |f r-v| ≤ M := by
    filter_upwards [doubleSupport] with r hr
    have h := windowScale p hr (mem_of_mem_nhds (bandMem p))
    have z := S.ownError (p.trans h.1) k s c g (b _ (Ioo_subset_Icc_self h))
    have hp := (abs_nonneg _).trans z
    apply z.trans
    unfold M referenceError
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right h.2.le (nonneg_of_mul_nonneg_right hp (p.trans h.1))
  have j := integral_mono_ae (i.sub (integrable_const v)).abs (integrable_const M) e
  have l := abs_integral_le_integral_abs.trans j
  simp only [Pi.sub_apply,integral_sub i (integrable_const v),integral_const,probReal_univ,
    one_smul] at l
  exact l

theorem selectedError {τ : ℝ} (p : 0 < t) (tu : t ≤ 1) (k : Fin n) (I : Finset (Fin n))
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H)
    (lp : 0 ≤ L) (dp : 0 ≤ D) (ya : ∀ i, S.x (S.slot i) ≤ t)
    (kp : ∀ i, 0 < S.K i) (tp : 0 < τ) (tau : τ ≤ 1)
    (floor : ∀ i, τ ≤ (S.B i-S.K i)*t/S.P i) :
    DifferentiableAt ℝ (S.selectedStep G I t k) 0 ∧
    deriv (S.selectedStep G I t k) 0 - slopeField G k S.x -
        4*(-log t)*(if k ∈ I then 1 else 0) + 4*S.controlled I doubleLaw t/t ∈
      Icc (-(2*t*S.referenceError 1 L H k))
        (2*t*S.referenceError 1 L H k + (2*S.scaleBudget t (2*t) τ L D + 4*(-log t)*
          ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I), 2*S.upperBudget t (2*t) i)) := by
  have d := scaleSeven doubleSupport p ya kp tp tau floor s g.1 bound c
    (fun v hv => (g.2 v hv).2) lp dp
  have h := numeratorDerivative I doubleSupport p tu ya kp tp tau floor s g.1 bound c
    (fun v hv => (g.2 v hv).2) lp dp
  have f := S.jointNumerator p k I s c g bound dp d.1 h.1
  have z := abs_le.mp (S.ownMeanError p k s c g b)
  refine ⟨f.differentiableAt,?_⟩
  rw [f.deriv]
  exact ⟨by linarith only [z.1,h.2.1],by linarith only [z.2,h.2.2]⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### AffineThreshold -/

section

open Real Filter Topology Set
namespace SpatialBarrier

theorem affineThreshold {t T Y N v M E P C : ℝ} (p : 0 < t) (q : 0 < T)
    (y : T ≤ Y) (u : 0 < N) (a : N ≤ 11*t*T)
    (b : Y - (E+2*t*P*(Y-T)) ≤ v) (c : M = C+40*P*(Y-T))
    (loss : E ≤ T/2) (start : 704*t*C ≤ T) (rate : 28160*t*P ≤ 1) :
    Y/2 ≤ v ∧ 0 < v ∧ N*M ≤ v^2/16 := by
  have yp := q.trans_le y
  have h := mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr y)
  have l : Y/2 ≤ v := by linarith only [h,b,loss,y]
  refine ⟨l,(half_pos yp).trans_le l,?_⟩
  have w : 704*t*M ≤ Y := by rw [c]; linarith only [h,start]
  have i := mul_le_mul_of_nonneg_left w u.le
  have j := mul_le_mul_of_nonneg_right a yp.le
  have k := mul_le_mul_of_nonneg_left y (mul_pos p yp).le
  have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos yp).le l 2) p.le
  apply le_of_mul_le_mul_left _ p
  linarith only [i,j,k,r]

namespace Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι) {t L H : ℝ}

noncomputable def loadRate := ∑ i, S.w i*(S.K i+S.P i)

noncomputable def topError (L H t : ℝ) :=
  S.loadRate*(L+2-log t) + n*((∑ i, S.w i*S.K i)*H)

noncomputable def topLoss (L H t : ℝ) :=
  L+2*t*S.topError L H t+4*(1+S.creditBound*t)

noncomputable def topRise (I : Finset (Fin n)) (L H t : ℝ) :=
  S.externalCost I L t/2 + (40*S.topError L H t+4/t)+1

theorem referenceSplit (tu : t ≤ 1) (mass : ∑ k, S.x k = t) (k : Fin n) :
    S.x k ≤ t ∧ S.referenceError 1 L H k =
      S.topError L H t + S.loadRate*(-log (S.x k) - -log t) := by
  have a : S.x k ≤ t := mass ▸ Finset.single_le_sum (f := S.x)
    (fun i _ => (S.pos i).le) (Finset.mem_univ k)
  refine ⟨a,?_⟩
  unfold referenceError topError loadRate
  rw [min_eq_left (a.trans tu)]
  ring

end Frame.ScaleData
end SpatialBarrier

end

/-! ### SelectedReady -/

section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H A δ : ℝ}

theorem selectedReady (p : 0 < t) (tu : t ≤ 1) (k : Fin n) (I : Finset (Fin n))
    (mass : ∑ k, S.x k = t) (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H)
    (kp : ∀ i, 0 < S.K i)
    (err : |G S.x - ideal S.x| ≤ n*L*‖S.x‖)
    (price : |slopeField G k S.x + log (S.x k)| ≤ L)
    (late : 2*(1+n+n*L) ≤ -log t) (small : (L+5)*(S.creditBound+n)*t ≤ 1)
    (loss : S.topLoss L H t ≤ -log t/2)
    (start : 704*t*S.topRise I L H t ≤ -log t) (rate : 28160*t*S.loadRate ≤ 1) :
    0 < S.numerator G I doubleLaw t ∧
    -log (S.x k)/2 ≤ deriv (S.selectedStep G I t k) 0 ∧
    0 < deriv (S.selectedStep G I t k) 0 ∧
    S.numerator G I doubleLaw t*S.rise k I L H t ≤ (deriv (S.selectedStep G I t k) 0)^2/16 := by
  have q : 0 < -log t := lt_of_lt_of_le (by positivity) late
  have z := S.numeratorRange doubleSupport p tu mass I lp g bound err late small
  have u := (half_pos (mul_pos p q)).trans_le z.1
  have y (j) := S.referenceSplit (L := L) (H := H) tu mass j
  refine ⟨u,affineThreshold p q (neg_le_neg (log_le_log (S.pos k) (y k).1))
    u z.2 ?_ ?_ loss start rate⟩
  · obtain ⟨τ,tp,w⟩ := commonSmall (fun i => (S.B i-S.K i)*t/S.P i)
      (fun i => div_pos (mul_pos (sub_pos.mpr (S.big i)) p) (S.pp i))
    have d := S.selectedError p tu k I s c g
      (fun v => (abs_of_nonneg (bound v).1).trans_le (bound v).2) b lp dp
      (fun i => (y (S.slot i)).1) kp (lt_min tp zero_lt_one) (min_le_right _ _)
      (fun i => (min_le_left _ _).trans (w i).le)
    have l := d.2.1
    rw [(y k).2] at l
    have h : 4*S.controlled I doubleLaw t/t ≤ 4*(1+S.creditBound*t) := by
      rw [div_le_iff₀ p]
      linarith only [(S.controlledRange doubleSupport p mass I).2]
    have i : 0 ≤ 4*(-log t)*(if k ∈ I then (1:ℝ) else 0) := by split <;> positivity
    unfold topLoss
    linarith only [l,h,i,(abs_le.mp price).1]
  unfold rise crossCost topRise
  rw [(y k).2]
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### LateCosts -/

section

open Real Set Filter Topology
namespace SpatialBarrier

theorem logDominates (f : ℝ → ℝ) (h : ContinuousAt f 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ -log t := by
  have a := tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero
  filter_upwards [a.eventually (eventually_ge_atTop (f 0+1)),
    (h.continuousWithinAt (s := Ioi 0)).eventually (gt_mem_nhds (lt_add_one (f 0)))]
    with t ht h1
  exact le_trans (le_of_lt h1) ht

namespace Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)

theorem lateCosts (I : Finset (Fin n)) (L H : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ 1 ∧ 2*(1+n+n*L) ≤ -log t ∧ (L+5)*(S.creditBound+n)*t ≤ 1 ∧
      S.topLoss L H t ≤ -log t/2 ∧ 704*t*S.topRise I L H t ≤ -log t ∧
      28160*t*S.loadRate ≤ 1 := by
  let e (t : ℝ) := S.loadRate*((L+2)*t-t*log t) + n*((∑ i, S.w i*S.K i)*H)*t
  let f (t : ℝ) := 2*(L+2*e t+4*(1+S.creditBound*t))
  let g (t : ℝ) := 704*(210*((L+3)*t-2*(t*log t))*(S.creditBound+n) +
    2*(1+S.creditBound*t+16*S.capMass I*t-(t*log t)*(1680*S.capMass I)) +
    40*e t + 4+t)
  have ec : Continuous e := by unfold e; fun_prop
  have fc : Continuous f := by unfold f; fun_prop
  have gc : Continuous g := by unfold g; fun_prop
  have j (a : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), a*t ≤ 1 := by
    have c : Continuous (fun t => a*t) := by fun_prop
    exact ((c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simp : a*0 < 1))).mono fun _ h => le_of_lt h
  filter_upwards [self_mem_nhdsWithin, j 1,logDominates (fun _ => 2*(1+n+n*L))
    continuousAt_const, j ((L+5)*(S.creditBound+n)),logDominates f fc.continuousAt,
    logDominates g gc.continuousAt,j (28160*S.loadRate)] with t pt a b c d h k
  have p : 0 < t := pt
  have eq : e t = t*S.topError L H t := by unfold e topError; ring
  refine ⟨by simpa using! a,b,c,?_,?_,by linarith only [k]⟩
  · unfold f at d
    rw [eq] at d
    unfold topLoss
    linarith only [d]
  apply le_trans (le_of_eq _) h
  unfold g
  rw [eq]
  unfold topRise externalCost
  field_simp
  ring

end Frame.ScaleData
end SpatialBarrier

end

/-! ### CloudTube -/

section

open Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H A : ℝ}

noncomputable def input (x : Fin n → ℝ) (b : ι → ℝ)
    (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i) : ScaleData n ι :=
  { S with x := x, b := b, pos := q, bp := u }

theorem cloudTube {P : (Fin n → ℝ) → Prop}
    (h : ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) → P x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ positiveCone (Fin n), ∑ k, x k = t →
      P x ∧ ∀ b : ι → ℝ, ∀ a ∈ Icc t (2*t), ∀ v, x ≤ v → v ≤ S.cloud a x b 0 → P v := by
  obtain ⟨ε,ep,e⟩ := Metric.mem_nhds_iff.mp h
  let f (t : ℝ) := (1+∑ i, S.w i*S.K i*(2*t))*t
  have c : Continuous f := by unfold f; fun_prop
  have z : f 0 < ε := by simpa [f] using! ep
  filter_upwards [self_mem_nhdsWithin,
    (c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds z)]
    with t pt ht
  have p : 0 < t := pt
  intro x q mass
  have l (k) : x k ≤ t :=
    (Finset.single_le_sum (fun j _ => (q j).le) (Finset.mem_univ k)).trans_eq mass
  have a : t ≤ f t := by
    have j := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
      mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) (by positivity : 0 ≤ 2*t))
    exact le_mul_of_one_le_left p.le (le_add_of_nonneg_right j)
  have w (v : Fin n → ℝ) (hv : x ≤ v) (hi : ∀ k, v k ≤ f t) : P v := by
    have r (k) := (q k).trans_le (hv k)
    have b : ‖v‖ ≤ f t := by
      apply (pi_norm_le_iff_of_nonneg (p.le.trans a)).mpr
      intro k
      rw [Real.norm_eq_abs, abs_of_pos (r k)]
      exact hi k
    exact e (show v ∈ Metric.ball 0 ε by rw [Metric.mem_ball,dist_zero_right]; exact b.trans_lt ht) r
  refine ⟨w x le_rfl (fun k => (l k).trans a),?_⟩
  intro b s hs v hv hi
  apply w v hv
  intro k
  apply ((hi k).trans (S.zeroCloud q (p.trans_le hs.1) k)).trans
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (S.wp i) (S.kp i))))) (q k).le).trans
  exact mul_le_mul_of_nonneg_left (l k) (nonneg_of_mul_nonneg_left (p.le.trans a) p)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PatchSlice -/

section

open Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier

def SliceBounds (f : ℝ → ℝ) (t Y B : ℝ) : Prop :=
  f 0 ∈ Icc (t*(-log t)/2) (11*t*(-log t)) ∧
  DifferentiableAt ℝ f 0 ∧ Y/2 ≤ deriv f 0 ∧
  ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder f 0 z ∈ Icc (-B) (Y/(704*t))

namespace Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H A : ℝ}

theorem patchSlice (I : Finset (Fin n)) (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) (kp : ∀ i, 0 < S.K i)
    (near : ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) →
      |G x - ideal x| ≤ n*L*‖x‖ ∧ WeightedHessian G x H ∧
        ∀ k, |slopeField G k x + log (x k)| ≤ L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x (q : x ∈ positiveCone (Fin n)), ∑ k, x k = t →
      ∀ b (u : ∀ i, 0 ≤ b i) (k : Fin n),
      SliceBounds ((S.input x b q u).selectedStep G I t k) t (-log (x k))
        ((S.input x b q u).swing D t k + (S.input x b q u).rise k I L H t) := by
  filter_upwards [self_mem_nhdsWithin,S.lateCosts I L H,S.cloudTube near]
    with t pt h tube
  have p : 0 < t := pt
  obtain ⟨tu,late,small,loss,start,rate⟩ := h
  intro x q mass b u k
  let R := S.input x b q u
  obtain ⟨⟨err,_,price⟩,z⟩ := tube x q mass
  have w (a) (ha : a ∈ Icc t (2*t)) (v) (hv : R.x ≤ v) (hi : v ≤ R.cloud a R.x R.b 0) :=
    (z b a ha v hv hi).2.1
  have ready := R.selectedReady p tu k I mass lp dp s c g bound w kp err
    (price k) late small loss start rate
  have hq := R.selectedQuad p tu k I mass lp dp s c g bound w
  refine ⟨?_,hq.1,ready.2.1,?_⟩
  · rw [R.stepZero]
    exact R.numeratorRange doubleSupport p tu mass I lp g bound err late small
  have y := R.referenceSplit (L := L) (H := H) tu mass k
  have r : R.rise k I L H t ≤ -log (x k)/(704*t) := by
    rw [le_div_iff₀ (by positivity)]
    have e : R.rise k I L H t = R.topRise I L H t + 40*R.loadRate*(-log (x k) - -log t) := by
      unfold rise crossCost topRise
      rw [y.2]
      rw [show R.x k = x k from rfl]
      ring
    rw [e]
    have d : -log t ≤ -log (x k) := neg_le_neg (log_le_log (q k) y.1)
    have l : 704*t*R.topRise I L H t ≤ -log t := start
    have j : 28160*t*R.loadRate ≤ 1 := rate
    linarith only [l,mul_le_mul_of_nonneg_right j (sub_nonneg.mpr d)]
  exact hq.2.mono fun _ h => ⟨h.1,h.2.trans r⟩

end Frame.ScaleData
end SpatialBarrier

end

/-! ### ScaleRestore -/

section

open Real MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H A t T : ℝ}

theorem controlledUpper (p : 0 < t) (I : Finset (Fin n)) :
    S.controlled I doubleLaw t ≤ (∑ k ∈ I, S.x k) + S.creditBound*t^2 := by
  have h (i) : capAverage doubleLaw (S.B i) (S.b i) t ∈ Icc 0 (S.B i*(2*t)^2) := by
    have big := (S.kp i).trans (S.big i).le
    have c : Continuous (fullCap (S.B i) (S.b i)) := by unfold fullCap; fun_prop
    have hi := windowInt doubleSupport p c.continuousOn (mem_of_mem_nhds (bandMem p))
    refine ⟨integral_nonneg (fun _ => le_min (S.bp i) (mul_nonneg big (sq_nonneg _))),?_⟩
    have z := integral_mono_ae hi (integrable_const (S.B i*(2*t)^2))
      (doubleSupport.mono fun r hr => by
        have y := windowScale p hr (mem_of_mem_nhds (bandMem p))
        exact (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.trans y.1).le y.2.le 2) big))
    simpa [capAverage] using! z
  have l (i) := mul_nonneg (S.wp i) (h i).1
  unfold controlled
  apply add_le_add le_rfl
  rw [creditBound,Finset.sum_mul]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => l i)).trans
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (h i).2 (S.wp i)).trans_eq (by ring)

noncomputable def refCost (L H : ℝ) :=
  S.loadRate*(L+3) + n*((∑ i, S.w i*S.K i)*|H|)

theorem refLe (k : Fin n) (lp : 0 ≤ L) (late : 1 ≤ -log (S.x k)) :
    S.referenceError 1 L H k ≤ S.refCost L H * (-log (S.x k)) := by
  have u : S.x k ≤ 1 := by
    by_contra! h
    linarith only [log_pos h,late]
  have j : 0 ≤ S.loadRate := Finset.sum_nonneg fun i _ =>
    mul_nonneg (S.wp i) (add_nonneg (S.kp i) (S.pp i).le)
  have p : 0 ≤ ∑ i, S.w i*S.K i := Finset.sum_nonneg fun i _ => mul_nonneg (S.wp i) (S.kp i)
  have a : L+2-log (S.x k) ≤ (L+3)*(-log (S.x k)) := by
    linarith only [late,mul_le_mul_of_nonneg_left late lp]
  have b : H ≤ |H| *(-log (S.x k)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) late)
  unfold refCost referenceError
  rw [min_eq_left u,one_mul,add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left a j).trans_eq (by rw [mul_assoc])
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b p)
    (Nat.cast_nonneg n)).trans_eq (by ring)

theorem scaleRestore [DecidableEq ι] (I : Finset (Fin n)) (k : Fin n)
    (p : 0 < t) (le : t ≤ T) (late : 1 ≤ -log T) (tu : T ≤ 1)
    (mass : ∑ j, S.x j = T) (kp : ∀ i, 0 < S.K i) (lp : 0 ≤ L) (dp : 0 ≤ D)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A)
    (b : ∀ a ∈ Icc t (2*T), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H) :
    S.selectedBase G I k t ≤ deriv (S.selectedStep G I T k) 0 +
      (40*S.refCost L H*(-log (S.x k))+4/t)*(T-t) +
      4*((∑ j ∈ I, S.x j)+S.creditBound*T^2)/T := by
  have tp := p.trans_le le
  have y (j) : S.x j ≤ T :=
    (Finset.single_le_sum (fun i _ => (S.pos i).le) (Finset.mem_univ j)).trans_eq mass
  have z := S.refLe (H := H) k lp (late.trans (neg_le_neg (log_le_log (S.pos k) (y k))))
  have a (v) (hv : v ∈ Icc t T) := S.baseDerivative (p.trans_le hv.1) k I s c g
    (fun r hr => b r ⟨hv.1.trans hr.1,hr.2.trans (by linarith only [hv.2])⟩)
  have d := (convex_Icc t T).norm_image_sub_le_of_norm_deriv_le (fun v hv => (a v hv).1)
    (C := 40*S.refCost L H*(-log (S.x k))+4/t) (fun v hv => by
      rw [Real.norm_eq_abs]
      apply (a v hv).2.trans
      unfold crossCost
      rw [mul_assoc 40 (S.refCost L H)]
      exact add_le_add (mul_le_mul_of_nonneg_left z (by norm_num))
        (div_le_div_of_nonneg_left (by norm_num) p hv.1))
    (right_mem_Icc.mpr le) (left_mem_Icc.mpr le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr le)] at d
  obtain ⟨τ,hτ,w⟩ := commonSmall (fun i => (S.B i-S.K i)*T/S.P i)
    (fun i => div_pos (mul_pos (sub_pos.mpr (S.big i)) tp) (S.pp i))
  have h := numeratorDerivative I doubleSupport tp tu (fun i => y (S.slot i)) kp
    (lt_min hτ zero_lt_one) (min_le_right _ _) (fun i => (min_le_left _ _).trans (w i).le)
    s g.1 bound c (fun v hv => (g.2 v hv).2) lp dp
  have f := S.jointNumerator tp k I s c g bound dp
    (scaleSeven doubleSupport tp (fun i => y (S.slot i)) kp
      (lt_min hτ zero_lt_one) (min_le_right _ _) (fun i => (min_le_left _ _).trans (w i).le)
      s g.1 bound c (fun v hv => (g.2 v hv).2) lp dp).1 h.1
  have m := mul_le_mul_of_nonneg_left (S.controlledUpper tp I) (by norm_num : (0:ℝ) ≤ 4)
  rw [f.deriv,add_assoc (deriv _ T)]
  unfold selectedBase at *
  linarith only [h.2.1,(abs_le.mp d).2,div_le_div_of_nonneg_right m tp.le]

end SpatialBarrier.Frame.ScaleData

end

/-! ### PriceSpeed -/

section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t L D A H : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem priceSpeed (p : 0 < t) (tu : t ≤ 1) (lp : 0 ≤ L)
    (g : RayControl G L D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) :
    deriv (S.averagedPrice G doubleLaw) t ≤
      20*(L+3-2*log t)*(S.creditBound+n)*t := by
  have b (v) := (abs_of_nonneg (bound v).1).trans_le (bound v).2
  have c : ContinuousOn (S.average G) (Ioi 0) := by
    intro v hv
    have z : 0 < v := hv
    exact ((S.continuousScale (half_pos z) g.1 b (b := 2*v)).continuousAt
      (Icc_mem_nhds (half_lt_self z) (by linarith))).continuousWithinAt
  have h (v) (hv : v ∈ Icc t (2*t)) : |S.average G v - G S.x| ≤
      (L+3-2*log t)*(S.creditBound*t^2+n*t^2) := by
    have z := S.averageError (p.trans_le hv.1) hv.2 tu lp g bound
    exact (abs_of_nonneg (sub_nonneg.mpr z.1)).trans_le z.2
  have z := doubleEstimate c p h
  apply (le_abs_self _).trans
  refine z.2.1.trans_eq ?_
  field_simp

theorem externalUpper (p : 0 < t) (tu : t ≤ 1) (lp : 0 ≤ L)
    (g : RayControl G L D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A)
    (mass : ∑ k, S.x k = t) (I : Finset (Fin n)) :
    deriv (S.numerator G I doubleLaw) t ≤ t*(S.externalCost I L t/2) := by
  have j := S.priceSpeed p tu lp g bound
  have l := (S.externalFirst p I g bound).1
  have h := bonusFirst p l (S.controlledDerivative I doubleSupport p).1
  have e := h.deriv
  change deriv (S.numerator G I doubleLaw) t = _ at e
  rw [e]
  have z := (S.controlledRange doubleSupport p mass I).1
  have d := (S.controlledSecond p I).2.1
  have a := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-4:ℝ) ≤ 0) p.le) z
  have q := neg_nonneg.mpr (log_nonpos p.le tu)
  have r := mul_le_mul_of_nonneg_left ((le_abs_self _).trans d)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) q)
  have b : 0 ≤ S.capMass I := Finset.sum_nonneg fun i _ =>
    mul_nonneg (S.wp i) ((S.kp i).trans (S.big i).le)
  have v := S.creditNonneg
  have w : 0 ≤ (L+3-2*log t)*(S.creditBound+n)*t :=
    mul_nonneg (mul_nonneg (by linarith only [lp,q]) (by positivity)) p.le
  unfold externalCost
  linarith only [a,r,j,w,mul_nonneg p.le b,mul_nonneg p.le v,
    mul_nonneg (mul_nonneg p.le b) q, mul_pos p (one_div_pos.mpr p)]

end SpatialBarrier.Frame.ScaleData

end

/-! ### SelectedUpper -/

section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H A δ : ℝ}

omit [DecidableEq ι] in
theorem riseSmall (tu : t ≤ 1) (k : Fin n) (I : Finset (Fin n))
    (mass : ∑ k, S.x k = t) (start : 704*t*S.topRise I L H t ≤ -log t)
    (rate : 28160*t*S.loadRate ≤ 1) :
    704*t*S.rise k I L H t ≤ -log (S.x k) := by
  have y := S.referenceSplit (L := L) (H := H) tu mass k
  have e : S.rise k I L H t = S.topRise I L H t + 40*S.loadRate*(-log (S.x k) - -log t) := by
    unfold rise crossCost topRise
    rw [y.2]
    ring
  rw [e]
  have d := neg_le_neg (log_le_log (S.pos k) y.1)
  linarith only [start,mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr d)]

theorem selectedUpper (p : 0 < t) (tu : t ≤ 1) (k : Fin n) (I : Finset (Fin n))
    (mass : ∑ k, S.x k = t) (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A)
    (b : ∀ a ∈ Icc t (2*t), ∀ v, S.x ≤ v → v ≤ S.cloud a S.x S.b 0 → WeightedHessian G v H)
    (price : |slopeField G k S.x + log (S.x k)| ≤ L) (late : L ≤ -log t)
    (start : 704*t*S.topRise I L H t ≤ -log t) (rate : 28160*t*S.loadRate ≤ 1) :
    deriv (S.selectedStep G I t k) 0 ≤ 7*(-log (S.x k)) := by
  have a := S.externalFirst p I g bound
  have e := S.jointNumerator p k I s c g
    (fun v => (abs_of_nonneg (bound v).1).trans_le (bound v).2) dp a.1 a.2
  rw [e.deriv]
  have z := S.externalUpper p tu lp g bound mass I
  have h := S.ownMeanError p k s c g b
  have r := S.riseSmall tu k I mass start rate
  have d := neg_le_neg (log_le_log (S.pos k)
    (S.referenceSplit (L := L) (H := H) tu mass k).1)
  have j : 4*(-log t)*(if k ∈ I then (1:ℝ) else 0) ≤ 4*(-log t) := by
    split
    · rw [mul_one]
    rw [mul_zero]
    exact mul_nonneg (by norm_num) (lp.trans late)
  unfold rise crossCost at r
  linarith only [r,j,z,d,late,lp,(abs_le.mp price).2,(abs_le.mp h).2,
    (abs_nonneg _).trans h,p,mul_pos p (div_pos (by norm_num : (0:ℝ) < 4) p)]

end SpatialBarrier.Frame.ScaleData

end

/-! ### SliceMean -/

section

open Real Set Filter Topology
namespace SpatialBarrier

variable {J : Type*} [Fintype J] {t Y B δ : ℝ} {f : ℝ → ℝ}

noncomputable def patchMean (w : J → ℝ) (g : J → ℝ → ℝ) (z : ℝ) :=
  ∑ i, w i*g i z

theorem sliceMean {w b : J → ℝ} {g : J → ℝ → ℝ} (p : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (h : ∀ i, SliceBounds (g i) t Y (b i)) :
    SliceBounds (patchMean w g) t Y (∑ i, w i*b i) := by
  have d : HasDerivAt (patchMean w g) (∑ i, w i*deriv (g i) 0) 0 :=
    HasDerivAt.fun_sum fun i _ => (h i).2.1.hasDerivAt.const_mul (w i)
  have m (c : ℝ) : ∑ i, w i*c = c := by rw [← Finset.sum_mul,mass,one_mul]
  refine ⟨⟨(m _).symm.le.trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i).1.1 (p i)),(Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i).1.2 (p i)).trans_eq (m _)⟩,d.differentiableAt,?_,?_⟩
  · rw [d.deriv]
    exact (m _).symm.le.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i).2.2.1 (p i))
  filter_upwards [eventually_all.mpr fun i => (h i).2.2.2] with z hz
  have e : quadraticRemainder (patchMean w g) 0 z =
      ∑ i, w i*quadraticRemainder (g i) 0 z := by
    unfold quadraticRemainder
    rw [d.deriv]
    unfold patchMean
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  constructor
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (hz i).1 (p i)
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hz i).2 (p i)).trans_eq (m _)

theorem sliceOuter (p : 0 < t) (q : 0 < -log t) (y : -log t ≤ Y)
    (h : SliceBounds f t Y B) (r : 0 < δ) :
    ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder (outer δ ∘ f) 0 z ∈
      Icc (outerWeight δ (f 0)/f 0*(deriv f 0)^2/16)
        (outerWeight δ (f 0)/f 0*(deriv f 0)^2 + outerWeight δ (f 0)*B) := by
  have u := (half_pos (mul_pos p q)).trans_le h.1.1
  have yp := q.trans_le y
  have v := (half_pos yp).trans_le h.2.2.1
  refine outerEight r u h.2.1.hasDerivAt v ?_ h.2.2.2
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have a := mul_le_mul_of_nonneg_right h.1.2 yp.le
  have j := mul_le_mul_of_nonneg_left y (mul_pos p yp).le
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos yp).le h.2.2.1 2) p.le
  linarith only [a,j,k]

end SpatialBarrier

end

/-! ### PatchGood -/

section

open Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier

def GoodSlice (f : ℝ → ℝ) (t y C : ℝ) : Prop :=
  SliceBounds f t (-log y) (C/y+(-log y)/(704*t)) ∧ deriv f 0 ≤ 7*(-log y)

namespace Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H A : ℝ}

noncomputable def curveMax (D : ℝ) := |2*S.curveCost D 0|+1

theorem patchGood (I : Finset (Fin n)) (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) (kp : ∀ i, 0 < S.K i)
    (near : ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) →
      |G x - ideal x| ≤ n*L*‖x‖ ∧ WeightedHessian G x H ∧
        ∀ k, |slopeField G k x + log (x k)| ≤ L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x (q : x ∈ positiveCone (Fin n)), ∑ k, x k = t →
      ∀ b (u : ∀ i, 0 ≤ b i) (k : Fin n),
      GoodSlice ((S.input x b q u).selectedStep G I t k) t (x k) (S.curveMax D) := by
  have cc : Continuous (fun t => 2*S.curveCost D (2*t)) := by unfold curveCost loadBound; fun_prop
  have z : 2*S.curveCost D (2*0) < S.curveMax D := by
    rw [mul_zero]
    exact (le_abs_self _).trans_lt (lt_add_one _)
  filter_upwards [self_mem_nhdsWithin,S.lateCosts I L H,S.cloudTube near,
    S.patchSlice I lp dp s c g bound kp near,logDominates (fun _ => L) continuousAt_const,
    (cc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds z)]
    with t pt h tube patch lt hc
  have p : 0 < t := pt
  obtain ⟨tu,_,_,_,start,rate⟩ := h
  intro x q mass b u k
  let R := S.input x b q u
  obtain ⟨⟨_,_,price⟩,seg⟩ := tube x q mass
  have w (a) (ha : a ∈ Icc t (2*t)) (v) (hv : R.x ≤ v) (hi : v ≤ R.cloud a R.x R.b 0) :=
    (seg b a ha v hv hi).2.1
  have j := patch x q mass b u k
  refine ⟨⟨j.1,j.2.1,j.2.2.1,?_⟩,R.selectedUpper p tu k I mass lp dp s c g bound w
    (price k) lt start rate⟩
  have r : R.rise k I L H t ≤ -log (x k)/(704*t) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact R.riseSmall tu k I mass start rate
  have a : R.swing D t k ≤ S.curveMax D / x k := by
    change S.curveCost D (2*t)/(x k/2) ≤ _
    rw [show S.curveCost D (2*t)/(x k/2) = 2*S.curveCost D (2*t)/x k by ring]
    exact div_le_div_of_nonneg_right (le_of_lt hc) (q k).le
  exact j.2.2.2.mono fun _ hz => ⟨(neg_le_neg (add_le_add a r)).trans hz.1,hz.2⟩

end Frame.ScaleData
end SpatialBarrier

end

/-! ### UpperEight -/

section

open Real Set Filter Topology
namespace SpatialBarrier

variable {t y C H W v Y T δ : ℝ} {f : ℝ → ℝ}

theorem upperEight (p : 0 < t) (q : 0 < y) (u : 1 ≤ T) (j : T ≤ Y)
    (a : t*T/2 ≤ H) (b : H ≤ 11*t*T) (c : 0 ≤ C)
    (r : W ≤ 1/H) (vp : 0 < v) (h : v ≤ 7*Y) :
    W/H*v^2 + W*(C/y + Y/(704*t)) ≤ 2*C/(t*y)+50*(Y/H)^2 := by
  have tp := zero_lt_one.trans_le u
  have yp := tp.trans_le j
  have hp := (half_pos (mul_pos p tp)).trans_le a
  have m : W ≤ 2/t := by
    apply r.trans
    rw [div_le_div_iff₀ hp p]
    linarith only [a,mul_le_mul_of_nonneg_left u p.le]
  have i : W/H*v^2 ≤ 49*(Y/H)^2 := by
    apply (mul_le_mul (div_le_div_of_nonneg_right r hp.le)
      (pow_le_pow_left₀ vp.le h 2) (sq_nonneg _) (by positivity)).trans_eq
    ring
  have k : W*(C/y) ≤ 2*C/(t*y) := by
    exact (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ C/y)).trans_eq (by ring)
  have z : W*(Y/(704*t)) ≤ (Y/H)^2 := by
    apply (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ Y/(704*t))).trans
    field_simp
    linarith only [b,mul_le_mul_of_nonneg_left j p.le,mul_pos p yp]
  rw [mul_add W]
  linarith only [i,k,z]

theorem normalizedEight (p : 0 < t) (q : 0 < y) (u : 1 ≤ -log t) (j : y ≤ t)
    (a : t*(-log t)/2 ≤ H) (c : 0 ≤ C) :
    y^2*(2*C/(t*y)+50*((-log y)/H)^2) ≤ 2*C+200 := by
  have tp := zero_lt_one.trans_le u
  have yp := tp.trans_le (neg_le_neg (log_le_log q j))
  have hp := (half_pos (mul_pos p tp)).trans_le a
  have h := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at h
  have l := mul_le_mul_of_nonneg_right h q.le
  rw [sub_mul,sub_mul, div_mul_cancel₀ _ q.ne'] at l
  have e : y*((-log y)/H) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [a,l,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr j)]
  have k : y^2*(2*C/(t*y)) ≤ 2*C := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg c q.le)]
  rw [mul_add]
  linarith only [k,pow_le_pow_left₀ (mul_nonneg q.le (div_nonneg yp.le hp.le)) e 2]

end SpatialBarrier

end

/-! ### GoodEight -/

section

open Real Set Filter Topology
namespace SpatialBarrier

variable {J : Type*} [Fintype J] {t y C δ : ℝ} {f : ℝ → ℝ}

theorem goodMean {w b : J → ℝ} {g : J → ℝ → ℝ} (p : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (h : ∀ i, GoodSlice (g i) t y (b i)) :
    GoodSlice (patchMean w g) t y (∑ i, w i*b i) := by
  have d : HasDerivAt (patchMean w g) (∑ i, w i*deriv (g i) 0) 0 :=
    HasDerivAt.fun_sum fun i _ => (h i).1.2.1.hasDerivAt.const_mul (w i)
  have m (c : ℝ) : ∑ i, w i*c = c := by rw [← Finset.sum_mul,mass,one_mul]
  constructor
  · have a := sliceMean p mass fun i => (h i).1
    have e : (∑ i, w i*(b i/y+(-log y)/(704*t))) =
        (∑ i, w i*b i)/y+(-log y)/(704*t) := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [m (-log y/(704*t)),Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
    rw [e] at a
    exact a
  rw [d.deriv]
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i).2 (p i)).trans_eq (m _)

def EightBounds (f : ℝ → ℝ) (t y C δ : ℝ) :=
  ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder (outer δ ∘ f) 0 z ∈
    Icc (outerWeight δ (f 0)/f 0*(-log y)^2/64)
      (2*C/(t*y)+50*((-log y)/f 0)^2) ∧
    y^2*quadraticRemainder (outer δ ∘ f) 0 z ≤ 2*C+200

theorem goodEight (p : 0 < t) (q : 0 < y) (u : 1 ≤ -log t) (j : y ≤ t)
    (c : 0 ≤ C) (h : GoodSlice f t y C) (r : 0 < δ) : EightBounds f t y C δ := by
  have tp := zero_lt_one.trans_le u
  have d := neg_le_neg (log_le_log q j)
  have yp := tp.trans_le d
  have a := h.1.1
  have hp := (half_pos (mul_pos p tp)).trans_le a.1
  have l := h.1.2.2.1
  have v := (half_pos yp).trans_le l
  obtain ⟨wp,w,_⟩ := outerBounds r hp
  have b := upperEight p q u d a.1 a.2 c w v h.2
  filter_upwards [sliceOuter p tp d h.1 r] with z hz
  have hi := hz.2.trans b
  refine ⟨⟨le_trans ?_ hz.1,hi⟩,(mul_le_mul_of_nonneg_left hi (sq_nonneg y)).trans
    (normalizedEight p q u j a.1 c)⟩
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos yp).le l 2)
    (div_pos wp hp).le]

end SpatialBarrier

end

/-! ### LocalSupportMono -/

section

open Set Filter Topology
namespace SpatialBarrier

variable {a b : ℝ} {f d : ℝ → ℝ}

theorem localSupportMono (c : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝[≠] (0:ℝ), f x + z*d x < f (x+z)) :
    MonotoneOn d (Icc a b) := by
  intro x hx y hy xy
  by_contra! e
  obtain ⟨m,l,r⟩ := exists_between e
  have i : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have j : ContinuousOn (fun t => f t-t*m) (Icc x y) :=
    (c.mono i).sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨v,hv,w⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr xy) j
  have k := h v (i hv)
  by_cases u : m ≤ d v
  · have vy : v < y := hv.2.lt_of_ne fun eq => by rw [eq] at u; exact l.not_ge u
    have p := k.filter_mono (nhdsGT_le_nhdsNE 0)
    have s : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
    have t : ∀ᶠ z in 𝓝[>] (0:ℝ), z < y-v :=
      (gt_mem_nhds (sub_pos.mpr vy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨z,hz,zp,zt⟩ := (p.and (s.and t)).exists
    have q : f (v+z)-(v+z)*m ≤ f v-v*m :=
      w (show v+z ∈ Icc x y from ⟨hv.1.trans (le_add_of_nonneg_right zp.le),by linarith⟩)
    linarith only [hz,q,mul_le_mul_of_nonneg_left u zp.le]
  have xv : x < v := hv.1.lt_of_ne fun eq => by rw [← eq] at u; exact u r.le
  have p := k.filter_mono (nhdsLT_le_nhdsNE 0)
  have s : ∀ᶠ z in 𝓝[<] (0:ℝ), z < 0 := self_mem_nhdsWithin
  have t : ∀ᶠ z in 𝓝[<] (0:ℝ), x-v < z :=
    (lt_mem_nhds (sub_neg.mpr xv)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,zp,zt⟩ := (p.and (s.and t)).exists
  have q : f (v+z)-(v+z)*m ≤ f v-v*m :=
    w (show v+z ∈ Icc x y from ⟨by linarith,(add_le_of_nonpos_right zp.le).trans hv.2⟩)
  linarith only [hz,q,mul_le_mul_of_nonpos_left (not_le.mp u).le zp.le]

end SpatialBarrier

end

/-! ### RemainderAC -/

section

open Set Filter Topology
open scoped NNReal
namespace SpatialBarrier

variable {a b K : ℝ} {f : ℝ → ℝ}

theorem remainderAC (ab : a ≤ b) (kp : 0 ≤ K) (c : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ᶠ z in 𝓝[≠] (0:ℝ), quadraticRemainder f x z ∈ Ioo 0 K) :
    MonotoneOn (deriv f) (Icc a b) ∧ AbsolutelyContinuousOnInterval (deriv f) a b := by
  have lo : MonotoneOn (deriv f) (Icc a b) := by
    apply localSupportMono c
    intro x hx
    filter_upwards [h x hx,self_mem_nhdsWithin] with z hz nz
    have p := sq_pos_of_ne_zero (show z ≠ 0 from nz)
    have l := (lt_div_iff₀ p).mp hz.1
    linarith only [l]
  have hi : MonotoneOn (fun x => 2*K*x-deriv f x) (Icc a b) := by
    apply localSupportMono (f := fun x => K*x^2-f x) (ContinuousOn.sub (by fun_prop) c)
    intro x hx
    filter_upwards [h x hx,self_mem_nhdsWithin] with z hz nz
    have p := sq_pos_of_ne_zero (show z ≠ 0 from nz)
    have l := (div_lt_iff₀ p).mp hz.2
    linarith only [l]
  have w (x y) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (xy : x ≤ y) :
      dist (deriv f x) (deriv f y) ≤ 2*K*dist x y := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr xy),
      abs_of_nonpos (sub_nonpos.mpr (lo hx hy xy))]
    linarith only [hi hx hy xy]
  have e : LipschitzOnWith (⟨2*K, by positivity⟩ : ℝ≥0) (deriv f) (uIcc a b) := by
    rw [uIcc_of_le ab]
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rcases le_total x y with xy | yx
    · exact w x y hx hy xy
    rw [dist_comm,dist_comm x]
    exact w y x hy hx yx
  exact ⟨lo,e.absolutelyContinuousOnInterval⟩

end SpatialBarrier

end

/-! ### WeakQuadratic -/

section

open Set Filter Topology MeasureTheory
open scoped NNReal
namespace SpatialBarrier

variable {a b K : ℝ} {f L U : ℝ → ℝ}

theorem weakQuadratic (ab : a ≤ b) (kp : 0 ≤ K)
    (d : ∀ x ∈ Icc a b, ∀ᶠ v in 𝓝 x, DifferentiableAt ℝ f v)
    (h : ∀ x ∈ Icc a b, 0 < L x ∧ ∀ᶠ z in 𝓝[≠] (0:ℝ),
      quadraticRemainder f x z ∈ Icc (L x) (U x) ∧ quadraticRemainder f x z < K) :
    AbsolutelyContinuousOnInterval f a b ∧ AbsolutelyContinuousOnInterval (deriv f) a b ∧
    ∀ᵐ x ∂volume.restrict (Icc a b), deriv (deriv f) x/2 ∈ Icc (L x) (U x) := by
  have df (x) (hx : x ∈ Icc a b) := (d x hx).self_of_nhds
  have c : ContinuousOn f (Icc a b) :=
    fun x hx => (df x hx).continuousAt.continuousWithinAt
  obtain ⟨m,w⟩ := remainderAC ab kp c (fun x hx => (h x hx).2.mono
    fun _ hz => ⟨(h x hx).1.trans_le hz.1.1,hz.2⟩)
  refine ⟨?_,w,?_⟩
  · have l : LipschitzOnWith (max ‖deriv f a‖₊ ‖deriv f b‖₊) f (uIcc a b) := by
      rw [uIcc_of_le ab]
      apply (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le df
      intro x hx
      have i := m (left_mem_Icc.mpr ab) hx hx.1
      have j := m hx (right_mem_Icc.mpr ab) hx.2
      rcases le_total 0 (deriv f x) with p | p
      · apply le_max_of_le_right
        rw [← NNReal.coe_le_coe,coe_nnnorm,coe_nnnorm,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg p]
        exact j.trans (le_abs_self _)
      apply le_max_of_le_left
      rw [← NNReal.coe_le_coe,coe_nnnorm,coe_nnnorm,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonpos p]
      exact (neg_le_neg i).trans (neg_le_abs _)
    exact l.absolutelyContinuousOnInterval
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae w.ae_differentiableAt]
    with x hx dx
  rw [uIcc_of_le ab] at dx
  exact isClosed_Icc.mem_of_tendsto (quadraticLimit (d x hx) (dx hx).hasDerivAt)
    ((h x hx).2.mono fun _ z => z.1)

end SpatialBarrier

end

/-! ### LineBounds -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {x t C δ a b : ℝ} {F : ℝ → ℝ}

def SliceAt (F : ℝ → ℝ) (C t x : ℝ) :=
  0 < x ∧ x ≤ t ∧ 1 ≤ -log t ∧ GoodSlice (fun z => F (x+z)) t x C

theorem unshift {f : ℝ → ℝ} (d : DifferentiableAt ℝ (fun z => f (x+z)) 0) :
    HasDerivAt f (deriv (fun z => f (x+z)) 0) x := by
  have h := d.hasDerivAt
  have k : HasDerivAt (fun z => f (x+z)) (deriv (fun z => f (x+z)) 0) ((fun y => y-x) x) := by
    simpa using! h
  have j := HasDerivAt.comp (h := fun y => y-x) x k ((hasDerivAt_id' x).sub_const x)
  have e : (fun z => f (x+z)) ∘ (fun y => y-x) = f := by
    ext y
    simp only [Function.comp_apply]
    congr 1
    ring
  rw [e,mul_one] at j
  exact j

theorem sliceDiff (h : SliceAt F C t x) :
    0 < F x ∧ DifferentiableAt ℝ F x ∧ 0 < deriv F x := by
  obtain ⟨xp,xt,l,g⟩ := h
  have tp := xp.trans_le xt
  have p := zero_lt_one.trans_le l
  have d := unshift g.1.2.1
  have a := (half_pos (mul_pos tp p)).trans_le g.1.1.1
  simp only [add_zero] at a
  refine ⟨a,d.differentiableAt,?_⟩
  rw [d.deriv]
  exact (half_pos (p.trans_le (neg_le_neg (log_le_log xp xt)))).trans_le g.1.2.2.1

noncomputable def lowerRate (F : ℝ → ℝ) (δ x : ℝ) :=
  outerWeight δ (F x)/F x*(-log x)^2/64

noncomputable def upperRate (F : ℝ → ℝ) (C t x : ℝ) :=
  2*C/(t*x)+50*((-log x)/F x)^2

theorem lineBounds (h : SliceAt F C t x) (c : 0 ≤ C) (r : 0 < δ) :
    0 < lowerRate F δ x ∧ ∀ᶠ z in 𝓝[≠] (0:ℝ),
      quadraticRemainder (outer δ ∘ F) x z ∈ Icc (lowerRate F δ x) (upperRate F C t x) ∧
      x^2*quadraticRemainder (outer δ ∘ F) x z ≤ 2*C+200 := by
  obtain ⟨hp,d,_⟩ := sliceDiff h
  obtain ⟨xp,xt,l,g⟩ := h
  have dv := (outerDerivative r hp).differentiableAt.comp x d
  have u : HasDerivAt (outer δ ∘ F) (deriv (outer δ ∘ F) x) (x+0) := by
    rw [add_zero]
    exact dv.hasDerivAt
  have e : deriv (outer δ ∘ (fun z => F (x+z))) 0 = deriv (outer δ ∘ F) x := by
    simpa only [mul_one] using! (u.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)).deriv
  have wp := (outerBounds r hp).1
  have yp := (zero_lt_one.trans_le l).trans_le (neg_le_neg (log_le_log xp xt))
  refine ⟨by unfold lowerRate; positivity,?_⟩
  filter_upwards [goodEight (xp.trans_le xt) xp l xt c g r] with z hz
  unfold quadraticRemainder at hz ⊢
  rw [e] at hz
  simpa only [Function.comp_apply,zero_add,add_zero,lowerRate,upperRate] using! hz

end SpatialBarrier

end

/-! ### WeakEight -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b : ℝ} {F t : ℝ → ℝ}

def LineData (F t : ℝ → ℝ) (C a b : ℝ) :=
  ∀ x ∈ Icc a b, ∀ᶠ v in 𝓝 x, SliceAt F C (t v) v

theorem weakEight (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ) :
    AbsolutelyContinuousOnInterval (outer δ ∘ F) a b ∧
    AbsolutelyContinuousOnInterval (deriv (outer δ ∘ F)) a b ∧
    ∀ᵐ x ∂volume.restrict (Icc a b), deriv (deriv (outer δ ∘ F)) x/2 ∈
      Icc (lowerRate F δ x) (upperRate F C (t x) x) ∧
      x^2*(deriv (deriv (outer δ ∘ F)) x/2) ≤ 2*C+200 := by
  have p := ((h a (left_mem_Icc.mpr ab)).self_of_nhds).1
  have d (x) (hx : x ∈ Icc a b) : ∀ᶠ v in 𝓝 x, DifferentiableAt ℝ (outer δ ∘ F) v := by
    filter_upwards [h x hx] with v hv
    have e := sliceDiff hv
    exact (outerDerivative r e.1).differentiableAt.comp v e.2.1
  let K := (2*C+200)/a^2+1
  have u (x) (hx : x ∈ Icc a b) := lineBounds (h x hx).self_of_nhds c r
  have w (x) (hx : x ∈ Icc a b) :
      0 < lowerRate F δ x ∧ ∀ᶠ z in 𝓝[≠] (0:ℝ),
        quadraticRemainder (outer δ ∘ F) x z ∈
          Icc (lowerRate F δ x) (upperRate F C (t x) x) ∧
        quadraticRemainder (outer δ ∘ F) x z < K := by
    refine ⟨(u x hx).1,?_⟩
    filter_upwards [(u x hx).2] with z hz
    have xp := p.trans_le hx.1
    refine ⟨hz.1,lt_of_le_of_lt ?_ (lt_add_one _)⟩
    exact ((le_div_iff₀ (sq_pos_of_pos xp)).mpr (by rw [mul_comm]; exact hz.2)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos p)
        (pow_le_pow_left₀ p.le hx.1 2))
  obtain ⟨s,j,k⟩ := weakQuadratic ab (show 0 ≤ K by unfold K; positivity) d w
  refine ⟨s,j,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,k,ae_restrict_of_ae j.ae_differentiableAt]
    with x hx hk hj
  rw [uIcc_of_le ab] at hj
  have l := quadraticLimit (d x hx) (hj hx).hasDerivAt
  exact ⟨hk,le_of_tendsto (l.const_mul (x^2)) ((u x hx).2.mono fun _ hz => hz.2)⟩

end SpatialBarrier

end

/-! ### SharpRate -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {x t C H : ℝ}

theorem logRatio (p : 0 < x) (q : x ≤ t) (u : 1 ≤ -log t) :
    x*(-log x)^2 ≤ 4*t*(-log t)^2 := by
  have tp := p.trans_le q
  have yp := zero_lt_one.trans_le (u.trans (neg_le_neg (log_le_log p q)))
  have a := sqrt_pos_of_pos p
  have b := sqrt_pos_of_pos tp
  have h := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne',log_sqrt tp.le,log_sqrt p.le] at h
  have l := mul_le_mul_of_nonneg_right h a.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ a.ne'] at l
  have j := mul_le_mul_of_nonneg_right u (sub_nonneg.mpr (sqrt_le_sqrt q))
  have i : √x*(-log x) ≤ 2*√t*(-log t) := by
    linarith only [j,l,a,mul_pos a (zero_lt_one.trans_le u)]
  have w := pow_le_pow_left₀ (mul_pos a yp).le i 2
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt p.le,sq_sqrt tp.le] at w
  norm_num at w ⊢
  exact w

theorem sharpRate {F : ℝ → ℝ} (h : SliceAt F C t x) :
    upperRate F C t x ≤ (2*C+800)/(t*x) := by
  obtain ⟨p,q,u,g⟩ := h
  have tp := p.trans_le q
  have a : t*(-log t)/2 ≤ F x := by simpa using! g.1.1.1
  have b := half_pos (mul_pos tp (zero_lt_one.trans_le u))
  have hp := b.trans_le a
  unfold upperRate
  rw [add_div (2*C)]
  apply add_le_add le_rfl
  rw [div_pow,← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos tp p)]
  linarith only [pow_le_pow_left₀ b.le a 2,mul_le_mul_of_nonneg_left (logRatio p q u) tp.le]

end SpatialBarrier

end

/-! ### ProbeLog -/

section

open Real Set
namespace SpatialBarrier

variable {p t a y K P B A c u L : ℝ}

noncomputable def probe (p a y K P : ℝ) := max (p-K*a*y) 0/(P*a)

theorem probeCover (pp : 0 < p) (tp : 0 < t) (ap : 0 < a) (hi : a ≤ 2*t)
    (yp : 0 ≤ y) (kp : 0 ≤ K) (rp : 0 < P) (bound : 2*(K+P) ≤ A)
    (yu : y ≤ u) (alt : u = y ∨ u ≤ c*p/t) (small : 2*(K+2*P)*c ≤ 1) :
    2*(u-y) ≤ probe p a y K P ∧ p/(A*t) ≤ y + probe p a y K P := by
  have v := extraJump y u p t a 1 P K c yp yu alt pp.le tp ap hi one_pos rp kp
    (by simpa using! small)
  rw [div_one] at v
  refine ⟨v,?_⟩
  have w : 0 ≤ probe p a y K P := (mul_nonneg (by norm_num) (sub_nonneg.mpr yu)).trans v
  have j : 0 < A := lt_of_lt_of_le (by positivity) bound
  rw [div_le_iff₀ (mul_pos j tp)]
  have d : p-K*a*y ≤ probe p a y K P*(P*a) := by
    unfold probe
    rw [div_mul_cancel₀ _ (mul_pos rp ap).ne']
    exact le_max_left _ _
  have l : (K+P)*a ≤ A*t := by
    linarith only [mul_le_mul_of_nonneg_left hi (add_nonneg kp rp.le),
      mul_le_mul_of_nonneg_right bound tp.le]
  linarith only [d,mul_le_mul_of_nonneg_left l (add_nonneg yp w),
    mul_nonneg (mul_nonneg kp ap.le) w,mul_nonneg (mul_nonneg rp.le ap.le) yp]

theorem probeLog (pp : 0 < p) (tp : 0 < t) (j : 0 < A) (l : 0 ≤ L)
    (late : 1 ≤ -log t) (big : p ≤ A*t^2) :
    √p*(L+2-log (p/(A*t))+4*(-log t)) ≤ 2*√A*(L+7)*t*(-log t) := by
  let x := p/(A*t)
  have xp : 0 < x := by unfold x; positivity
  have e : x ≤ t := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    exact big.trans_eq (by ring)
  have z := neg_le_neg (log_le_log xp e)
  have q := late.trans z
  have b : √p*(-log x) ≤ 2*√A*t*(-log t) := by
    have h := mul_le_mul_of_nonneg_left (logRatio xp e late) (mul_pos j tp).le
    have w : A*t*x = p := mul_div_cancel₀ _ (mul_pos j tp).ne'
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (zero_le_one.trans late))
    rw [mul_pow,sq_sqrt pp.le,mul_pow,mul_pow,mul_pow,sq_sqrt j.le]
    linarith only [h,congrArg (fun s => s*(-log x)^2) w]
  have v : L+2-log x+4*(-log t) ≤ (L+7)*(-log x) := by
    linarith only [q,z,mul_le_mul_of_nonneg_left q l]
  exact (mul_le_mul_of_nonneg_left v (sqrt_nonneg p)).trans
    (by linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ L+7 by positivity)])

end SpatialBarrier

end

/-! ### OutputCompare -/

section

open MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a L D : ℝ} {G : (Fin n → ℝ) → ℝ} {x y : Fin n → ℝ} {b : ι → ℝ}

theorem cloudInput (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (m : ι → ℕ) (k : Fin n) :
    S.cloud a x b m k = countInput ((S.input x b q u).credit a k) (fun i => S.K i*a)
      (fun i => S.P i*a) S.w m (x k) :=
  (congrFun ((S.input x b q u).sampleEq p m) k).symm

theorem cloudCompare (p : 0 < a) (q : x ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (h : y ∈ positiveCone (Fin n)) (k : Fin n) (yk : x k ≤ y k)
    (same : ∀ j, j ≠ k → y j = x j) (short : ∑ i, S.w i*(S.K i*a) ≤ 1)
    {v : ℝ} (le : 2*(y k-x k) ≤ v) (m : ι → ℕ) :
    ∃ r ≥ (0:ℝ), stepPoint (S.cloud a x b m) k v = stepPoint (S.cloud a y b m) k r := by
  have e (j) : S.cloud a y b m j = countInput ((S.input x b q u).credit a j)
      (fun i => S.K i*a) (fun i => S.P i*a) S.w m (y j) := S.cloudInput p h u m j
  refine ⟨S.cloud a x b m k+v-S.cloud a y b m k,?_,?_⟩
  · apply sub_nonneg.mpr
    rw [e,S.cloudInput p q u m k]
    exact (countInputGrowth _ _ _ _ m (fun i => mul_nonneg (S.kp i) p.le)
      (fun i => (mul_pos (S.pp i) p).le) S.wp short _ _ yk).trans
      (add_le_add le_rfl le)
  ext j
  by_cases l : j = k
  · rw [l,stepDiag,stepDiag]
    ring
  simp only [stepPoint,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne l,smul_zero,add_zero]
  rw [e j,same j l,S.cloudInput p q u m j]

noncomputable def shiftedPrice (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ)
    (b : ι → ℝ) (k : Fin n) (v : ℝ) :=
  ∫ m, partialPrice (fderiv ℝ G (stepPoint (S.cloud a x b m) k v)) k ∂countsLaw (S.r a)

theorem outputCompare [DecidableEq ι] (p : 0 < a) (q : x ∈ positiveCone (Fin n))
    (u : ∀ i, 0 ≤ b i) (h : y ∈ positiveCone (Fin n)) (k : Fin n) (yk : x k ≤ y k)
    (same : ∀ j, j ≠ k → y j = x j) (short : ∑ i, S.w i*(S.K i*a) ≤ 1)
    {v : ℝ} (le : 2*(y k-x k) ≤ v) (g : RayControl G L D) (s : SupportsCone G) :
    S.shiftedPrice G a x b k v ≤ S.ownSlope G a y b k := by
  let f := fun m => partialPrice (fderiv ℝ G (stepPoint (S.cloud a x b m) k v)) k
  have vp := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr yk)).trans le
  have e (m) : f m ≤ S.priceAt G a y b k m := by
    obtain ⟨r,rp,w⟩ := S.cloudCompare p q u h k yk same short le m
    unfold f
    rw [w]
    exact (s.step (S.cloudPos p h u m).2 _ rp).2
  have z (m) : 0 ≤ f m :=
    ((g.2 _ (stepPos (S.cloudPos p q u m).2 k vp)).2.1 k).1
  have l := S.priceRange p h u g k
  have i : S.shiftedPrice G a x b k v ≤ S.meanPrice G a y b k :=
    integral_mono (countBounded (fun m => (abs_of_nonneg (z m)).trans_le
      ((e m).trans (l m).2))) (countBounded (fun m =>
      (abs_of_nonneg (l m).1).trans_le (l m).2)) e
  unfold ownSlope
  refine i.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_))
  have w := S.movedRange p h u g s j
  exact mul_nonneg (by simp [Pi.single_apply]; split <;> norm_num)
    (mul_nonneg (mul_nonneg (mul_nonneg (S.wp _) (S.kp _)) p.le) (sub_nonneg.mpr w.2.1))

end SpatialBarrier.Frame.ScaleData

end

/-! ### OfferedPrice -/

section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a L D p τ : ℝ}

noncomputable def offered (G : (Fin n → ℝ) → ℝ) (i : ι) (p a : ℝ) :=
  S.shiftedPrice G a S.x S.b (S.slot i) (probe p a (S.x (S.slot i)) (S.K i) (S.P i))

theorem shiftedRange (ap : 0 < a) (g : RayControl G L D) (k : Fin n)
    {v : ℝ} (vp : 0 ≤ v) (tp : 0 < τ) (tu : τ ≤ 1) (low : τ ≤ S.x k + v) (m : ι → ℕ) :
    slopeField G k (stepPoint (S.cloud a S.x S.b m) k v) ∈ Icc 0 (L+2-log τ) := by
  have z := S.cloudPos ap S.pos S.bp m
  have j := (g.2 _ (stepPos z.2 k vp)).2
  refine ⟨(j.1 k).1,j.above tp tu k ?_⟩
  rw [stepDiag]
  exact low.trans (add_le_add (z.1 k) le_rfl)

theorem offeredRange (ap : 0 < a) (g : RayControl G L D) (i : ι)
    (tp : 0 < τ) (tu : τ ≤ 1)
    (low : τ ≤ S.x (S.slot i) + probe p a (S.x (S.slot i)) (S.K i) (S.P i)) :
    S.offered G i p a ∈ Icc 0 (L+2-log τ) := by
  have h := S.shiftedRange ap g (S.slot i)
    (div_nonneg (le_max_right _ _) (mul_pos (S.pp i) ap).le) tp tu low
  have j := integral_mono (μ := countsLaw (S.r a))
    (countBounded (fun m => (abs_of_nonneg (h m).1).trans_le (h m).2))
    (integrable_const (L+2-log τ)) (fun m => (h m).2)
  refine ⟨integral_nonneg (fun m => (h m).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using! j

theorem offeredContinuous (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (i : ι) (p : ℝ) :
    ContinuousOn (S.offered G i p) (Ioi 0) := by
  let k := S.slot i
  let v := fun a => probe p a (S.x k) (S.K i) (S.P i)
  let f := fun a m => stepPoint (S.cloud a S.x S.b m) k (v a)
  have vp (r : ℝ) (hr : 0 < r) : 0 ≤ v r :=
    div_nonneg (le_max_right _ _) (mul_pos (S.pp i) hr).le
  have vc : ContinuousOn v (Ioi 0) := by
    unfold v probe
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun r hr => (mul_pos (S.pp i) hr).ne')
  have fc (m) : ContinuousOn (fun a => f a m) (Ioi 0) :=
    (S.cloudContinuous m).add (vc.smul continuousOn_const)
  intro t ht
  have tp : 0 < t := ht
  have sub : Icc (t/2) (2*t) ⊆ Ioi 0 := fun _ h => (half_pos tp).trans_le h.1
  have h (m) : ContinuousOn (fun r => slopeField G k (f r m)) (Icc (t/2) (2*t)) := by
    intro r hr
    have l : S.x ≤ f r m := fun j => ((S.cloudPos (sub hr) S.pos S.bp m).1 j).trans
      (le_add_of_nonneg_right (mul_nonneg (vp r (sub hr))
        (show 0 ≤ (Pi.single k 1 : Fin n → ℝ) j by simp [Pi.single_apply]; split <;> norm_num)))
    exact (S.priceControl k c (fun v hv => (g.2 v hv).2) _ l).2.1.continuousAt.tendsto.comp
      ((fc m).mono sub r hr)
  have u (r) (hr : r ∈ Icc (t/2) (2*t)) := S.shiftedRange (sub hr) g k (vp r (sub hr))
    (lt_min (S.pos k) one_pos) (min_le_right _ _)
    ((min_le_left _ _).trans (le_add_of_nonneg_right (vp r (sub hr))))
  exact ((S.lawContinuous (fun r m => slopeField G k (f r m)) h
    (fun r hr m => (abs_of_nonneg (u r hr m).1).trans_le (u r hr m).2)).continuousAt
      (Icc_mem_nhds (half_lt_self tp) (by linarith))).continuousWithinAt

end SpatialBarrier.Frame.ScaleData

end

/-! ### Demand -/

section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t a L D p A c : ℝ}

noncomputable def demandAt (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (i : ι)
    (t p a : ℝ) :=
  if p ≤ S.B i*a^2 then S.offered G i p a +
    4*(-log t)*(if S.slot i ∈ I then 1 else 0) else 0

noncomputable def demand (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (i : ι) (t p : ℝ) :=
  ∫ r, S.demandAt G I i t p (r*t) ∂doubleLaw

theorem demandInt (tp : 0 < t)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (I : Finset (Fin n)) (i : ι) (p : ℝ) :
    Integrable (fun r => S.demandAt G I i t p (r*t)) doubleLaw := by
  have j := windowInt doubleSupport tp ((S.offeredContinuous sm g i p).mono
    (fun _ h => tp.trans_le h.1)) (mem_of_mem_nhds (bandMem tp))
  have ms : MeasurableSet {r : ℝ | p ≤ S.B i*(r*t)^2} :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  exact (j.add (integrable_const (4*(-log t)*(if S.slot i ∈ I then 1 else 0)))).indicator ms

theorem offeredMono (ap : 0 < a) (g : RayControl G L D) (s : SupportsCone G)
    (i : ι) : Antitone (fun p => S.offered G i p a) := by
  intro p q pq
  let k := S.slot i
  let v := fun z => probe z a (S.x k) (S.K i) (S.P i)
  have h (z) : 0 ≤ v z := div_nonneg (le_max_right _ _) (mul_pos (S.pp i) ap).le
  have l : v p ≤ v q := div_le_div_of_nonneg_right
    (max_le_max (sub_le_sub pq le_rfl) le_rfl) (mul_pos (S.pp i) ap).le
  let f := fun z m => slopeField G k (stepPoint (S.cloud a S.x S.b m) k (v z))
  have w (z) := S.shiftedRange ap g k (h z) (lt_min (S.pos k) one_pos)
    (min_le_right _ _) ((min_le_left _ _).trans (le_add_of_nonneg_right (h z)))
  have j (z) : Integrable (f z) (countsLaw (S.r a)) :=
    countBounded fun m => (abs_of_nonneg (w z m).1).trans_le (w z m).2
  apply integral_mono (j q) (j p)
  intro m
  have e : stepPoint (S.cloud a S.x S.b m) k (v q) =
      stepPoint (stepPoint (S.cloud a S.x S.b m) k (v p)) k (v q-v p) := by
    unfold stepPoint
    rw [add_assoc,← add_smul,add_sub_cancel]
  unfold f
  rw [e]
  exact (s.step (stepPos (S.cloudPos ap S.pos S.bp m).2 k (h p)) _ (sub_nonneg.mpr l)).2

theorem demandPositive (ap : 0 < a) (tu : t ≤ 1) (tp : 0 < t)
    (g : RayControl G L D) (I : Finset (Fin n)) (i : ι) (p : ℝ) :
    0 ≤ S.demandAt G I i t p a := by
  unfold demandAt
  split
  · have z := S.offeredRange (p := p) ap g i (lt_min (S.pos (S.slot i)) one_pos)
      (min_le_right _ _) ((min_le_left _ _).trans (le_add_of_nonneg_right
        (div_nonneg (le_max_right _ _) (mul_pos (S.pp i) ap).le)))
    have l := neg_nonneg.mpr (log_nonpos tp.le tu)
    exact add_nonneg z.1 (mul_nonneg (by positivity) (by split <;> norm_num))
  exact le_rfl

theorem demandMono (tp : 0 < t) (tu : t ≤ 1)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G) (I : Finset (Fin n)) (i : ι) :
    Antitone (S.demand G I i t) := by
  intro p q pq
  apply integral_mono_ae (S.demandInt tp sm g I i q) (S.demandInt tp sm g I i p)
  filter_upwards [doubleSupport] with r hr
  have a := tp.trans (windowScale tp hr (mem_of_mem_nhds (bandMem tp))).1
  by_cases z : q ≤ S.B i*(r*t)^2
  · rw [demandAt,demandAt,ite_eq_left z,ite_eq_left (pq.trans z)]
    exact add_le_add (S.offeredMono a g s i pq) le_rfl
  rw [demandAt,ite_eq_right z]
  exact S.demandPositive a tu tp g I i p

end SpatialBarrier.Frame.ScaleData

end
