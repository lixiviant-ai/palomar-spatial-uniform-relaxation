module

/- Adapted from spatial-global-attractor, Spatial/Part06.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Normed.Group.Tannery
public import SpatialRelaxation.SelectorCounts
public import SpatialRelaxation.SelectorMoves
public import SpatialRelaxation.SelectorDemand

@[expose] public section

/-! ### SecantOther -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.ScaleData

theorem bandAround {t : ℝ} {T : ℝ → ℝ} (ct : Tendsto T (𝓝[>] 0) (𝓝 t))
    {P : ℝ → ℝ → Prop} (e : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,t), P a.1 a.2) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ uIcc t (T h), P h z := by
  obtain ⟨ε,ep,u⟩ := Metric.mem_nhds_iff.mp e
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) ep),
    ct.eventually (Metric.ball_mem_nhds t ep)] with h he ht z hz
  have j := (convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self ep) ht hz
  exact u (show (h,z) ∈ Metric.ball (0,t) ε by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt he j)

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M C : ℝ} {Y T : ℝ → ℝ}

theorem secantOther (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (I : Finset (Fin n)) (k : Fin n) (v : ι → ℝ) (z : ℝ) (w : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (low : ∀ i, S.x i ≤ t)
    (safe : S.SafeCloud G H t) (cost : S.rowCross k z w L H t < C)
    (dy : ContinuousAt Y 0) (ct : Tendsto T (𝓝[>] 0) (𝓝 t)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      |S.atSlice G I (T h) k z w (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) -
       S.atSlice G I t k z w (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i)| ≤ C*|T h-t| := by
  let X := fun h => stepPoint S.x k (Y h-Y 0)
  let b := fun h : ℝ => fun i => S.b i+h*v i
  have cx : ContinuousAt X 0 := by unfold X stepPoint; fun_prop
  have cb : Continuous b := by unfold b;fun_prop
  have ex : X 0 = S.x := by simp [X,stepPoint]
  have eb : b 0 = S.b := by funext; simp [b]
  have j : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, X h i ∈ Ioo 0 (2*t) := by
    refine eventually_all.mpr fun i => ((continuous_apply i).continuousAt.comp cx).eventually
      (Ioo_mem_nhds (by rw [Function.comp_apply,ex];exact S.pos i) (by rw [Function.comp_apply,ex];linarith [low i]))
  have l : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, 0 < b h i := by
    refine eventually_all.mpr fun i => ((continuous_apply i).comp cb).continuousAt.eventually
      (lt_mem_nhds (by rw [Function.comp_apply,eb];exact bp i))
  have tx : Tendsto (fun a : ℝ × ℝ => X a.1) (𝓝 (0,t)) (𝓝 S.x) := by
    rw [← ex]
    exact (cx.tendsto.comp (continuous_fst.tendsto (0,t)))
  have tb : Tendsto (fun a : ℝ × ℝ => b a.1) (𝓝 (0,t)) (𝓝 S.b) := by
    rw [← eb]
    exact ((cb.tendsto 0).comp (continuous_fst.tendsto (0,t)))
  have n := S.nearCross k tp g.lp bp cost tx tb (continuous_snd.tendsto (0,t)) tendsto_const_nhds
  have u : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,t), t/2 < a.2 ∧ a.2 < 2*t ∧ 2*a.2 < 1 := by
    have c : Continuous (fun a : ℝ × ℝ => 2*a.2) := by fun_prop
    exact ((continuous_snd.tendsto (0,t)).eventually (lt_mem_nhds (half_lt_self tp))).and
      (((continuous_snd.tendsto (0,t)).eventually (gt_mem_nhds (show t < 2*t by linarith))).and
        ((c.tendsto (0,t)).eventually (gt_mem_nhds small)))
  filter_upwards [bandAround ct (P := fun h r => (t/2 < r ∧ r < 2*t ∧ 2*r < 1) ∧
    ∀ q u, (S.input (X h) (b h) q u).rowCross k z w L H r ≤ C) (u.and n),
    j.filter_mono nhdsWithin_le_nhds,l.filter_mono nhdsWithin_le_nhds] with h nh jh lh
  let A := S.input (X h) (b h) (fun i => (jh i).1) (fun i => (lh i).le)
  have d (r) (hr : r ∈ uIcc t (T h)) :
      DifferentiableAt ℝ (A.rowBase G I k z w) r ∧ |deriv (A.rowBase G I k z w) r| ≤ C := by
    obtain ⟨⟨a,b',c⟩,d⟩ := nh r hr
    have f := A.baseCross g ((half_pos tp).trans a) c.le I k z w lh
      (H := H) (fun s hs => safe (X h) A.pos (fun i => (jh i).2.le) (b h) s
        ⟨a.le.trans hs.1,hs.2.trans (by linarith)⟩)
    exact ⟨f.1,f.2.trans (d _ _)⟩
  have e := (convex_uIcc t (T h)).norm_image_sub_le_of_norm_deriv_le (fun r hr => (d r hr).1)
    (C := C) (fun r hr => by rw [norm_eq_abs];exact (d r hr).2)
    left_mem_uIcc right_mem_uIcc
  have y (r) (p : 0 < r) : S.atSlice G I r k z w (X h) (b h) = A.rowBase G I k z w r :=
    (A.frozenBase g p I k z w (fun i e => ((lh i).ne' e).elim)).deriv
  rw [norm_eq_abs,norm_eq_abs,← y _ ((half_pos tp).trans (nh _ right_mem_uIcc).1.1),← y _ tp] at e
  exact e

end SpatialBarrier.Frame.ScaleData

end

/-! ### ScaleError -/

section

open Filter Set Topology Real
namespace SpatialBarrier

variable {T F A B : ℝ → ℝ} {t y z W C E R : ℝ}

theorem RightFloor.scaleError (wp : 0 ≤ W) (dt : HasDerivAt T y 0)
    (e : T 0 = t) (df : DifferentiableAt ℝ F t) (r : |deriv F t| ≤ R)
    (a0 : A 0 = 0) (b0 : B 0 = 0)
    (a : ∀ᶠ h in 𝓝[>] (0:ℝ), |A h| ≤ C*|T h-t|)
    (b : ∀ᶠ h in 𝓝[>] (0:ℝ), |B h| ≤ E*h) :
    RightFloor (fun h => -W*(A h+z*(B h+F (T h)))) 0
      (-W*(C*|y| + |z| * (E+R*|y|))) := by
  have g := (df.hasDerivAt.comp_of_eq 0 dt e.symm).tendsto_slope_zero_right.abs
  have j := dt.tendsto_slope_zero_right.abs
  have u := ((j.const_mul C).add ((g.const_add E).const_mul |z|)).const_mul (-W)
  intro m hm
  have l : m < -W*(C*|y| + |z| * (E+|deriv F t*y|)) := by
    rw [abs_mul]
    exact hm.trans_le (mul_le_mul_of_nonpos_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right r (abs_nonneg _))) (abs_nonneg _)))
      (neg_nonpos.mpr wp))
  filter_upwards [a,b,u.eventually (lt_mem_nhds l),self_mem_nhdsWithin] with h ha hb hh hp
  change 0 < h at hp
  simp only [Function.comp_apply,zero_add,smul_eq_mul,inv_mul_eq_div,e,abs_div,abs_of_pos hp] at hh
  have v : A h + z*(B h+(F (T h)-F t)) ≤ C*|T h-t| + |z| * (E*h+|F (T h)-F t|) := by
    refine add_le_add ((le_abs_self _).trans ha) ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb le_rfl)) (abs_nonneg _)
  simp only [a0,b0,e,zero_add]
  field_simp at hh
  linarith only [hh,mul_le_mul_of_nonpos_left v (neg_nonpos.mpr wp)]

end SpatialBarrier

end

/-! ### ScaleFloor -/

section

open Set Filter Topology Real MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M C E y W : ℝ} {Y T : ℝ → ℝ}

noncomputable def scalePart (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (k : Fin n)
    (z : ℝ) (w : ι → ℝ) (X : Fin n → ℝ) (b : ι → ℝ) (u : ℝ) :=
  S.atSlice G I u k z w X b + z*deriv (fun r => S.actual G I r X b) u

theorem scaleFloor (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (I : Finset (Fin n)) (k : Fin n) (v : ι → ℝ) (z : ℝ) (w : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (mass : ∑ i, S.x i = t)
    (safe : S.SafeCloud G H t) (one : S.rowCross k y v L H t < E)
    (two : S.rowCross k z w L H t < C)
    (dy : HasDerivAt Y y 0) (dt : HasDerivAt T y 0) (e : T 0 = t) (wp : 0 ≤ W) :
    RightFloor (fun h => -W*(
      S.scalePart G I k z w (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) (T h) -
      S.atSlice G I t k z w (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i))) 0
      (-W*(C*|y| + |z| * (E+S.externalCost I L t*|y|))) := by
  let X := fun h => stepPoint S.x k (Y h-Y 0)
  let b := fun h : ℝ => fun i => S.b i+h*v i
  let F := fun a => deriv (fun r => S.actual G I r S.x S.b) a
  let A := fun h => S.atSlice G I (T h) k z w (X h) (b h)-S.atSlice G I t k z w (X h) (b h)
  let B := fun h => deriv (fun r => S.actual G I r (X h) (b h)) (T h)-F (T h)
  have low (i) : S.x i ≤ t :=
    (Finset.single_le_sum (fun j _ => (S.pos j).le) (Finset.mem_univ i)).trans_eq mass
  have ct : Tendsto T (𝓝[>] 0) (𝓝 t) := e ▸ dt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have a0 : A 0 = 0 := by simp [A,e]
  have b0 : B 0 = 0 := by simp [B,X,b,F,stepPoint]
  have f := S.externalSecond tp (by linarith) g.lp I mass g.ray g.bound
  have j := RightFloor.scaleError (z := z) (F := F) wp dt e f.1 f.2 a0 b0
    (S.secantOther g tp small I k v z w bp low safe two dy.continuousAt ct)
    (S.secantScale g tp small I k v bp low safe one dy ct)
  convert! j using 1
  funext h
  unfold A B F X b scalePart
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### CappedRootLog -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Frame

variable {t b B L K : ℝ}

theorem smallRootLog (bp : 0 < b) (tp : 0 < t) :
    √b*(-log b) ≤ 2*t+2*√b*(-log t) := by
  have h := rootLogBound (div_pos bp (pow_pos tp 2))
  rw [sqrt_div bp.le,sqrt_sq tp.le,log_div bp.ne' (pow_pos tp 2).ne',
    log_pow,Nat.cast_ofNat,div_mul_eq_mul_div,div_le_iff₀ tp] at h
  linarith

theorem cappedRootLog (bp : 0 < b) (tp : 0 < t) (late : 1 ≤ -log t)
    (big : 0 ≤ B) (cap : b ≤ B*(2*t)^2) (lp : 0 ≤ L) (kp : 0 < K) :
    √b*(L+2-log (min (b/K) 1)) ≤
      (2*√B*(L+4+|log K|)+2)*t*(-log t) := by
  have rt := sqrt_le_sqrt cap
  rw [sqrt_mul big,sqrt_sq (by positivity)] at rt
  have a : √b*(-log (min (b/K) 1)) ≤ 2*t+√b*(2*(-log t)+|log K|) := by
    rcases le_total (b/K) 1 with h|h
    · rw [min_eq_left h,log_div bp.ne' kp.ne']
      linarith only [smallRootLog bp tp,mul_le_mul_of_nonneg_left
        (le_abs_self (log K)) (sqrt_nonneg b)]
    rw [min_eq_right h,log_one,neg_zero,mul_zero]
    have m : 0 ≤ -log t := by linarith
    positivity
  have j := mul_le_mul_of_nonneg_left late
    (show 0 ≤ L+2+|log K| by positivity)
  have k := mul_le_mul_of_nonneg_left j (sqrt_nonneg b)
  have z := mul_le_mul_of_nonneg_right rt
    (mul_nonneg (show 0 ≤ L+4+|log K| by positivity) (zero_le_one.trans late))
  linarith only [a,k,z,mul_le_mul_of_nonneg_left late tp.le]

end SpatialBarrier.Frame

end

/-! ### DonorCrossRate -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι) {t L B v : ℝ}

noncomputable def crossRate (L B : ℝ) (i : ι) :=
  √B*S.w i*(20*(2*√(S.B i)*(L+4+|log (S.K i+S.P i)|)+2) + 168*√(S.B i))

theorem donorCrossRate (p : 0 < t) (l : 1 ≤ -log t) (lp : 0 ≤ L) (bp : 0 ≤ B)
    (i : ι) (u : 0 < S.b i) (e : v^2 ≤ B*S.b i) :
    |v| * S.donorCross i L t ≤ S.crossRate L B i*(-log t) := by
  have r := sqrt_le_sqrt e
  rw [sqrt_sq_eq_abs,sqrt_mul bp] at r
  have j := (S.kp i).trans_lt (S.big i)
  have w := S.wp i
  have m := zero_le_one.trans l
  have k := add_pos_of_nonneg_of_pos (S.kp i) (S.pp i)
  unfold donorCross crossRate
  split
  next h =>
    have a := cappedRootLog u p l j.le h lp k
    have y := sqrt_le_sqrt h
    rw [sqrt_mul j.le,sqrt_sq (by positivity)] at y
    have z : 0 ≤ L+2-log (S.donorFloor i) := by
      have f := log_nonpos (lt_min (div_pos u k) one_pos).le (min_le_right _ _)
      unfold donorFloor
      linarith
    rw [abs_of_nonpos (neg_nonneg.mp m),← add_div,← mul_div_assoc,div_le_iff₀ p]
    refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
    have g := mul_le_mul_of_nonneg_left l (sqrt_nonneg (S.b i))
    have b := mul_le_mul_of_nonneg_right y m
    unfold donorFloor
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg (sqrt_nonneg B) w),
      mul_le_mul_of_nonneg_left g (mul_nonneg (sqrt_nonneg B) w),
      mul_le_mul_of_nonneg_left b (mul_nonneg (sqrt_nonneg B) w)]
  rw [mul_zero]
  positivity

end SpatialBarrier.Frame.ScaleData

end

/-! ### RowCrossRate -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι) {t B L H : ℝ}

noncomputable def extraRate (L B : ℝ) := 1+∑ i, S.crossRate L B i

theorem rowCrossRate (p : 0 < t) (l : 1 ≤ -log t) (lp : 0 ≤ L)
    (bp : 0 ≤ B) (k : Fin n) (low : S.x k ≤ t)
    (u : ∀ i, 0 < S.b i) (y : ℝ) (v : ι → ℝ) (e : ∀ i, (v i)^2 ≤ B*S.b i) :
    S.rowCross k y v L H t <
      |y| * (40*S.refCost L H*(-log (S.x k))+4/t)+S.extraRate L B*(-log t) := by
  have j := S.refLe (H := H) k lp (l.trans (neg_le_neg (log_le_log (S.pos k) low)))
  unfold rowCross crossCost extraRate
  rw [add_mul (1:ℝ),one_mul,Finset.sum_mul]
  refine add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (by rw [mul_assoc 40 (S.refCost L H)];exact mul_le_mul_of_nonneg_left j (by norm_num))
      le_rfl) (abs_nonneg _)) ?_
  exact lt_add_of_pos_of_le (zero_lt_one.trans_le l)
    (Finset.sum_le_sum fun i _ => S.donorCrossRate p l lp bp i (u i) (e i))

theorem externalLate (I : Finset (Fin n)) (L : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), S.externalCost I L t ≤ 5/t := by
  let f (t : ℝ) := t*(420*(L+3)*(S.creditBound+n)+4*(S.creditBound+16*S.capMass I)) -
      t*log t*(840*(S.creditBound+n)+4*1680*S.capMass I)
  have u : Continuous f := by unfold f;fun_prop
  filter_upwards [self_mem_nhdsWithin,(u.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
    (gt_mem_nhds (show f 0 < 1 by simp [f]))] with t tp e
  unfold f at e
  change 0 < t at tp
  unfold externalCost
  rw [le_div_iff₀ tp]
  linarith only [e,mul_inv_cancel₀ tp.ne',show 1/t*t=1 by field_simp]

end SpatialBarrier.Frame.ScaleData

end

/-! ### ScaleSmall -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame

variable {t X H δ B r F η J ℓ : ℝ}

theorem terminalLogSq (p : 0 < t) (late : 1 ≤ -log t) (q : 0 < X) (le : X ≤ t) :
    X*(-log X)^2 ≤ 9*t*(-log t)^2 := by
  have z := rootLogBound (div_pos q p)
  rw [sqrt_div q.le,log_div q.ne' p.ne',div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr p)] at z
  have a := zero_le_one.trans late
  have e : √X*(-log X) ≤ 3*√t*(-log t) := by
    linarith only [z,mul_le_mul_of_nonneg_right (sqrt_le_sqrt le) a,
      mul_le_mul_of_nonneg_left late (sqrt_nonneg t)]
  have h := pow_le_pow_left₀
    (mul_nonneg (sqrt_nonneg X) (a.trans (neg_le_neg (log_le_log q le)))) e 2
  simpa only [mul_pow,sq_sqrt q.le,sq_sqrt p.le,show (3:ℝ)^2=9 by norm_num] using! h

theorem terminalResidual (p : 0 < t) (late : 1 ≤ -log t) (q : 0 < X) (le : X ≤ t)
    (hd : 0 < δ) (bp : 0 ≤ B) (floor : t*(-log t)/2 ≤ H)
    (cost : r^2 ≤ B*t*X) :
    outerCurv δ H*(-log X)^2*r^2 ≤ 36*B := by
  have lp := zero_lt_one.trans_le late
  have hp := lt_of_lt_of_le (by positivity : 0 < t*(-log t)/2) floor
  have o := outerBounds hd hp
  have j := o.2.2.2.1.trans (div_le_div_of_nonneg_right o.2.1 hp.le)
  have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right j
    (sq_nonneg (-log X))) (sq_nonneg r)
  refine w.trans ?_
  have b := mul_le_mul_of_nonneg_left (terminalLogSq p late q le) (mul_nonneg bp p.le)
  have a := mul_le_mul_of_nonneg_left cost (sq_nonneg (-log X))
  have i := pow_le_pow_left₀ (by positivity) floor 2
  field_simp
  linarith only [a,b,mul_le_mul_of_nonneg_left i bp]

theorem scaleSmall (p : 0 < t) (lp : 0 < ℓ) (l : ℓ ≤ J) (hd : 0 < δ)
    (hp : 0 < H) (up : H ≤ 11*t*ℓ) (fp : 0 ≤ F) (ep : 0 < η)
    (small : 1760*F*t+286/ℓ ≤ η) :
    outerWeight δ H*(80*F*J+13/t) ≤ η*outerCurv δ H*J^2 := by
  have jp := lp.trans_le l
  have a : 1760*F*t*ℓ+286 ≤ η*ℓ := by
    have i := (div_le_iff₀ lp).mp (show 286/ℓ ≤ η-1760*F*t by linarith)
    linarith
  have b : 2*H*(80*F*J+13/t) ≤ η*J^2 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ 80*F*J+13/t)).trans
    have h := mul_le_mul_of_nonneg_right a jp.le
    have k := mul_le_mul_of_nonneg_left l (mul_nonneg ep.le jp.le)
    have eq : t*(13/t)=13 := mul_div_cancel₀ _ p.ne'
    linarith only [h,k,l,congrArg (fun z => ℓ*z) eq]
  have j := outerBounds hd hp
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j.2.2.1 ep.le) (sq_nonneg J)
  refine le_trans ?_ u
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left b j.1.le]

end SpatialBarrier.Frame

end

/-! ### AbsorbPair -/

section

open Real
namespace SpatialBarrier.Frame

variable {W Q J ℓ η A F t y z U V M : ℝ}

theorem absorbLinear (wp : 0 ≤ W) (l : ℓ ≤ J) (ap : 0 ≤ A)
    (q : W^2 ≤ Q) (ep : 0 < η) (y : ℝ) :
    W*A*ℓ*|y| ≤ η*Q*J^2*y^2+A^2/(4*η) := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (mul_nonneg wp ap)) (abs_nonneg y)).trans
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have s := sq_nonneg (2*η*W*J*|y|-A)
  have e := mul_le_mul_of_nonneg_right q (sq_nonneg (2*η*J*y))
  linarith only [s,e,congrArg (fun u => 4*η^2*W^2*J^2*u) (sq_abs y)]

theorem absorbPair (wp : 0 ≤ W) (l : ℓ ≤ J) (ap : 0 ≤ A)
    (q : W^2 ≤ Q) (ep : 0 < η)
    (small : W*(80*F*J+13/t) ≤ η*Q*J^2)
    (u : U = |y| *(40*F*J+4/t)+A*ℓ)
    (v : V = |z| *(40*F*J+4/t)+A*ℓ) (m : M ≤ 5/t) :
    W*(V*|y|+|z| *(U+M*|y|)) ≤ 2*η*Q*J^2*(y^2+z^2)+A^2/(2*η) := by
  have qp := (sq_nonneg W).trans q
  have e : |y| *|z| ≤ y^2+z^2 := by
    nlinarith only [sq_abs y,sq_abs z,sq_nonneg (|y|-|z|),sq_nonneg y,sq_nonneg z]
  have j := (mul_le_mul_of_nonneg_right small (mul_nonneg (abs_nonneg y) (abs_nonneg z))).trans
    (mul_le_mul_of_nonneg_left e (by positivity))
  rw [u,v]
  rw [show (13:ℝ)/t = 4/t+4/t+5/t by ring] at j
  have h : A^2/(2*η)=2*(A^2/(4*η)) := by ring
  linarith only [j,h,absorbLinear wp l ap q ep y,absorbLinear wp l ap q ep z,
    mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ W*|y| *|z|)]

end SpatialBarrier.Frame

end

/-! ### AbsorbMotion -/

section

open Real
namespace SpatialBarrier.Frame

variable {Q J η B x r s R d a : ℝ}

theorem absorbMotion (qp : 0 ≤ Q) (jp : 0 ≤ J) (ep : 0 < η) (rp : 1 ≤ R)
    (dp : 0 < d) (lo : 1 ≤ R*d) (hi : d ≤ R)
    (pay : 128*η*R*(1+R^2) ≤ 1) (slope : J/2 ≤ a)
    (one : Q*J^2*r^2 ≤ 36*B) (two : Q*J^2*s^2 ≤ 36*B) :
    2*η*Q*J^2*((x+r)^2+(d*x+s)^2) ≤ Q*d*(a*x)^2/8+288*η*B := by
  have z := pow_le_pow_left₀ (by positivity) slope 2
  have l : 128*η*(1+R^2) ≤ d := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le rp)
    linarith only [lo,pay]
  have m : 4*η*Q*J^2*x^2*(1+R^2) ≤ Q*d*(a*x)^2/8 := by
    linarith only [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ Q*J^2*x^2),
      mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ Q*d*x^2)]
  have h : (x+r)^2+(d*x+s)^2 ≤ 2*x^2*(1+R^2)+2*r^2+2*s^2 := by
    linarith only [sq_nonneg (x-r),sq_nonneg (d*x-s),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le hi 2) (sq_nonneg x)]
  linarith only [m,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*η*Q*J^2),
    mul_le_mul_of_nonneg_left one ep.le,mul_le_mul_of_nonneg_left two ep.le]

end SpatialBarrier.Frame

end

/-! ### ScalePaid -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M U δ B R d η a : ℝ} {Y T : ℝ → ℝ}

noncomputable def scaleLoss (L B η : ℝ) := 288*η*B+(S.extraRate L B)^2/(2*η)

theorem scalePaid (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (I : Finset (Fin n)) (k : Fin n) (v w : ι → ℝ) (x r z : ℝ)
    (bp : ∀ i, 0 < S.b i) (mass : ∑ i, S.x i = t)
    (safe : S.SafeCloud G H t)
    (dy : HasDerivAt Y (x+r) 0) (dt : HasDerivAt T (x+r) 0) (e : T 0 = t)
    (hd : 0 < δ) (late : 1 ≤ -log t) (lo : t*(-log t)/2 ≤ U) (hi : U ≤ 11*t*(-log t))
    (rp : 1 ≤ R) (dr : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (ep : 0 < η) (pay : 128*η*R*(1+R^2) ≤ 1)
    (cut : 1760*S.refCost L H*t+286/(-log t) ≤ η)
    (ext : S.externalCost I L t ≤ 5/t) (slope : -log (S.x k)/2 ≤ a)
    (bn : 0 ≤ B) (vv : ∀ i, (v i)^2 ≤ B*S.b i) (ww : ∀ i, (w i)^2 ≤ B*S.b i)
    (rr : r^2 ≤ B*t*S.x k) (zz : z^2 ≤ B*t*S.x k) :
    RightFloor (fun h => -outerWeight δ U*(
      S.scalePart G I k (d*x+z) w (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) (T h) -
      S.atSlice G I t k (d*x+z) w (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i))) 0
      (-(outerCurv δ U*d*(a*x)^2/8)-S.scaleLoss L B η) := by
  have low : S.x k ≤ t :=
    (Finset.single_le_sum (fun j _ => (S.pos j).le) (Finset.mem_univ k)).trans_eq mass
  have l := neg_le_neg (log_le_log (S.pos k) low)
  have lp := zero_lt_one.trans_le late
  have up := lt_of_lt_of_le (by positivity : 0 < t*(-log t)/2) lo
  have o := outerBounds hd up
  have qp := (sq_nonneg _).trans o.2.2.2.2
  have fp : 0 ≤ S.refCost L H := by
    have j : 0 ≤ S.loadRate := Finset.sum_nonneg fun i _ =>
      mul_nonneg (S.wp i) (add_nonneg (S.kp i) (S.pp i).le)
    have p : 0 ≤ ∑ i, S.w i*S.K i := Finset.sum_nonneg fun i _ => mul_nonneg (S.wp i) (S.kp i)
    have q := g.lp
    unfold refCost
    positivity
  have ap : 0 ≤ S.extraRate L B := by
    apply add_nonneg zero_le_one
    apply Finset.sum_nonneg
    intro i _
    have j := S.wp i
    have q := g.lp
    unfold crossRate
    positivity
  have h := S.scaleFloor g tp small I k v (d*x+z) w bp mass safe
    (S.rowCrossRate (H := H) tp late g.lp bn k low bp (x+r) v vv)
    (S.rowCrossRate (H := H) tp late g.lp bn k low bp (d*x+z) w ww) dy dt e o.1.le
  apply h.weaken
  have j := absorbPair (y := x+r) (z := d*x+z) o.1.le l ap o.2.2.2.2 ep
    (scaleSmall tp lp l hd up hi fp ep cut) rfl rfl ext
  have m := absorbMotion (x := x) qp (lp.le.trans l) ep rp dr.1 dr.2.1 dr.2.2 pay slope
    (terminalResidual tp late (S.pos k) low hd bn lo rr)
    (terminalResidual tp late (S.pos k) low hd bn lo zz)
  unfold scaleLoss
  rw [neg_mul]
  exact (by linarith only [j,m])

end SpatialBarrier.Frame.ScaleData

end

/-! ### RowPaid -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M U δ B R d η a : ℝ} {Y T : ℝ → ℝ} {s : Finset ι}

noncomputable def rowLoss (s : Finset ι) (L B η R D : ℝ) :=
  S.principalCost s R (2*B+2) D + S.scaleLoss L B η

theorem rowPaid (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (I : Finset (Fin n)) (k : Fin n) (v d' : ι → ℝ) (x r z : ℝ)
    (bp : ∀ i, 0 < S.b i) (mass : ∑ i, S.x i = t)
    (safe : S.SafeCloud G H t)
    (dy : HasDerivAt Y (x+r) 0) (dt : HasDerivAt T (x+r) 0) (e : T 0 = t)
    (hd : 0 < δ) (late : 2 ≤ -log t) (lo : t*(-log t)/2 ≤ U) (hi : U ≤ 11*t*(-log t))
    (rp : 1 ≤ R) (dr : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (ep : 0 < η) (pay : 128*η*R*(1+R^2) ≤ 1)
    (cut : 1760*S.refCost L H*t+286/(-log t) ≤ η)
    (ext : S.externalCost I L t ≤ 5/t) (slope : -log (S.x k)/2 ≤ a)
    (bn : 0 ≤ B) (slot : ∀ i, i ∈ s ↔ S.slot i = k)
    (out : ∀ i, i ∉ s → v i = 0) (kp : ∀ i, 0 < S.K i)
    (w : ∀ i, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R)
    (m : S.Motion s k t B x r v)
    (m' : S.Motion s k t B (d*x) z (fun i => d' i*v i)) :
    RightFloor (fun h => -outerWeight δ U*S.scalePart G I k (d*x+z) (fun i => d' i*v i)
      (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) (T h)) 0
      (-(outerCurv δ U*d*(a*x)^2/8)-S.rowLoss s L B η R D) := by
  have vv (i) : (v i)^2 ≤ B*S.b i := by
    by_cases j : i ∈ s
    · exact m.donor i j
    rw [out i j]; simpa using! mul_nonneg bn (bp i).le
  have ww (i) : (d' i*v i)^2 ≤ B*S.b i := by
    by_cases j : i ∈ s
    · exact m'.donor i j
    rw [out i j]; simpa using! mul_nonneg bn (bp i).le
  have tu : t ≤ U := by linarith only [lo,mul_le_mul_of_nonneg_left late tp.le]
  have o := outerBounds hd (tp.trans_le tu)
  have wt : outerWeight δ U*t ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left tu o.1.le).trans ((le_div_iff₀ (tp.trans_le tu)).mp o.2.1)
  have low (i) : S.x (S.slot i) ≤ t :=
    (Finset.single_le_sum (fun j _ => (S.pos j).le) (Finset.mem_univ _)).trans_eq mass
  have f := S.secantFloor I g o.1.le wt tp (by linarith) bn slot x r z v d' out rp dr w m m' low kp Y dy
  have c := S.scalePaid g tp small I k v (fun i => d' i*v i) x r z bp mass safe dy dt e
    hd (by linarith) lo hi rp dr ep pay cut ext slope bn vv ww m.residual m'.residual
  have j := f.plus c
  simp only [← mul_add,add_sub_cancel] at j
  apply j.weaken
  unfold rowLoss
  linarith

end SpatialBarrier.Frame.ScaleData

end

/-! ### DonorResidual -/

section

open Real MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M B : ℝ}

theorem donorBaseBound (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (p : 0 < t) (small : 2*t ≤ 1) (i : ι) (bp : 0 < S.b i) :
    |S.donorBase G I i t| ≤ t*S.donorCross i L t := by
  unfold donorCross
  split
  next h =>
    have w := S.wp i
    have l : 0 < S.donorFloor i := lt_min (div_pos bp
      (add_pos_of_nonneg_of_pos (S.kp i) (S.pp i))) one_pos
    have lp := g.lp
    have q : 0 ≤ L+2-log (S.donorFloor i) := by
      linarith only [lp,log_nonpos l.le (min_le_right _ _)]
    have j : |S.donorMean G i t| ≤ S.w i*(L+2-log (S.donorFloor i)) := by
      unfold donorMean
      rw [← norm_eq_abs,← mul_one (S.w i*(L+2-log (S.donorFloor i))),← show doubleLaw.real Set.univ = 1 from probReal_univ]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [doubleSupport] with r hr
      rw [norm_eq_abs]
      have ha := windowScale p hr (mem_of_mem_nhds (bandMem p))
      have ap := p.trans ha.1
      unfold donorSlope
      split
      next u =>
        have ctrl := S.donorControl ap (ha.2.le.trans small) i u bp g.smooth
          (fun v hv => (g.ray.2 v hv).2)
        have z (m) := (ctrl _ (S.cloudPos ap S.pos S.bp m).1).1
        rw [abs_mul,abs_of_nonneg w]
        apply mul_le_mul_of_nonneg_left _ w
        unfold movedPrice priceAt cloud
        simp only [jumpShift]
        apply abs_integral_le_integral_abs.trans
        simpa using! integral_mono (countBounded (r := S.r (r*t)) z).abs (integrable_const _) z
      rw [abs_zero]
      positivity
    rw [mul_add,mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
    unfold donorBase
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
    have a := (gateScale (S.B i) (S.b i) p).2.2
    have b : |if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0| ≤ S.w i := by
      split
      · rw [abs_of_nonneg (mul_nonneg w a.1)]
        exact mul_le_of_le_one_right w a.2
      simpa using! w
    linarith only [j,abs_nonneg (S.donorMean G i t),w,
      mul_le_mul_of_nonneg_left b (abs_nonneg (log t)),mul_nonneg w (abs_nonneg (log t))]
  next h => simp [S.inactiveBase (G := G) I i p (lt_of_not_ge h)]

theorem donorResidual (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (p : 0 < t) (small : 2*t ≤ 1) (late : 1 ≤ -log t) (bn : 0 ≤ B)
    (bp : ∀ i, 0 < S.b i) (v : ι → ℝ) (vv : ∀ i, (v i)^2 ≤ B*S.b i) :
    |∑ i, v i*S.donorBase G I i t| ≤ S.extraRate L B*(t*(-log t)) := by
  unfold extraRate
  rw [add_mul,one_mul,Finset.sum_mul]
  apply le_add_of_nonneg_of_le (mul_nonneg p.le (zero_le_one.trans late))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (S.donorBaseBound g I p small i (bp i)) (abs_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left (S.donorCrossRate p late g.lp bn i (bp i) (vv i)) p.le]

end SpatialBarrier.Frame.ScaleData

end

/-! ### FirstResidual -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M B U δ : ℝ}

theorem scaleSplit (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (p : 0 < t) (k : Fin n) (v : ι → ℝ) (y : ℝ) (bp : ∀ i, 0 < S.b i) :
    S.scalePart G I k y v S.x S.b t =
      y*deriv (S.selectedStep G I t k) 0 + ∑ i, v i*S.donorBase G I i t := by
  have a := S.externalFirst p I g.ray g.bound
  have h := S.jointNumerator p k I g.support g.smooth g.ray
    (fun z => (abs_of_nonneg (g.bound z).1).trans_le (g.bound z).2) g.dp a.1 a.2
  have j : S.atSlice G I t k y v S.x S.b = S.rowBase G I k y v t :=
    (S.frozenBase g p I k y v fun i e => ((bp i).ne' e).elim).deriv
  unfold scalePart
  rw [j,h.deriv]
  change S.rowBase G I k y v t + y*deriv (S.numerator G I doubleLaw) t = _
  unfold rowBase selectedBase
  ring

theorem firstResidual (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (p : 0 < t) (small : 2*t ≤ 1) (late : 1 ≤ -log t) (bn : 0 ≤ B)
    (bp : ∀ i, 0 < S.b i) (v : ι → ℝ) (vv : ∀ i, (v i)^2 ≤ B*S.b i)
    (k : Fin n) (low : S.x k ≤ t) (x r : ℝ) (rr : r^2 ≤ B*t*S.x k)
    (hd : 0 < δ) (lo : t*(-log t)/2 ≤ U)
    (upper : |deriv (S.selectedStep G I t k) 0| ≤ 7*(-log (S.x k))) :
    outerCurv δ U*(S.scalePart G I k (x+r) v S.x S.b t -
      deriv (S.selectedStep G I t k) 0*x)^2 ≤ 3528*B+8*(S.extraRate L B)^2 := by
  let a := deriv (S.selectedStep G I t k) 0
  let c := ∑ i, v i*S.donorBase G I i t
  have lp := zero_lt_one.trans_le late
  have up := lt_of_lt_of_le (by positivity : 0 < t*(-log t)/2) lo
  have o := outerBounds hd up
  have qp := (sq_nonneg _).trans o.2.2.2.2
  have j := o.2.2.2.1.trans (div_le_div_of_nonneg_right o.2.1 up.le)
  have u : outerCurv δ U*c^2 ≤ 4*(S.extraRate L B)^2 := by
    apply (mul_le_mul_of_nonneg_right j (sq_nonneg c)).trans
    have z : |c| ≤ S.extraRate L B*(t*(-log t)) := S.donorResidual g I p small late bn bp v vv
    have b := pow_le_pow_left₀ (abs_nonneg c) z 2
    rw [sq_abs] at b
    field_simp
    linarith only [b,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 2)
      (sq_nonneg (S.extraRate L B))]
  have h : outerCurv δ U*(a*r)^2 ≤ 1764*B := by
    have z := pow_le_pow_left₀ (abs_nonneg a) upper 2
    rw [sq_abs] at z
    linarith only [terminalResidual p late (S.pos k) low hd bn lo rr,
      mul_le_mul_of_nonneg_right z (mul_nonneg qp (sq_nonneg r))]
  rw [S.scaleSplit g I p k v (x+r) bp]
  change outerCurv δ U*((x+r)*a+c-a*x)^2 ≤ _
  linarith only [u,h,mul_nonneg qp (sq_nonneg (a*r-c))]

end SpatialBarrier.Frame.ScaleData

end

/-! ### WeightCross -/

section

open Filter Topology Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M V a C : ℝ} {w d e : ℝ → ι → ℝ}

noncomputable def liveVelocity (G : (Fin n → ℝ) → ℝ) (a : ℝ) (w e : ι → ℝ) :=
  ∑ i, e i*S.shifted (S.weightField G a i) a id w

noncomputable def mixedCharge (a L D : ℝ) (d e z : ι → ℝ) (i : ι) :=
  |z i| * S.weightBudget a L D i +
    |e i| * S.rateBudget a d (S.weightBudget a L D i) (D*(S.B i*a^2))

theorem rateNonneg (ap : 0 ≤ a) (d : ι → ℝ) (cp : 0 ≤ C) (hp : 0 ≤ H) :
    0 ≤ S.rateBudget a d C H := by
  have p : 0 ≤ S.mobility a d :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _) (S.kp i)) ap
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (add_nonneg cp cp))
    (mul_nonneg (add_nonneg p ap) hp)

theorem weightCross (p : 0 < a) (au : a ≤ 1) (k : Fin n) (g : ValidPrice G L D H M)
    (base : w t = S.w) (cd : ∀ i, ContinuousAt (fun r => d r i) t)
    (ce : ∀ i, DifferentiableAt ℝ (fun r => e r i) t)
    (hw : ∀ᶠ r in 𝓝 t, (∀ i, 0 ≤ w r i ∧ HasDerivAt (fun u => w u i) (d r i) r) ∧
      (∀ i, S.slot i ≠ k → d r i = 0) ∧ (∀ i, S.slot i ≠ k → e r i = 0)) :
    DifferentiableAt ℝ (fun r => S.liveVelocity G a (w r) (e r)) t ∧
    |deriv (fun r => S.liveVelocity G a (w r) (e r)) t| ≤
      ∑ i, S.mixedCharge a L D (d t) (e t) (fun j => deriv (fun r => e r j) t) i := by
  let F := fun i r => e r i*S.shifted (S.weightField G a i) a id (w r)
  have z (i) : DifferentiableAt ℝ (F i) t ∧ |deriv (F i) t| ≤
      S.mixedCharge a L D (d t) (e t) (fun j => deriv (fun r => e r j) t) i := by
    have u := S.coefficientBounds p au g.support g.smooth (fun v hv => (g.ray.2 v hv).2) g.lp g.dp i
    by_cases l : S.slot i = k
    · have b := S.weightControl p au g.support g.smooth (fun v hv => (g.ray.2 v hv).2) g.lp g.dp i
      rw [l] at b
      have v := S.slotSpeed p k b cd (w := w) (d := d) (hw.mono fun _ h => ⟨h.1,h.2.1⟩) id
      apply productSpeed (ce i) v
      rw [base]
      exact (abs_of_nonneg u.1).trans_le u.2
    have h : F i =ᶠ[𝓝 t] fun _ => (0:ℝ) := hw.mono fun _ hr => by simp [F,hr.2.2 i l]
    have j := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h
    refine ⟨j.differentiableAt,?_⟩
    rw [j.deriv,abs_zero]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (u.1.trans u.2))
      (mul_nonneg (abs_nonneg _) (S.rateNonneg p.le _ (u.1.trans u.2)
        (mul_nonneg g.dp (mul_nonneg ((S.kp i).trans (S.big i).le) (sq_nonneg _)))))
  exact sumSpeed z

end SpatialBarrier.Frame.ScaleData

end

/-! ### DriftBound -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t V C H L D : ℝ} {d : ι → ℝ}

noncomputable def driftMass := ∑ i, (S.K i+S.P i)

noncomputable def driftRate (V : ℝ) := 1+2*V*S.driftMass

theorem driftBound (ap : 0 ≤ a) (cp : 0 ≤ C) (hp : 0 ≤ H) (vp : 0 ≤ V)
    (dv : ∀ i, |d i| ≤ V) :
    S.rateBudget a d C H ≤ a*S.driftRate V*(C+H) := by
  unfold rateBudget mobility driftRate
  have u : (∑ i, |d i*S.P i*a| * (C+C)) ≤ a*(2*V*S.driftMass)*C := by
    unfold driftMass
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_mul,abs_of_pos (S.pp i),abs_of_nonneg ap]
    have l := mul_le_mul_of_nonneg_right (dv i) (S.pp i).le
    have j := mul_nonneg vp (S.kp i)
    linarith only [mul_le_mul_of_nonneg_right l (mul_nonneg ap cp),
      mul_le_mul_of_nonneg_right j (mul_nonneg ap cp)]
  have v : (∑ i, |d i| * S.K i*a) ≤ a*(2*V*S.driftMass) := by
    unfold driftMass
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have l := mul_le_mul_of_nonneg_right (dv i) (S.kp i)
    linarith only [mul_le_mul_of_nonneg_right l ap,mul_nonneg (mul_nonneg vp (S.kp i)) ap,
      mul_nonneg (mul_nonneg vp (S.pp i).le) ap]
  linarith only [u,mul_le_mul_of_nonneg_right v hp,mul_nonneg ap cp]

theorem driftPos (vp : 0 ≤ V) : 0 < S.driftRate V := by
  have u : 0 ≤ S.driftMass := Finset.sum_nonneg fun i _ => add_nonneg (S.kp i) (S.pp i).le
  unfold driftRate
  positivity

noncomputable def fluxRate (L D : ℝ) (i : ι) :=
  (S.P i+S.K i)*D*(S.B i/S.P i+1)+S.B i*(L+3)

omit [Fintype ι] in
theorem fluxPos (lp : 0 ≤ L) (dp : 0 ≤ D) (i : ι) : 0 ≤ S.fluxRate L D i := by
  have b := (S.kp i).trans_lt (S.big i)
  have k := S.kp i
  have p := S.pp i
  unfold fluxRate
  positivity

omit [Fintype ι] in
theorem fluxBound (lp : 0 ≤ L) (dp : 0 ≤ D) (tp : 0 < t) (late : 1 ≤ -log t)
    (ta : t ≤ a) (i : ι) : S.weightBudget a L D i ≤ S.fluxRate L D i*(a^2*(-log t)) := by
  have b := (S.kp i).trans_lt (S.big i)
  have k := S.kp i
  have p := S.pp i
  have z := log_le_log tp ta
  unfold weightBudget fluxRate
  have q : 0 ≤ (S.P i+S.K i)*D*(S.B i/S.P i+1) := by positivity
  have h : L+2-log a ≤ (L+3)*(-log t) := by
    linarith only [z,late,mul_le_mul_of_nonneg_left late lp]
  rw [mul_left_comm _ (a^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  linarith only [mul_le_mul_of_nonneg_left h b.le,mul_le_mul_of_nonneg_left late q]

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChargeBound -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t V L D : ℝ} {d e z : ι → ℝ}

noncomputable def mixedRate (V L D : ℝ) (i : ι) :=
  V*S.fluxRate L D i + V*S.driftRate V*(S.fluxRate L D i+D*S.B i)

theorem chargeBound (lp : 0 ≤ L) (dp : 0 ≤ D) (tp : 0 < t) (late : 1 ≤ -log t)
    (ta : t ≤ a) (au : a ≤ 1) (vp : 0 ≤ V) (dv : ∀ i, |d i| ≤ V)
    (ev : ∀ i, |e i| ≤ V) (zv : ∀ i, |z i| ≤ V) (i : ι) :
    S.mixedCharge a L D d e z i ≤ S.mixedRate V L D i*(a^2*(-log t)) := by
  have ap := tp.trans_le ta
  have u := S.fluxBound lp dp tp late ta i
  have b := (S.kp i).trans_lt (S.big i)
  have h : 0 ≤ S.weightBudget a L D i := by
    have m := S.pp i
    have j := S.kp i
    have n := log_nonpos ap.le au
    unfold weightBudget
    have hlog : 0 ≤ L+2-log a := by linarith only [lp,n]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (by positivity) (mul_nonneg b.le hlog))
  have q := S.driftPos vp
  have p : 0 ≤ D*(S.B i*a^2) := by positivity
  have j := (S.driftBound ap.le h p vp dv).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left q.le au) (add_nonneg h p))
  have l : S.weightBudget a L D i+D*(S.B i*a^2) ≤ (S.fluxRate L D i+D*S.B i)*(a^2*(-log t)) := by
    linarith only [u,mul_le_mul_of_nonneg_left late p]
  unfold mixedCharge mixedRate
  rw [add_mul,mul_assoc V (S.fluxRate L D i),mul_assoc V (S.driftRate V),
    mul_assoc V (S.driftRate V*_),mul_assoc (S.driftRate V)]
  exact add_le_add (mul_le_mul (zv i) u h vp)
    (mul_le_mul (ev i) (j.trans (mul_le_mul_of_nonneg_left l q.le)) (S.rateNonneg ap.le _ h p) vp)

end SpatialBarrier.Frame.ScaleData

end

/-! ### OwnMixed -/

section

open MeasureTheory Filter Real Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D : ℝ} {w d : ℝ → ι → ℝ}

noncomputable def priceDiff (G : (Fin n → ℝ) → ℝ) (a : ℝ) (k : Fin n) (i : ι) (w : ι → ℝ) :=
  S.shifted (slopeField G k) a id w -
    S.shifted (slopeField G k) a (fun m => m + Pi.single i 1) w

noncomputable def liveOwn (G : (Fin n → ℝ) → ℝ) (a : ℝ) (k : Fin n) (w : ι → ℝ) :=
  S.shifted (slopeField G k) a id w +
    ∑ i, w i * ((Pi.single k 1 : Fin n → ℝ) (S.slot i) * (S.K i*a)) * S.priceDiff G a k i w

theorem liveOwn_eq (G : (Fin n → ℝ) → ℝ) (a : ℝ) (k : Fin n) :
    S.liveOwn G a k S.w = S.ownSlope G a S.x S.b k := by
  unfold liveOwn ownSlope
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  by_cases e : S.slot i = k
  · rw [e]
    change _ = _ * (_ * (S.shifted (slopeField G k) a id S.w -
      S.shifted (slopeField G (S.slot i)) a (fun m => m + Pi.single i 1) S.w))
    rw [e,priceDiff]
    ring
  rw [Pi.single_eq_of_ne e]
  ring

noncomputable def mixedBudget (a C D : ℝ) (d w : ι → ℝ) (i : ι) :=
  |d i| * (S.K i*a)*(C+C) + |w i| * (S.K i*a)*
    (S.rateBudget a d C D + S.rateBudget a d C D)

noncomputable def ownBudget (a C D : ℝ) (d w : ι → ℝ) :=
  S.rateBudget a d C D + ∑ i, S.mixedBudget a C D d w i

theorem ownMixed (p : 0 < a) (k : Fin n)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (b : ∀ v ∈ positiveCone (Fin n), RootBounds G v L D)
    (cd : ∀ i, ContinuousAt (fun r => d r i) t)
    (hw : ∀ᶠ r in 𝓝 t, (∀ j, 0 ≤ w r j ∧ HasDerivAt (fun u => w u j) (d r j) r) ∧
      (∀ j, S.slot j ≠ k → d r j = 0)) :
    DifferentiableAt ℝ (fun r => S.liveOwn G a k (w r)) t ∧
    |deriv (fun r => S.liveOwn G a k (w r)) t| ≤
      S.ownBudget a (L+2-log (min (S.x k) 1)) D (d t) (w t) := by
  let C := L+2-log (min (S.x k) 1)
  let R := S.rateBudget a (d t) C D
  have ctrl := S.priceControl k c b
  have z := S.slotSpeed p k ctrl cd hw
  have val (M) : |S.shifted (slopeField G k) a M (w t)| ≤ C := by
    have u (m) := (ctrl _ (S.pathPosition p k hw.self_of_nhds.1 hw.self_of_nhds.2 (M m)).1).1
    unfold shifted
    apply abs_integral_le_integral_abs.trans
    simpa using! integral_mono (countBounded (r := S.rateAt a (w t)) u).abs (integrable_const _) u
  have cp := (abs_nonneg _).trans (val id)
  have rp := (abs_nonneg _).trans (z id).2
  let F := fun i r => w r i * ((Pi.single k 1 : Fin n → ℝ) (S.slot i) * (S.K i*a)) *
    S.priceDiff G a k i (w r)
  have h (i) : DifferentiableAt ℝ (F i) t ∧ |deriv (F i) t| ≤ S.mixedBudget a C D (d t) (w t) i := by
    let M := fun m : ι → ℕ => m + Pi.single i 1
    have diff : DifferentiableAt ℝ (fun r => S.priceDiff G a k i (w r)) t ∧
        |deriv (fun r => S.priceDiff G a k i (w r)) t| ≤ R + R := by
      have j := (z id).1.hasDerivAt.sub (z M).1.hasDerivAt
      refine ⟨j.differentiableAt,?_⟩
      erw [j.deriv]
      exact (abs_sub _ _).trans (add_le_add (z id).2 (z M).2)
    have v := (abs_sub _ _).trans (add_le_add (val id) (val M))
    have kp := mul_nonneg (S.kp i) p.le
    have l := (hw.self_of_nhds.1 i).2.mul_const
      ((Pi.single k 1 : Fin n → ℝ) (S.slot i) * (S.K i*a))
    have prod := productSpeed l.differentiableAt diff v
    refine ⟨prod.1,prod.2.trans ?_⟩
    rw [l.deriv,mixedBudget]
    by_cases e : S.slot i = k
    · rw [e,Pi.single_eq_same,one_mul,abs_mul,abs_of_nonneg kp,abs_mul,abs_of_nonneg kp]
    rw [Pi.single_eq_of_ne e]
    simp only [zero_mul,mul_zero,abs_zero,add_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) kp) (add_nonneg cp cp))
      (mul_nonneg (mul_nonneg (abs_nonneg _) kp) (add_nonneg rp rp))
  obtain ⟨j,l⟩ := sumSpeed h
  have hd := (z id).1.hasDerivAt.add j.hasDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  erw [hd.deriv]
  exact (abs_add_le _ _).trans (add_le_add (z id).2 l)

end SpatialBarrier.Frame.ScaleData

end

/-! ### DonorDrift -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t V L D H M B r v : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def donorDriftRate (V L D B : ℝ) (i : ι) :=
  √B*(V+V*S.driftRate V)*(2*√(S.B i)*(L+D+4+|log (S.K i+S.P i)|)+2)

theorem donorDrift (g : ValidPrice G L D H M) (tp : 0 < t) (late : 1 ≤ -log t)
    (ta : t ≤ a) (atop : a ≤ 2*t) (au : a ≤ 1) (vp : 0 ≤ V) (i : ι)
    (bp : 0 < S.b i) (bn : 0 ≤ B) (vv : v^2 ≤ B*S.b i)
    (dv : ∀ j, |d r j| ≤ V) (wv : |w r i| ≤ V)
    (cd : ∀ j, ContinuousAt (fun u => d u j) r)
    (hw : ∀ᶠ u in 𝓝 r, (∀ j, 0 ≤ w u j ∧ HasDerivAt (fun z => w z j) (d u j) u) ∧
      (∀ j, S.slot j ≠ S.slot i → d u j = 0)) :
    DifferentiableAt ℝ (fun u => v*S.liveDonor G a i (w u)) r ∧
    |deriv (fun u => v*S.liveDonor G a i (w u)) r| ≤ S.donorDriftRate V L D B i*t*(-log t) := by
  have ap := tp.trans_le ta
  have h := S.donorMixed ap au i bp g.smooth (fun x hx => (g.ray.2 x hx).2) cd hw
  have j := h.1.hasDerivAt.const_mul v
  refine ⟨j.differentiableAt,?_⟩
  rw [j.deriv,abs_mul]
  apply (mul_le_mul_of_nonneg_left h.2 (abs_nonneg v)).trans
  have lp := g.lp
  have dp := g.dp
  have q := S.driftPos vp
  have m := zero_le_one.trans late
  unfold donorDriftRate
  split
  next cap =>
    have big := (S.kp i).trans (S.big i).le
    have kp := add_pos_of_nonneg_of_pos (S.kp i) (S.pp i)
    have low := cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le atop 2) big)
    have cl := cappedRootLog bp tp late big low (add_nonneg lp dp) kp
    have u := sqrt_le_sqrt vv
    rw [sqrt_sq_eq_abs,sqrt_mul bn] at u
    let C := L+2-log (S.donorFloor i)
    have cp : 0 ≤ C := by
      unfold C donorFloor
      linarith only [log_nonpos (lt_min (div_pos bp kp) one_pos).le (min_le_right _ _),lp]
    have y := (S.driftBound ap.le cp dp vp dv).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left q.le au) (add_nonneg cp dp))
    have f : |d r i| * C+|w r i| * S.rateBudget a (d r) C D ≤ (V+V*S.driftRate V)*(C+D) := by
      linarith only [mul_le_mul_of_nonneg_right (dv i) cp,
        mul_le_mul wv y (S.rateNonneg ap.le _ cp dp) vp,mul_nonneg vp dp]
    refine (mul_le_mul_of_nonneg_left f (abs_nonneg v)).trans ?_
    apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
    unfold C donorFloor
    linarith only [mul_le_mul_of_nonneg_left cl (by positivity : 0 ≤ √B*(V+V*S.driftRate V))]
  rw [mul_zero]
  positivity

end SpatialBarrier.Frame.ScaleData

end

/-! ### OwnDrift -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t V L D H M C : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def ownRate (V : ℝ) :=
  S.driftRate V + ∑ i, 2*V*S.K i*(1+S.driftRate V)

theorem ownBound (p : 0 < a) (au : a ≤ 1) (cp : 0 ≤ C) (dp : 0 ≤ D)
    (vp : 0 ≤ V) (dv : ∀ i, |d t i| ≤ V) (wv : ∀ i, |w t i| ≤ V) :
    S.ownBudget a C D (d t) (w t) ≤ S.ownRate V*a*(C+D) := by
  have h := S.driftBound p.le cp dp vp dv
  have j := S.driftPos vp
  have u := S.rateNonneg p.le (d t) cp dp
  have m := h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left j.le au) (add_nonneg cp dp))
  unfold ownBudget ownRate
  rw [add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
  apply add_le_add (by rwa [mul_comm (S.driftRate V) a]) (Finset.sum_le_sum fun i _ => ?_)
  unfold mixedBudget
  have k := S.kp i
  have l := mul_le_mul_of_nonneg_right (dv i) (mul_nonneg k p.le)
  have r := mul_le_mul_of_nonneg_right (wv i) (mul_nonneg k p.le)
  linarith only [mul_le_mul_of_nonneg_right l cp,mul_nonneg (mul_nonneg vp (mul_nonneg k p.le)) dp,
    mul_le_mul r m u (mul_nonneg vp (mul_nonneg k p.le))]

theorem ownDrift [DecidableEq ι] (g : ValidPrice G L D H M) (p : 0 < a)
    (au : a ≤ 1) (k : Fin n) (late : 1 ≤ -log (S.x k)) (vp : 0 ≤ V)
    (dv : ∀ j, |d t j| ≤ V) (wv : ∀ j, |w t j| ≤ V)
    (cd : ∀ j, ContinuousAt (fun u => d u j) t)
    (hw : ∀ᶠ u in 𝓝 t, (∀ j, 0 ≤ w u j ∧ HasDerivAt (fun z => w z j) (d u j) u) ∧
      (∀ j, S.slot j ≠ k → d u j = 0)) :
    DifferentiableAt ℝ (fun u => S.liveOwn G a k (w u)) t ∧
    |deriv (fun u => S.liveOwn G a k (w u)) t| ≤ S.ownRate V*a*((L+D+3)*(-log (S.x k))) := by
  have h := S.ownMixed p k g.smooth (fun x hx => (g.ray.2 x hx).2) cd hw
  refine ⟨h.1,h.2.trans ?_⟩
  have l : S.x k ≤ 1 := by
    by_contra! e
    linarith only [late,log_pos e]
  rw [min_eq_left l]
  have r := S.driftPos vp
  have j : 0 ≤ S.ownRate V := add_nonneg r.le (Finset.sum_nonneg fun i _ => by
    have b := S.kp i
    positivity)
  have q := add_nonneg g.lp g.dp
  apply (S.ownBound p au (by linarith only [late,g.lp]) g.dp vp dv wv).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg j p.le)
  linarith only [late,mul_le_mul_of_nonneg_left late q]

end SpatialBarrier.Frame.ScaleData

end

/-! ### DoubleDrift -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame

variable {F J : ℝ → ℝ → ℝ} {x B t : ℝ}

theorem doubleDrift (tp : 0 < t)
    (meas : ∀ᶠ y in 𝓝 x, Integrable (fun r => F y (r*t)) doubleLaw)
    (h : ∀ᶠ y in 𝓝 x, ∀ a ∈ Set.Ioo t (2*t),
      HasDerivAt (fun z => F z a) (J y a) y ∧ |J y a| ≤ B) :
    HasDerivAt (fun y => ∫ r, F y (r*t) ∂doubleLaw)
      (∫ r, J x (r*t) ∂doubleLaw) x ∧
    Integrable (fun r => J x (r*t)) doubleLaw ∧ |∫ r, J x (r*t) ∂doubleLaw| ≤ B := by
  classical
  let f (y r : ℝ) := F y (r*t)
  let j (y r : ℝ) := J y (r*t)
  let q (u : ℝ) := if Integrable (f (x+u)) doubleLaw then
      fun r => u⁻¹ • (f (x+u) r - f x r) else fun _ => (0:ℝ)
  have ini : Integrable (f x) doubleLaw := meas.self_of_nhds
  have mq (u) : AEStronglyMeasurable (q u) doubleLaw := by
    unfold q
    split
    next a => exact ((a.sub ini).const_mul u⁻¹).aestronglyMeasurable
    exact aestronglyMeasurable_const
  have mw : ∀ᵐ r ∂doubleLaw, r*t ∈ Set.Ioo t (2*t) :=
    doubleSupport.mono fun _ hr => windowScale tp hr (mem_of_mem_nhds (bandMem tp))
  have mj : AEStronglyMeasurable (j x) doubleLaw := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) mq ?_
    have e : Tendsto (fun u => x+u) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have c : Continuous (fun u : ℝ => x+u) := by fun_prop
      simpa using! (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [mw] with r hr
    apply (h.self_of_nhds _ hr).1.tendsto_slope_zero_right.congr'
    filter_upwards [e.eventually meas] with u hu
    unfold q
    rw [ite_eq_left (show Integrable (f (x+u)) doubleLaw from hu)]
  obtain ⟨s,hs,sub⟩ := eventually_iff_exists_mem.mp h
  have z := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := j) hs
    (meas.mono fun _ h => h.aestronglyMeasurable) ini mj
    (mw.mono fun _ hr y hy => (norm_eq_abs _).trans_le (sub y hy _ hr).2) (integrable_const B)
    (mw.mono fun _ hr y hy => (sub y hy _ hr).1)
  refine ⟨z.2,z.1,?_⟩
  have b := norm_integral_le_of_norm_le_const (f := j x)
    (mw.mono fun _ hr => (norm_eq_abs _).trans_le (h.self_of_nhds _ hr).2)
  simpa only [norm_eq_abs,probReal_univ,mul_one] using! b

end SpatialBarrier.Frame

end

/-! ### LiveRowDrift -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {a t V L D H M B x : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def liveRow (G : (Fin n → ℝ) → ℝ) (a : ℝ) (k : Fin n)
    (z : ℝ) (v w : ι → ℝ) :=
  z*S.liveOwn G a k w + ∑ i, v i*S.liveDonor G a i w

theorem liveRowEq (G : (Fin n → ℝ) → ℝ) (a : ℝ) (k : Fin n) (z : ℝ) (v : ι → ℝ) :
    S.liveRow G a k z v S.w = S.rowPrice G a S.x S.b k z v := by
  simp only [liveRow,rowPrice,liveOwn_eq,liveDonor_eq]

noncomputable def rowDriftRate (V L D B t : ℝ) (k : Fin n) (z : ℝ) :=
  |z| * (S.ownRate V*(2*t)*((L+D+3)*(-log (S.x k)))) +
  ∑ i, S.donorDriftRate V L D B i*t*(-log t)

theorem liveRowDrift (g : ValidPrice G L D H M) (tp : 0 < t) (late : 1 ≤ -log t)
    (ta : t ≤ a) (atop : a ≤ 2*t) (au : a ≤ 1) (vp : 0 ≤ V)
    (k : Fin n) (low : S.x k ≤ t) (z : ℝ) (v : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (bn : 0 ≤ B) (vv : ∀ i, (v i)^2 ≤ B*S.b i)
    (out : ∀ i, S.slot i ≠ k → v i = 0)
    (dv : ∀ j, |d x j| ≤ V) (wv : ∀ j, |w x j| ≤ V)
    (cd : ∀ j, ContinuousAt (fun u => d u j) x)
    (hw : ∀ᶠ u in 𝓝 x, (∀ j, 0 ≤ w u j ∧ HasDerivAt (fun z => w z j) (d u j) u) ∧
      (∀ j, S.slot j ≠ k → d u j = 0)) :
    DifferentiableAt ℝ (fun u => S.liveRow G a k z v (w u)) x ∧
    |deriv (fun u => S.liveRow G a k z v (w u)) x| ≤ S.rowDriftRate V L D B t k z := by
  have l := late.trans (neg_le_neg (log_le_log (S.pos k) low))
  have j := S.ownDrift g (tp.trans_le ta) au k l vp dv wv cd hw
  have p := S.driftPos vp
  have lp := g.lp
  have dp := g.dp
  have u := zero_le_one.trans late
  have f (i) : DifferentiableAt ℝ (fun r => v i*S.liveDonor G a i (w r)) x ∧
      |deriv (fun r => v i*S.liveDonor G a i (w r)) x| ≤ S.donorDriftRate V L D B i*t*(-log t) := by
    by_cases h : S.slot i = k
    · exact S.donorDrift g tp late ta atop au vp i (bp i) bn (vv i) dv (wv i) cd (by rw [h];exact hw)
    simp only [out i h,zero_mul,differentiableAt_const,deriv_const',abs_zero,true_and]
    unfold donorDriftRate
    positivity
  have y := sumSpeed f
  have r := (j.1.hasDerivAt.const_mul z).add y.1.hasDerivAt
  refine ⟨r.differentiableAt,?_⟩
  unfold liveRow rowDriftRate
  refine (congrArg abs r.deriv).trans_le ?_
  apply (abs_add_le _ _).trans (add_le_add _ y.2)
  rw [abs_mul]
  have q : 0 ≤ S.ownRate V := add_nonneg p.le (Finset.sum_nonneg fun i _ => by
    have m := S.kp i
    positivity)
  have s := zero_le_one.trans l
  exact mul_le_mul_of_nonneg_left (j.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left atop q) (by positivity))) (abs_nonneg z)

noncomputable def liveMean (G : (Fin n → ℝ) → ℝ) (t : ℝ) (k : Fin n)
    (z : ℝ) (v w : ι → ℝ) :=
  ∫ r, S.liveRow G (r*t) k z v w ∂doubleLaw

theorem liveMeanDrift (g : ValidPrice G L D H M) (tp : 0 < t) (late : 1 ≤ -log t)
    (tu : 2*t ≤ 1) (vp : 0 ≤ V)
    (k : Fin n) (low : S.x k ≤ t) (z : ℝ) (v : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (bn : 0 ≤ B) (vv : ∀ i, (v i)^2 ≤ B*S.b i)
    (out : ∀ i, S.slot i ≠ k → v i = 0)
    (hw : ∀ᶠ y in 𝓝 x, ∀ i, 0 ≤ w y i ∧ HasDerivAt (fun u => w u i) (d y i) y ∧
      ContinuousAt (fun u => d u i) y ∧ |d y i| ≤ V ∧ |w y i| ≤ V ∧
      (S.slot i ≠ k → d y i = 0)) :
    DifferentiableAt ℝ (fun u => S.liveMean G t k z v (w u)) x ∧
    |deriv (fun u => S.liveMean G t k z v (w u)) x| ≤ S.rowDriftRate V L D B t k z := by
  let F := fun y a => S.liveRow G a k z v (w y)
  let J := fun y a => deriv (fun u => F u a) y
  have m : ∀ᶠ y in 𝓝 x, Integrable (fun r => F y (r*t)) doubleLaw := by
    filter_upwards [hw] with y hy
    let A : ScaleData n ι := {S with w := w y, wp := fun i => (hy i).1}
    change Integrable (fun r => A.liveRow G (r*t) k z v A.w) doubleLaw
    simp only [liveRowEq]
    exact (A.meanRowPrice g tp k z v).1
  have h : ∀ᶠ y in 𝓝 x, ∀ a ∈ Set.Ioo t (2*t),
      HasDerivAt (fun u => F u a) (J y a) y ∧ |J y a| ≤ S.rowDriftRate V L D B t k z := by
    filter_upwards [hw.eventually_nhds] with y hy
    intro a ha
    have b := hy.self_of_nhds
    have l := S.liveRowDrift (d := d) (w := w) (x := y) g tp late ha.1.le ha.2.le
      (ha.2.le.trans tu) vp k low z v bp bn vv out
      (fun i => (b i).2.2.2.1) (fun i => (b i).2.2.2.2.1) (fun i => (b i).2.2.1)
      (hy.mono fun _ q => ⟨fun i => ⟨(q i).1,(q i).2.1⟩,fun i => (q i).2.2.2.2.2⟩)
    exact ⟨l.1.hasDerivAt,l.2⟩
  have l := doubleDrift (F := F) (J := J) tp m h
  exact ⟨l.1.differentiableAt,(congrArg abs l.1.deriv).trans_le l.2.2⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### MeanWeightDerivative -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a t V L D H M x : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def weightMean (G : (Fin n → ℝ) → ℝ) (t : ℝ) (w : ι → ℝ) :=
  ∫ r, S.weighted G (r*t) w ∂doubleLaw

noncomputable def velocityMean (G : (Fin n → ℝ) → ℝ) (t : ℝ) (w d : ι → ℝ) :=
  ∫ r, S.liveVelocity G (r*t) w d ∂doubleLaw

noncomputable def velocityRate (V L D : ℝ) := ∑ i, V*S.fluxRate L D i

theorem meanWeightDerivative (g : ValidPrice G L D H M) (tp : 0 < t) (tu : 2*t ≤ 1)
    (late : 1 ≤ -log t) (vp : 0 ≤ V)
    (hw : ∀ᶠ u in 𝓝 x, ∀ i, 0 ≤ w u i ∧ HasDerivAt (fun z => w z i) (d u i) u ∧
      ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V) :
    HasDerivAt (fun y => S.weightMean G t (w y)) (S.velocityMean G t (w x) (d x)) x ∧
    Integrable (fun r => S.liveVelocity G (r*t) (w x) (d x)) doubleLaw ∧
    |S.velocityMean G t (w x) (d x)| ≤ S.velocityRate V L D*((2*t)^2*(-log t)) := by
  have b (v) := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  apply doubleDrift (F := fun y a => S.weighted G a (w y))
    (J := fun y a => S.liveVelocity G a (w y) (d y)) tp
  · filter_upwards [hw] with y hy
    let T : ScaleData n ι := {S with w := w y, wp := fun i => (hy i).1}
    exact windowInt doubleSupport tp (T.continuousScale tp g.ray.1 b) (mem_of_mem_nhds (bandMem tp))
  filter_upwards [hw.eventually_nhds] with y hy
  intro a ha
  let T : ScaleData n ι := {S with w := w y, wp := fun i => (hy.self_of_nhds i).1}
  have ap := tp.trans ha.1
  have au := ha.2.le.trans tu
  have h := T.weightDerivative ap g.ray b (w := w) (d := d) (t := y) rfl
    (fun i => (hy.self_of_nhds i).2.2.1) (fun i => hy.mono fun _ u => ⟨(u i).1,(u i).2.1⟩)
  refine ⟨h,?_⟩
  change |∑ i, d y i*T.coefficient G a i| ≤ _
  unfold velocityRate
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have c := T.coefficientBounds ap au g.support g.smooth (fun v hv => (g.ray.2 v hv).2) g.lp g.dp i
  rw [abs_mul,abs_of_nonneg c.1,mul_assoc]
  refine mul_le_mul (hy.self_of_nhds i).2.2.2 (c.2.trans ?_) c.1 vp
  exact (S.fluxBound g.lp g.dp tp late ha.1.le i).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ap.le ha.2.le 2)
      (zero_le_one.trans late)) (S.fluxPos g.lp g.dp i))

end SpatialBarrier.Frame.ScaleData

end

/-! ### VelocityDrift -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D H M x : ℝ} {w d e : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

theorem velocityIntegrable (g : ValidPrice G L D H M) (tp : 0 < t) (tu : 2*t ≤ 1)
    (late : 1 ≤ -log t) (vp : 0 ≤ V) (u v : ι → ℝ)
    (pos : ∀ i, 0 < u i) (b : ∀ i, |v i| ≤ V) :
    Integrable (fun r => S.liveVelocity G (r*t) u v) doubleLaw := by
  have h : ∀ᶠ y in 𝓝 (0:ℝ), ∀ i, 0 ≤ u i+y*v i ∧
      HasDerivAt (fun z => u i+z*v i) (v i) y ∧
      ContinuousAt (fun _ : ℝ => v i) y ∧ |v i| ≤ V := by
    refine eventually_all.mpr fun i => ?_
    have a : Continuous (fun y : ℝ => u i+y*v i) := by fun_prop
    filter_upwards [(a.continuousAt (x := 0)).eventually
      (lt_mem_nhds (show 0 < u i+0*v i by simpa using! pos i))] with y hy
    exact ⟨le_of_lt hy,by simpa using! ((hasDerivAt_id' y).mul_const (v i)).const_add (u i),
      continuousAt_const,b i⟩
  simpa using! (S.meanWeightDerivative (w := fun y i => u i+y*v i)
    (d := fun _ => v) g tp tu late vp h).2.1

theorem velocityDrift (g : ValidPrice G L D H M) (tp : 0 < t) (tu : 2*t ≤ 1)
    (late : 1 ≤ -log t) (vp : 0 ≤ V) (k : Fin n)
    (hw : ∀ᶠ y in 𝓝 x, ∀ i, 0 < w y i ∧ HasDerivAt (fun z => w z i) (d y i) y ∧
      ContinuousAt (fun z => d z i) y ∧ DifferentiableAt ℝ (fun z => e z i) y ∧
      |d y i| ≤ V ∧ |e y i| ≤ V ∧ |deriv (fun z => e z i) y| ≤ V ∧
      (S.slot i ≠ k → d y i = 0 ∧ e y i = 0)) :
    DifferentiableAt ℝ (fun y => S.velocityMean G t (w y) (e y)) x ∧
    |deriv (fun y => S.velocityMean G t (w y) (e y)) x| ≤
      (∑ i, S.mixedRate V L D i)*((2*t)^2*(-log t)) := by
  let F := fun y a => S.liveVelocity G a (w y) (e y)
  let J := fun y a => deriv (fun z => F z a) y
  have m : ∀ᶠ y in 𝓝 x, Integrable (fun r => F y (r*t)) doubleLaw :=
    hw.mono fun y hy => S.velocityIntegrable g tp tu late vp _ _
      (fun i => (hy i).1) (fun i => (hy i).2.2.2.2.2.1)
  have h : ∀ᶠ y in 𝓝 x, ∀ a ∈ Set.Ioo t (2*t),
      HasDerivAt (fun z => F z a) (J y a) y ∧
      |J y a| ≤ (∑ i, S.mixedRate V L D i)*((2*t)^2*(-log t)) := by
    filter_upwards [hw.eventually_nhds] with y hy
    intro a ha
    have b := hy.self_of_nhds
    let T : ScaleData n ι := {S with w := w y, wp := fun i => (b i).1.le}
    have ap := tp.trans ha.1
    have au := ha.2.le.trans tu
    have z := T.weightCross (w := w) (e := e) (d := d) (t := y) ap au k g rfl
      (fun i => (b i).2.2.1) (fun i => (b i).2.2.2.1)
      (hy.mono fun _ l => ⟨fun i => ⟨(l i).1.le,(l i).2.1⟩,
        fun i u => ((l i).2.2.2.2.2.2.2 u).1, fun i u => ((l i).2.2.2.2.2.2.2 u).2⟩)
    refine ⟨z.1.hasDerivAt,z.2.trans ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    apply (S.chargeBound (d := d y) (e := e y) (z := fun i => deriv (fun r => e r i) y)
      g.lp g.dp tp late ha.1.le au vp (fun j => (b j).2.2.2.2.1) (fun j => (b j).2.2.2.2.2.1)
      (fun j => (b j).2.2.2.2.2.2.1) i).trans
    have l := S.fluxPos g.lp g.dp i
    have q := S.driftPos vp
    have r := (S.kp i).trans_lt (S.big i)
    have dp := g.dp
    unfold mixedRate
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ap.le ha.2.le 2)
      (zero_le_one.trans late)) (by positivity)
  have z := doubleDrift (F := F) (J := J) tp m h
  exact ⟨z.1.differentiableAt,(congrArg abs z.1.deriv).trans_le z.2.2⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### CreditDrift -/

section

open MeasureTheory Real Set Filter Topology
namespace SpatialBarrier.Frame

variable {B b t V v : ℝ}

noncomputable def bonusCredit (B b t : ℝ) := 4*(-log t)*capAverage doubleLaw B b t

theorem creditDrift (tp : 0 < t) (late : 1 ≤ -log t) (big : 0 < B) (bp : 0 ≤ b) :
    DifferentiableAt ℝ (bonusCredit B b) t ∧
    |bonusCredit B b t| ≤ 16*B*t^2*(-log t) ∧
    |deriv (bonusCredit B b) t| ≤ 48*B*t*(-log t) := by
  have a := capAverageDeriv (b := b) doubleSupport tp big
  have q : |capAverage doubleLaw B b t| ≤ B*(2*t)^2 := by
    unfold capAverage
    rw [← norm_eq_abs,← mul_one (B*(2*t)^2),← show doubleLaw.real univ = 1 from probReal_univ]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [doubleSupport] with r hr
    have h := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
    have l : 0 ≤ fullCap B b (r*t) := le_min bp (mul_nonneg big.le (sq_nonneg _))
    rw [norm_of_nonneg l]
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tp.trans h.1).le h.2.le 2) big.le)
  have u : |deriv (capAverage doubleLaw B b) t| ≤ 8*B*t := by
    rw [abs_of_nonneg a.2.1]
    exact a.2.2.trans (by split <;> first | exact le_rfl | positivity)
  have lp := zero_le_one.trans late
  have h : HasDerivAt (bonusCredit B b) _ t :=
    (((hasDerivAt_id' t).log tp.ne').neg.const_mul 4).mul a.1.hasDerivAt
  refine ⟨h.differentiableAt,?_,?_⟩
  · unfold bonusCredit
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(-log t))]
    linarith only [mul_le_mul_of_nonneg_left q lp]
  rw [h.deriv]
  apply (abs_add_le _ _).trans
  rw [Pi.neg_apply,abs_mul,abs_mul (4*(-log t)),abs_of_nonneg (by positivity : 0 ≤ 4*(-log t)),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_neg,abs_of_pos (by positivity : 0 < 1/t)]
  have j := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 4*(1/t))
  rw [show 4*(1/t)*(B*(2*t)^2)=16*B*t by field_simp;ring] at j
  linarith only [j,mul_le_mul_of_nonneg_left u lp,mul_le_mul_of_nonneg_left late (mul_pos big tp).le]

end SpatialBarrier.Frame

end

/-! ### BonusMove -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame

variable {B b t A v : ℝ}

theorem bonusGateBound (tp : 0 < t) (late : 1 ≤ -log t) (big : 0 < B)
    (ap : 0 ≤ A) (vv : v^2 ≤ A*b) :
    |v*(4*(-log t)*capGate B b t)| ≤ 8*√A*√B*t*(-log t) := by
  have lp := zero_le_one.trans late
  by_cases j : b ≤ B*(2*t)^2
  · have h := sqrt_le_sqrt (vv.trans (mul_le_mul_of_nonneg_left j ap))
    rw [sqrt_sq_eq_abs,sqrt_mul ap,sqrt_mul big.le,sqrt_sq (by positivity)] at h
    have z := (gateScale B b tp).2.2
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by positivity) z.1)]
    have e := mul_le_of_le_one_right (show 0 ≤ 4*(-log t) by positivity) z.2
    exact (mul_le_mul h e (mul_nonneg (by positivity) z.1) (by positivity)).trans_eq (by ring)
  have e : capGate B b t = 0 := by
    unfold capGate
    apply integral_eq_zero_of_ae
    filter_upwards [doubleSupport] with r hr
    have h := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
    exact ite_eq_right fun a => j (a.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tp.trans h.1).le h.2.le 2) big.le))
  rw [e,mul_zero,mul_zero,abs_zero]
  positivity

namespace ScaleData
variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {V x : ℝ} {w d : ℝ → ι → ℝ}

noncomputable def bonusMove (I : Finset (Fin n)) (t : ℝ) (w : ι → ℝ) :=
  ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I), w i*bonusCredit (S.B i) (S.b i) t

noncomputable def bonusRate (V : ℝ) := ∑ i, V*S.B i

theorem bonusWeight (I : Finset (Fin n)) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun y => w y i) (d x i) x) :
    HasDerivAt (fun y => S.bonusMove I t (w y)) (S.bonusMove I t (d x)) x :=
  HasDerivAt.fun_sum fun i _ => (h i).mul_const _

theorem bonusMoveBound (I : Finset (Fin n)) (tp : 0 < t) (late : 1 ≤ -log t)
    (vp : 0 ≤ V) (u : ι → ℝ) (uv : ∀ i, |u i| ≤ V) :
    |S.bonusMove I t u| ≤ 16*S.bonusRate V*t^2*(-log t) ∧
    DifferentiableAt ℝ (fun a => S.bonusMove I a u) t ∧
    |deriv (fun a => S.bonusMove I a u) t| ≤ 48*S.bonusRate V*t*(-log t) := by
  have h (i) := creditDrift tp late ((S.kp i).trans_lt (S.big i)) (S.bp i)
  let s := Finset.univ.filter fun i => S.slot i ∈ I
  have j := HasDerivAt.fun_sum (u := s) fun i _ => (h i).1.hasDerivAt.const_mul (u i)
  refine ⟨?_,j.differentiableAt,?_⟩
  · unfold bonusMove bonusRate
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun i _ => ?_))
    rw [abs_mul]
    exact (mul_le_mul (uv i) (h i).2.1 (abs_nonneg _) vp).trans_eq (by ring)
  refine (congrArg abs j.deriv).trans_le ?_
  unfold bonusRate
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [abs_mul]
  exact (mul_le_mul (uv i) (h i).2.2 (abs_nonneg _) vp).trans_eq (by ring)

end ScaleData
end SpatialBarrier.Frame

end

/-! ### WeightScaleCross -/

section

open MeasureTheory Real Filter Set Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D H M x y : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

theorem weightScaleDiff (g : ValidPrice G L D H M) (tp : 0 < t)
    (a b : ι → ℝ) (ap : ∀ i, 0 ≤ a i) (bp : ∀ i, 0 ≤ b i)
    (h : ∀ r ∈ Icc t (2*t), |S.weighted G r b-S.weighted G r a| ≤ V) :
    |deriv (fun r => S.weightMean G r b) t-deriv (fun r => S.weightMean G r a) t| ≤ 20*V/t := by
  let A : ScaleData n ι := {S with w := a, wp := ap}
  let B : ScaleData n ι := {S with w := b, wp := bp}
  have u (T : ScaleData n ι) : ContinuousOn (T.average G) (Ioi 0) := by
    intro r hr
    have z : 0 < r := hr
    exact ((T.continuousScale (half_pos z) g.ray.1
      (fun v => (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2) (b := 2*r)).continuousAt
      (Icc_mem_nhds (half_lt_self z) (by linarith))).continuousWithinAt
  have i (T : ScaleData n ι) {r : ℝ} (p : 0 < r) :
      Integrable (fun s => T.average G (s*r)) doubleLaw :=
    windowInt doubleSupport p ((u T).mono (fun _ hx => p.trans_le hx.1)) (mem_of_mem_nhds (bandMem p))
  have e : (fun r => ∫ s, (B.average G - A.average G) (s*r) ∂doubleLaw) =ᶠ[𝓝 t]
      B.averagedPrice G doubleLaw - A.averagedPrice G doubleLaw := by
    filter_upwards [lt_mem_nhds tp] with r hr
    exact integral_sub (i B hr) (i A hr)
  have z := doubleEstimate ((u B).sub (u A)) tp (M := V) (b := 0) (fun r hr => by
    rw [sub_zero]
    exact h r hr)
  have l := (B.externalFirst tp ∅ g.ray g.bound).1.hasDerivAt.sub
    (A.externalFirst tp ∅ g.ray g.bound).1.hasDerivAt
  have m := z.2.1
  rw [e.deriv_eq,l.deriv] at m
  exact m

theorem weightScaleCross (g : ValidPrice G L D H M) (tp : 0 < t)
    (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V) (le : x ≤ y)
    (hw : ∀ r ∈ Icc x y, ∀ᶠ u in 𝓝 r, ∀ i, 0 ≤ w u i ∧
      HasDerivAt (fun z => w z i) (d u i) u ∧ ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V) :
    |deriv (fun r => S.weightMean G r (w y)) t-deriv (fun r => S.weightMean G r (w x)) t| ≤
      80*S.velocityRate V L D*t*(-log t)*(y-x) := by
  have b (v) := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  let C := S.velocityRate V L D*((2*t)^2*(-log t))
  have h (a) (ha : a ∈ Icc t (2*t)) : |S.weighted G a (w y)-S.weighted G a (w x)| ≤ C*(y-x) := by
    let f := fun r => S.weighted G a (w r)
    have ap := tp.trans_le ha.1
    have j (r) (hr : r ∈ Icc x y) : DifferentiableAt ℝ f r ∧ ‖deriv f r‖ ≤ C := by
      let T : ScaleData n ι := {S with w := w r, wp := fun i => ((hw r hr).self_of_nhds i).1}
      have c (i) := ((hw r hr).self_of_nhds i).2.2.1
      have p (i) := (hw r hr).mono fun u hu => And.intro (hu i).1 (hu i).2.1
      refine ⟨(T.weightDerivative ap g.ray b (w := w) (d := d) rfl c p).differentiableAt,?_⟩
      rw [norm_eq_abs]
      apply (T.weightSpeed ap (ha.2.trans tu) g.ray g.support b g.smooth g.lp g.dp
        (w := w) (d := d) rfl c p).trans
      unfold C velocityRate
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc V]
      have l := T.coefficientBounds ap (ha.2.trans tu) g.support g.smooth
        (fun v hv => (g.ray.2 v hv).2) g.lp g.dp i
      refine mul_le_mul ((hw r hr).self_of_nhds i).2.2.2 ?_ (l.1.trans l.2) vp
      exact (S.fluxBound g.lp g.dp tp late ha.1 i).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ap.le ha.2 2)
          (zero_le_one.trans late)) (S.fluxPos g.lp g.dp i))
    have m := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le
      (fun r hr => (j r hr).1) (fun r hr => (j r hr).2) (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
    simpa only [norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le)] using! m
  apply (S.weightScaleDiff g tp _ _ (fun i => ((hw x (left_mem_Icc.mpr le)).self_of_nhds i).1)
    (fun i => ((hw y (right_mem_Icc.mpr le)).self_of_nhds i).1) h).trans_eq
  unfold C
  field_simp
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### ReverseWeightScale -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a b V L D H M x : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

theorem reverseWeightScale (g : ValidPrice G L D H M) (ap : 0 < a)
    (bu : 2*b ≤ 1) (late : 1 ≤ -log b) (vp : 0 ≤ V) (le : a ≤ b)
    (hw : ∀ᶠ u in 𝓝 x, ∀ i, 0 ≤ w u i ∧
      HasDerivAt (fun z => w z i) (d u i) u ∧ ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V) :
    |S.velocityMean G b (w x) (d x)-S.velocityMean G a (w x) (d x)| ≤
      80*S.velocityRate V L D*b*(-log a)*(b-a) := by
  let F := fun t y => S.weightMean G t (w y)
  let P := fun t y => deriv (fun r => F r y) t
  have l := S.meanWeightDerivative g ap (by linarith)
    (late.trans (neg_le_neg (log_le_log ap le))) vp hw
  have r := S.meanWeightDerivative g (ap.trans_le le) bu late vp hw
  rw [← r.1.deriv,← l.1.deriv]
  apply swapBound (F := F) (P := P) le l.1.differentiableAt r.1.differentiableAt
  · filter_upwards [hw] with y hy
    intro t ht
    let A : ScaleData n ι := {S with w := w y, wp := fun i => (hy i).1}
    exact (A.externalFirst (ap.trans_le ht.1) ∅ g.ray g.bound).1.hasDerivAt
  obtain ⟨ε,ep,h⟩ := Metric.mem_nhds_iff.mp hw.eventually_nhds
  filter_upwards [Metric.ball_mem_nhds x ep] with y hy
  intro t ht
  have tp := ap.trans_le ht.1
  have tu : 2*t ≤ 1 := by linarith only [ht.2,bu]
  have lt := late.trans (neg_le_neg (log_le_log tp ht.2))
  have q : 0 ≤ S.velocityRate V L D :=
    Finset.sum_nonneg fun i _ => mul_nonneg vp (S.fluxPos g.lp g.dp i)
  have m : 80*S.velocityRate V L D*t*(-log t) ≤ 80*S.velocityRate V L D*b*(-log a) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      (neg_le_neg (log_le_log ap ht.1)) (zero_le_one.trans lt) (by have := ap.trans_le le; positivity)
  have hx : x ∈ Metric.ball x ε := Metric.mem_ball_self ep
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m (abs_nonneg _))
  rcases le_total x y with u|u
  · rw [abs_of_nonneg (sub_nonneg.mpr u)]
    exact S.weightScaleCross g tp tu lt vp u fun _ hz =>
      h ((convex_ball x ε).ordConnected.out hx hy hz)
  rw [abs_sub_comm,abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr u)]
  exact S.weightScaleCross g tp tu lt vp u fun _ hz =>
    h ((convex_ball x ε).ordConnected.out hy hx hz)

end SpatialBarrier.Frame.ScaleData

end

/-! ### WeightValueSlope -/

section

open Real MeasureTheory Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D H M x : ℝ} {w d e : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def weightValue (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ) (w : ι → ℝ) :=
  S.weightMean G t w + 4*(-log t)*(∑ k ∈ I, S.x k) + S.bonusMove I t w

noncomputable def weightSlope (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ) (w d : ι → ℝ) :=
  S.velocityMean G t w d + S.bonusMove I t d

noncomputable def weightRate (V L D : ℝ) := 4*S.velocityRate V L D+16*S.bonusRate V

theorem weightValueEq (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ) :
    S.weightValue G I t S.w = S.actual G I t S.x S.b := by
  unfold weightValue actual bonusMove bonusCredit
  simp only [mul_add,Finset.mul_sum,← add_assoc]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  ring

theorem weightValueSlope (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V)
    (hw : ∀ᶠ u in 𝓝 x, ∀ i, 0 ≤ w u i ∧ HasDerivAt (fun z => w z i) (d u i) u ∧
      ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V) :
    HasDerivAt (fun u => S.weightValue G I t (w u)) (S.weightSlope G I t (w x) (d x)) x ∧
    |S.weightSlope G I t (w x) (d x)| ≤ S.weightRate V L D*t^2*(-log t) := by
  have h := S.meanWeightDerivative g tp tu late vp hw
  have b := S.bonusWeight (w := w) (d := d) (x := x) I t (fun i => (hw.self_of_nhds i).2.1)
  refine ⟨(h.1.add_const (4*(-log t)*(∑ k ∈ I, S.x k))).add b,?_⟩
  unfold weightSlope weightRate
  apply (abs_add_le _ _).trans
  apply (add_le_add h.2.2 (S.bonusMoveBound I tp late vp (d x)
    (fun i => (hw.self_of_nhds i).2.2.2)).1).trans_eq
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### WeightSlopeDrift -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D H M x : ℝ} {w d e : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def residentRate (V L D : ℝ) := 4*(∑ i, S.mixedRate V L D i)+16*S.bonusRate V

theorem weightSlopeDrift (I : Finset (Fin n)) (g : ValidPrice G L D H M) (tp : 0 < t) (tu : 2*t ≤ 1)
    (late : 1 ≤ -log t) (vp : 0 ≤ V) (k : Fin n)
    (hw : ∀ᶠ y in 𝓝 x, ∀ i, 0 < w y i ∧ HasDerivAt (fun z => w z i) (d y i) y ∧
      ContinuousAt (fun z => d z i) y ∧ DifferentiableAt ℝ (fun z => e z i) y ∧
      |d y i| ≤ V ∧ |e y i| ≤ V ∧ |deriv (fun z => e z i) y| ≤ V ∧
      (S.slot i ≠ k → d y i = 0 ∧ e y i = 0)) :
    DifferentiableAt ℝ (fun y => S.weightSlope G I t (w y) (e y)) x ∧
    |deriv (fun y => S.weightSlope G I t (w y) (e y)) x| ≤
      S.residentRate V L D*t^2*(-log t) := by
  let z := fun y i => deriv (fun u => e u i) y
  have h := S.velocityDrift g tp tu late vp k hw
  have b := S.bonusWeight (w := e) (d := z) (x := x) I t
    (fun i => (hw.self_of_nhds i).2.2.2.1.hasDerivAt)
  have u := h.1.hasDerivAt.add b
  refine ⟨u.differentiableAt,(congrArg abs u.deriv).trans_le ?_⟩
  apply (abs_add_le _ _).trans
  have m := (S.bonusMoveBound I tp late vp (z x) (fun i => (hw.self_of_nhds i).2.2.2.2.2.2.1)).1
  apply (add_le_add h.2 m).trans_eq
  unfold residentRate
  ring

theorem bonusScaleSlope (I : Finset (Fin n)) (tp : 0 < t) (late : 1 ≤ -log t)
    (hw : ∀ i, HasDerivAt (fun u => w u i) (d x i) x) :
    HasDerivAt (fun u => deriv (fun z => S.bonusMove I z (w u)) t)
      (deriv (fun z => S.bonusMove I z (d x)) t) x := by
  let s := Finset.univ.filter fun i => S.slot i ∈ I
  let c := fun i => deriv (bonusCredit (S.B i) (S.b i)) t
  have eq (a : ι → ℝ) : deriv (fun z => S.bonusMove I z a) t = ∑ i ∈ s, a i*c i :=
    (HasDerivAt.fun_sum (u := s) fun i _ =>
      (creditDrift tp late ((S.kp i).trans_lt (S.big i)) (S.bp i)).1.hasDerivAt.const_mul (a i)).deriv
  simp only [eq]
  exact HasDerivAt.fun_sum fun i _ => (hw i).mul_const _

end SpatialBarrier.Frame.ScaleData

end

/-! ### ExternalDrift -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D H M x y : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def externalRate (V L D : ℝ) :=
  80*S.velocityRate V L D + 48*S.bonusRate V

theorem externalDrift (I : Finset (Fin n)) (g : ValidPrice G L D H M) (tp : 0 < t)
    (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V) (le : x ≤ y)
    (hw : ∀ r ∈ Icc x y, ∀ᶠ u in 𝓝 r, ∀ i, 0 ≤ w u i ∧
      HasDerivAt (fun z => w z i) (d u i) u ∧ ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V) :
    |deriv (fun r => S.weightValue G I r (w y)) t-deriv (fun r => S.weightValue G I r (w x)) t| ≤
      S.externalRate V L D*t*(-log t)*(y-x) := by
  let F := fun u => deriv (fun z => S.bonusMove I z (w u)) t
  have h (r) (hr : r ∈ Icc x y) : DifferentiableAt ℝ F r ∧
      ‖deriv F r‖ ≤ 48*S.bonusRate V*t*(-log t) := by
    have b := (hw r hr).self_of_nhds
    have j := S.bonusScaleSlope (w := w) (d := d) (x := r) I tp late (fun i => (b i).2.1)
    refine ⟨j.differentiableAt,?_⟩
    rw [norm_eq_abs]
    exact (congrArg abs j.deriv).trans_le (S.bonusMoveBound I tp late vp (d r) (fun i => (b i).2.2.2)).2.2
  have m := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le (fun z hz => (h z hz).1)
    (fun z hz => (h z hz).2) (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le)] at m
  let C := fun z => 4*(-log z)*(∑ i ∈ I, S.x i)
  have c : DifferentiableAt ℝ C t := by unfold C;fun_prop (disch := exact tp.ne')
  have e (r) (hr : r ∈ Icc x y) :
      deriv (fun z => S.weightValue G I z (w r)) t =
        deriv (fun z => S.weightMean G z (w r)) t + deriv C t + F r := by
    let A : ScaleData n ι := {S with w := w r, wp := fun i => ((hw r hr).self_of_nhds i).1}
    have j := HasDerivAt.fun_sum (u := Finset.univ.filter fun i => S.slot i ∈ I)
      fun i _ => (creditDrift tp late ((S.kp i).trans_lt (S.big i)) (S.bp i)).1.hasDerivAt.const_mul (w r i)
    exact (((A.externalFirst tp I g.ray g.bound).1.hasDerivAt.add c.hasDerivAt).add
      j.differentiableAt.hasDerivAt).deriv
  rw [e y (right_mem_Icc.mpr le),e x (left_mem_Icc.mpr le),add_sub_add_comm,
    add_sub_add_right_eq_sub]
  apply (abs_add_le _ _).trans
  apply (add_le_add (S.weightScaleCross g tp tu late vp le hw) m).trans_eq
  unfold externalRate
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### LiveBase -/

section

open Real MeasureTheory Filter Topology Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V L D H M x y B : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def bonusFlow (I : Finset (Fin n)) (t : ℝ) (v w : ι → ℝ) :=
  ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I),
    w i*(v i*(4*(-log t)*capGate (S.B i) (S.b i) t))

noncomputable def liveBase (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ) (k : Fin n)
    (z : ℝ) (v w : ι → ℝ) :=
  S.liveMean G t k z v w + z*(4*(-log t)*(if k ∈ I then 1 else 0)) + S.bonusFlow I t v w

noncomputable def flowRate (V B : ℝ) := ∑ i, V*(8*√B*√(S.B i))

theorem liveBaseEq (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (k : Fin n) (z : ℝ) (v : ι → ℝ) :
    S.liveBase G I t k z v S.w = S.rowBase G I k z v t := by
  have h : S.liveMean G t k z v S.w = S.rowMean G t k z v := by
    simp only [liveMean,liveRowEq]
    exact (S.meanRowPrice g tp k z v).2
  unfold liveBase rowBase selectedBase donorBase bonusFlow
  rw [h,Finset.sum_filter]
  unfold rowMean
  simp only [mul_add,Finset.sum_add_distrib]
  have e : (∑ i, if S.slot i ∈ I then S.w i*(v i*(4*(-log t)*capGate (S.B i) (S.b i) t)) else 0) =
      ∑ i, v i*(4*(-log t)*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring
  rw [e]
  ring

omit [DecidableEq ι] in
theorem flowDrift (I : Finset (Fin n)) (tp : 0 < t) (late : 1 ≤ -log t)
    (bn : 0 ≤ B) (vp : 0 ≤ V) (v : ι → ℝ) (vv : ∀ i, (v i)^2 ≤ B*S.b i)
    (dv : ∀ i, |d x i| ≤ V) (hw : ∀ i, HasDerivAt (fun u => w u i) (d x i) x) :
    HasDerivAt (fun u => S.bonusFlow I t v (w u)) (S.bonusFlow I t v (d x)) x ∧
    |S.bonusFlow I t v (d x)| ≤ S.flowRate V B*t*(-log t) := by
  refine ⟨HasDerivAt.fun_sum fun i _ => (hw i).mul_const _,?_⟩
  unfold bonusFlow flowRate
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun i _ => ?_))
  rw [abs_mul]
  exact (mul_le_mul (dv i) (bonusGateBound tp late ((S.kp i).trans_lt (S.big i)) bn (vv i))
    (abs_nonneg _) vp).trans_eq (by ring)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PartDrift -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V L D H M x y B : ℝ} {w d : ℝ → ι → ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def livePart (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) (z : ℝ) (v w : ι → ℝ) :=
  S.liveBase G I t k z v w + z*deriv (fun u => S.weightValue G I u w) t

theorem livePartEq (I : Finset (Fin n)) (g : ValidPrice G L D H M) (tp : 0 < t)
    (k : Fin n) (z : ℝ) (v : ι → ℝ) (bp : ∀ i, 0 < S.b i) :
    S.livePart G I t k z v S.w = S.scalePart G I k z v S.x S.b t := by
  have j : S.atSlice G I t k z v S.x S.b = S.rowBase G I k z v t :=
    (S.frozenBase g tp I k z v fun i e => ((bp i).ne' e).elim).deriv
  unfold livePart scalePart
  simp only [j,S.liveBaseEq I g tp,S.weightValueEq]

noncomputable def partRate (V L D B t : ℝ) (k : Fin n) (z : ℝ) :=
  S.rowDriftRate V L D B t k z + S.flowRate V B*t*(-log t) +
    |z| * (S.externalRate V L D*t*(-log t))

theorem partDrift (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V) (le : x ≤ y)
    (k : Fin n) (low : S.x k ≤ t) (z : ℝ) (v : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (bn : 0 ≤ B) (vv : ∀ i, (v i)^2 ≤ B*S.b i)
    (out : ∀ i, S.slot i ≠ k → v i = 0)
    (hw : ∀ r ∈ Icc x y, ∀ᶠ u in 𝓝 r, ∀ i, 0 ≤ w u i ∧ HasDerivAt (fun z => w z i) (d u i) u ∧
      ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V ∧ |w u i| ≤ V ∧
      (S.slot i ≠ k → d u i = 0)) :
    |S.livePart G I t k z v (w y)-S.livePart G I t k z v (w x)| ≤
      S.partRate V L D B t k z*(y-x) := by
  let f := fun u => S.liveBase G I t k z v (w u)
  have a (u) (hu : u ∈ Icc x y) : DifferentiableAt ℝ f u ∧
      ‖deriv f u‖ ≤ S.rowDriftRate V L D B t k z + S.flowRate V B*t*(-log t) := by
    have h := S.liveMeanDrift g tp late tu vp k low z v bp bn vv out (hw u hu)
    have m := (hw u hu).self_of_nhds
    have b := S.flowDrift (w := w) (d := d) (x := u) I tp late bn vp v vv
      (fun i => (m i).2.2.2.1) (fun i => (m i).2.1)
    have j := (h.1.hasDerivAt.add_const (z*(4*(-log t)*(if k ∈ I then 1 else 0)))).add b.1
    refine ⟨j.differentiableAt,?_⟩
    rw [norm_eq_abs]
    exact (congrArg abs j.deriv).trans_le ((abs_add_le _ _).trans (add_le_add h.2 b.2))
  have m := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le (fun r hr => (a r hr).1)
    (fun r hr => (a r hr).2) (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le)] at m
  have e := S.externalDrift (w := w) (d := d) I g tp tu late vp le fun r hr =>
    (hw r hr).mono fun u h i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.1⟩
  unfold livePart partRate
  rw [add_sub_add_comm,← mul_sub,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add m
  rw [abs_mul,mul_assoc (|z|) (S.externalRate V L D*t*(-log t))]
  exact mul_le_mul_of_nonneg_left e (abs_nonneg z)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PartBound -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D B z : ℝ}

noncomputable def weightCost (V L D B : ℝ) :=
  4*√B*S.ownRate V*(L+D+3) + (∑ i, S.donorDriftRate V L D B i) +
    S.flowRate V B + √B*S.externalRate V L D

theorem partBound (tp : 0 < t) (late : 1 ≤ -log t) (tu : t ≤ 1)
    (k : Fin n) (low : S.x k ≤ t) (vp : 0 ≤ V) (bn : 0 ≤ B)
    (lp : 0 ≤ L) (dp : 0 ≤ D) (zz : z^2 ≤ B*S.x k) :
    S.partRate V L D B t k z ≤ S.weightCost V L D B*t*(-log t) := by
  have j := S.pos k
  have r := sqrt_le_sqrt zz
  rw [sqrt_sq_eq_abs,sqrt_mul bn] at r
  have h : |z| ≤ √B := r.trans (mul_le_of_le_one_right (sqrt_nonneg B)
    (by simpa using! sqrt_le_sqrt (low.trans tu)))
  have l := zero_le_one.trans late
  have p := l.trans (neg_le_neg (log_le_log j low))
  have m : |z| * (-log (S.x k)) ≤ 2*√B*(-log t) := by
    have a := rootLogBound j
    linarith only [mul_le_mul_of_nonneg_right r p,
      mul_le_mul_of_nonneg_left a (sqrt_nonneg B),mul_le_mul_of_nonneg_left late (sqrt_nonneg B)]
  have q := S.driftPos vp
  have b : 0 ≤ S.ownRate V := add_nonneg q.le (Finset.sum_nonneg fun i _ => by
    have e := S.kp i
    positivity)
  have v : 0 ≤ S.velocityRate V L D :=
    Finset.sum_nonneg fun i _ => mul_nonneg vp (S.fluxPos lp dp i)
  have c : 0 ≤ S.bonusRate V :=
    Finset.sum_nonneg fun i _ => mul_nonneg vp ((S.kp i).trans (S.big i).le)
  have e : 0 ≤ S.externalRate V L D := by unfold externalRate; positivity
  unfold partRate rowDriftRate weightCost
  rw [← Finset.sum_mul,← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ S.ownRate V*t*(L+D+3)),
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ S.externalRate V L D*t*(-log t))]

end SpatialBarrier.Frame.ScaleData

end

/-! ### SlopeBySupport -/

section

open Real Filter Topology
namespace SpatialBarrier

theorem slopeBySupport {α : Type*} {l : Filter α} {F : α → ℝ → ℝ} {P : α → ℝ}
    {f : ℝ → ℝ} {p C : ℝ} (d : HasDerivAt f p 0)
    (c : ∀ᶠ h in 𝓝 (0:ℝ), Tendsto (fun z => F z h) l (𝓝 (f h)))
    (supp : ∀ᶠ h in 𝓝 (0:ℝ), ∀ᶠ z in l, F z h-F z 0 ≤ P z*h+C*h^2) :
    Tendsto P l (𝓝 p) := by
  have h : Tendsto (fun u : ℝ => (f u-f 0)/u-C*u) (𝓝[≠] 0) (𝓝 p) := by
    have i : Tendsto (fun u : ℝ => C*u) (𝓝[≠] 0) (𝓝 (C*0)) :=
      tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    have j := d.tendsto_slope_zero.sub i
    simpa only [zero_add,smul_eq_mul,inv_mul_eq_div,mul_zero,sub_zero] using! j
  have k (u) (cu : Tendsto (fun z => F z u) l (𝓝 (f u))) :
      Tendsto (fun z => (F z u-F z 0)/u-C*u) l (𝓝 ((f u-f 0)/u-C*u)) :=
    ((cu.sub c.self_of_nhds).div_const u).sub_const _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have b := h.mono_left (nhdsGT_le_nhdsNE 0)
    obtain ⟨u,hu,pu,cu,su⟩ := ((b.eventually (lt_mem_nhds ha)).and
      ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and ((c.and supp).filter_mono nhdsWithin_le_nhds))).exists
    filter_upwards [(k u cu).eventually (lt_mem_nhds hu),su] with z hz sz
    apply hz.trans_le
    rw [sub_le_iff_le_add,div_le_iff₀ (show 0 < u from pu)]
    linarith only [sz]
  intro a ha
  have b := h.mono_left (nhdsLT_le_nhdsNE 0)
  obtain ⟨u,hu,pu,cu,su⟩ := ((b.eventually (gt_mem_nhds ha)).and
    ((show ∀ᶠ u in 𝓝[<] (0:ℝ), u < 0 from self_mem_nhdsWithin).and ((c.and supp).filter_mono nhdsWithin_le_nhds))).exists
  filter_upwards [(k u cu).eventually (gt_mem_nhds hu),su] with z hz sz
  apply lt_of_le_of_lt _ hz
  rw [le_sub_iff_add_le,le_div_iff_of_neg (show u < 0 from pu)]
  linarith only [sz]

end SpatialBarrier

end

/-! ### SlopeBySecond -/

section

open Real Filter Topology
namespace SpatialBarrier

theorem slopeBySecond {F : ℝ → ℝ → ℝ} {x C ε : ℝ}
    (ep : 0 < ε)
    (c : ∀ᶠ h in 𝓝 (0:ℝ), ContinuousAt (fun z => F z h) x)
    (d : ∀ᶠ z in 𝓝 x, ∀ u ∈ Metric.ball (0:ℝ) ε,
      DifferentiableAt ℝ (F z) u ∧ DifferentiableAt ℝ (deriv (F z)) u ∧
      |deriv (deriv (F z)) u| ≤ C) :
    ContinuousAt (fun z => deriv (F z) 0) x := by
  have o : (0:ℝ) ∈ Metric.ball (0:ℝ) ε := Metric.mem_ball_self ep
  apply slopeBySupport (l := 𝓝 x) (F := F) (f := F x) (C := C)
    (d.self_of_nhds _ o).1.hasDerivAt c
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) ep] with h hh
  filter_upwards [d] with z hz
  have b := convex_ball (0:ℝ) ε
  have cp := (abs_nonneg _).trans (hz _ o).2.2
  let R := fun u => F z u-deriv (F z) 0*u
  have r (u) (hu : u ∈ Metric.ball (0:ℝ) ε) :
      HasDerivAt R (deriv (F z) u-deriv (F z) 0) u := by
    simpa only [mul_one] using! (hz _ hu).1.hasDerivAt.sub
      ((hasDerivAt_id' u).const_mul (deriv (F z) 0))
  have l (u) (hu : u ∈ Set.uIcc 0 h) : ‖deriv R u‖ ≤ C*|h| := by
    have v := b.ordConnected.uIcc_subset o hh hu
    have j := b.norm_image_sub_le_of_norm_deriv_le (fun w hw => (hz w hw).2.1)
      (fun w hw => (norm_eq_abs _).trans_le (hz w hw).2.2) o v
    rw [norm_eq_abs,norm_eq_abs,sub_zero] at j
    rw [norm_eq_abs,(r _ v).deriv]
    refine j.trans (mul_le_mul_of_nonneg_left ?_ cp)
    rcases Set.mem_uIcc.mp hu with m|m
    · rw [abs_of_nonneg m.1,abs_of_nonneg (m.1.trans m.2)]
      exact m.2
    rw [abs_of_nonpos m.2,abs_of_nonpos (m.1.trans m.2)]
    exact neg_le_neg m.1
  have j := (convex_uIcc (0:ℝ) h).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (r u (b.ordConnected.uIcc_subset o hh hu)).differentiableAt) l
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [norm_eq_abs,norm_eq_abs,sub_zero,mul_assoc,abs_mul_abs_self] at j
  unfold R at j
  linarith only [(le_abs_self _).trans j]

end SpatialBarrier

end

/-! ### SlopeAlong -/

section

open Real Filter Topology Set
namespace SpatialBarrier

theorem slopeAlong {F : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {x : ℝ} (ca : ContinuousAt a x)
    (c : ∀ᶠ h in 𝓝 (0:ℝ), ContinuousAt (fun z => F z (a z+h)) x)
    (d : ∀ᶠ p in 𝓝 (x,a x), DifferentiableAt ℝ (F p.1) p.2 ∧
      DifferentiableAt ℝ (deriv (F p.1)) p.2)
    {C : ℝ} (b : ∀ᶠ p in 𝓝 (x,a x), |deriv (deriv (F p.1)) p.2| ≤ C) :
    ContinuousAt (fun z => deriv (F z) (a z)) x := by
  let G := fun z u => F z (a z+u)
  have eq (z) : deriv (G z) = fun u => deriv (F z) (a z+u) := by
    funext u
    exact deriv_comp_const_add (F z) (a z) u
  have j : Tendsto (fun p : ℝ × ℝ => (p.1,a p.1+p.2)) (𝓝 (x,0)) (𝓝 (x,a x)) := by
    have h : ContinuousAt (fun p : ℝ × ℝ => (p.1,a p.1+p.2)) (x,0) :=
      continuousAt_fst.prodMk ((ca.comp continuousAt_fst).add continuousAt_snd)
    simpa only [add_zero] using! h.tendsto
  have E := j.eventually (d.and b)
  rw [nhds_prod_eq] at E
  obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp E
  obtain ⟨ε,ep,u⟩ := Metric.mem_nhds_iff.mp ht
  have l : ContinuousAt (fun z => deriv (G z) 0) x := by
    apply slopeBySecond (C := C) ep c
    filter_upwards [hs] with z hz
    intro r hr
    have q : (DifferentiableAt ℝ (F z) (a z+r) ∧ DifferentiableAt ℝ (deriv (F z)) (a z+r)) ∧
        |deriv (deriv (F z)) (a z+r)| ≤ C := h (show (z,r) ∈ s ×ˢ t from ⟨hz,u hr⟩)
    refine ⟨(q.1.1.hasDerivAt.comp_const_add (a z) r).differentiableAt,?_⟩
    rw [eq]
    have i := q.1.2.hasDerivAt.comp_const_add (a z) r
    exact ⟨i.differentiableAt,(congrArg abs i.deriv).trans_le q.2⟩
  simpa only [eq,add_zero] using! l

end SpatialBarrier

end

/-! ### MovingIncrement -/

section

open Filter Real Topology Set
namespace SpatialBarrier

theorem movingIncrement {F P : ℝ → ℝ → ℝ}
    (d : ∀ᶠ h in 𝓝 (0:ℝ), ∀ u ∈ Set.uIcc 0 h, HasDerivAt (F h) (P h u) u)
    (c : ∀ r : ℝ → ℝ, ContinuousAt r 0 → r 0 = 0 → ContinuousAt (fun h => P h (r h)) 0) :
    HasDerivAt (fun h => F h h-F h 0) (P 0 0) 0 := by
  have j (h : ℝ) : ∃ u ∈ Set.uIcc 0 h,
      (h ≠ 0 → (∀ v ∈ Set.uIcc 0 h, HasDerivAt (F h) (P h v) v) →
        P h u = (F h h-F h 0)/h) := by
    by_cases b : h ≠ 0 ∧ ∀ v ∈ Set.uIcc 0 h, HasDerivAt (F h) (P h v) v
    · rcases b.1.lt_or_gt with e|e
      · rw [uIcc_of_ge e.le] at b ⊢
        obtain ⟨u,hu,m⟩ := exists_hasDerivAt_eq_slope (F h) (P h) e
          (fun v hv => (b.2 v hv).continuousAt.continuousWithinAt)
          (fun v hv => b.2 v (Ioo_subset_Icc_self hv))
        refine ⟨u,Ioo_subset_Icc_self hu,fun _ _ => ?_⟩
        rw [m,zero_sub,div_neg,← neg_div,neg_sub]
      rw [uIcc_of_le e.le] at b ⊢
      obtain ⟨u,hu,m⟩ := exists_hasDerivAt_eq_slope (F h) (P h) e
        (fun v hv => (b.2 v hv).continuousAt.continuousWithinAt)
        (fun v hv => b.2 v (Ioo_subset_Icc_self hv))
      exact ⟨u,Ioo_subset_Icc_self hu,fun _ _ => by simpa using! m⟩
    exact ⟨0,left_mem_uIcc,fun i l => (b ⟨i,l⟩).elim⟩
  choose r hr e using j
  have o : r 0 = 0 := by simpa using! hr 0
  have cr : ContinuousAt r 0 := by
    unfold ContinuousAt
    rw [o]
    have i : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := tendsto_id
    have z : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝 0) (𝓝 0) := tendsto_const_nhds
    have l : Tendsto (fun h => min 0 h) (𝓝 (0:ℝ)) (𝓝 0) := by simpa using! z.min i
    have u : Tendsto (fun h => max 0 h) (𝓝 (0:ℝ)) (𝓝 0) := by simpa using! z.max i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l u
      (fun h => (hr h).1) (fun h => (hr h).2)
  have k := (c r cr o).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [o] at k
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin,d.filter_mono nhdsWithin_le_nhds] with h hn dh
  simp only [slope_def_field,sub_zero,sub_self]
  exact e h hn dh

end SpatialBarrier

end

/-! ### CountPath -/

section

open Real MeasureTheory Filter Topology
open scoped NNReal
namespace SpatialBarrier.Frame

variable {ι : Type*} [Fintype ι] {x A : ℝ}

theorem countPath (R : ℝ → ι → ℝ≥0) (F : ℝ → (ι → ℕ) → ℝ)
    (r : ContinuousAt R x) (c : ∀ m, ContinuousAt (fun y => F y m) x)
    (b : ∀ᶠ y in 𝓝 x, ∀ m, |F y m| ≤ A) :
    ContinuousAt (fun y => ∫ m, F y m ∂countsLaw (R y)) x := by
  let K := fun i => R x i+1
  let J := fun y m => jointMass (R y) m * F y m
  have h : ∀ᶠ y in 𝓝 x, R y ≤ K := by
    refine eventually_all.mpr fun i => ?_
    exact (((continuous_apply i).continuousAt.comp r).eventually
      (gt_mem_nhds (show R x i < K i by simp [K]))).mono fun _ u => le_of_lt u
  have u : Summable (fun m => massFactor K * jointMass K m * A) :=
    (((countsOne K).mul_left (massFactor K)).mul_right A).summable
  have p (m) : ContinuousAt (fun y => J y m) x := by
    apply ContinuousAt.mul _ (c m)
    unfold jointMass
    unfold ContinuousAt
    apply tendsto_finsetProd
    intro i _
    change ContinuousAt (fun y => countMass (R y i) (m i)) x
    simp only [countMass,ProbabilityTheory.poissonMeasure_real_singleton]
    have ri : ContinuousAt (fun y => R y i) x := (continuous_apply i).continuousAt.comp r
    fun_prop
  have j : Tendsto (fun y => ∑' m, J y m) (𝓝 x) (𝓝 (∑' m, J x m)) := by
    refine tendsto_tsum_of_dominated_convergence (f := J) u (fun m => (p m).tendsto) ?_
    filter_upwards [h,b] with y hy by'
    intro m
    unfold J
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (jointNonneg _ _)]
    exact mul_le_mul (jointDom hy m) (by' m) (abs_nonneg _)
      ((jointNonneg _ _).trans (jointDom hy m))
  have e : (fun y => ∑' m, J y m) =ᶠ[𝓝 x] fun y => ∫ m, F y m ∂countsLaw (R y) :=
    b.mono fun y hy => (jointSum (r := R y) (countBounded hy)).tsum_eq
  exact (show ContinuousAt (fun y => ∑' m, J y m) x from j).congr e

end SpatialBarrier.Frame

end

/-! ### FreeAveragePath -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {L D H M x : ℝ} {G : (Fin n → ℝ) → ℝ}
    {X : ℝ → Fin n → ℝ} {b w : ℝ → ι → ℝ} {a : ℝ → ℝ}

noncomputable def freeAverage (G : (Fin n → ℝ) → ℝ) (a : ℝ)
    (X : Fin n → ℝ) (b w : ι → ℝ) :=
  ∫ m, G (jumpPoint X S.slot (fun i => basePart (S.B i) (b i) (S.K i)
    (X (S.slot i)) (w i) a) (S.sizeAt a X b) m) ∂countsLaw (S.rateAt a w)

theorem freeAveragePath (g : ValidPrice G L D H M) (p : 0 < a x)
    (ca : ContinuousAt a x) (cx : ContinuousAt X x)
    (cb : ContinuousAt b x) (cw : ContinuousAt w x) :
    ContinuousAt (fun u => S.freeAverage G (a u) (X u) (b u) (w u)) x := by
  unfold freeAverage
  apply countPath (A := M)
  · unfold rateAt jumpRate
    apply tendsto_pi_nhds.mpr
    intro i
    have j : ContinuousAt (fun y => w y i*S.P i*a y) x :=
      (((continuous_apply i).continuousAt.comp cw).mul continuousAt_const).mul ca
    exact (continuous_real_toNNReal.tendsto _).comp j.tendsto
  · intro m
    apply g.ray.1.continuousAt.comp
    unfold jumpPoint
    apply ContinuousAt.add cx
    refine tendsto_finsetSum _ fun i _ => ?_
    let f := fun u => basePart (S.B i) (b u i) (S.K i) (X u (S.slot i)) (w u i) (a u) + m i * S.sizeAt (a u) (X u) (b u) i
    have nz (i : ι) : S.P i*a x ≠ 0 := (mul_pos (S.pp i) p).ne'
    have h : ContinuousAt f x := by
      unfold f sizeAt basePart jumpSize shortCap fullCap
      have u := ((continuous_apply i).continuousAt.comp cb).min ((continuousAt_const (y := S.B i)).mul (ca.pow 2))
      have v := u.min (((continuousAt_const (y := S.K i)).mul ((continuous_apply (S.slot i)).continuousAt.comp cx)).mul ca)
      exact (((continuous_apply i).continuousAt.comp cw).mul v).add (continuousAt_const.mul
        ((u.sub v).div (continuousAt_const.mul ca) (nz i)))
    exact h.tendsto.smul tendsto_const_nhds
  exact Eventually.of_forall fun _ _ => (abs_of_nonneg (g.bound _).1).trans_le (g.bound _).2

end SpatialBarrier.Frame.ScaleData

end

/-! ### FreePricePath -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {L D H M x : ℝ} {G : (Fin n → ℝ) → ℝ}
    {X : ℝ → Fin n → ℝ} {b w : ℝ → ι → ℝ} {a : ℝ → ℝ}

noncomputable def freePrice (G : (Fin n → ℝ) → ℝ) (a : ℝ)
    (X : Fin n → ℝ) (b w : ι → ℝ) :=
  ∫ r, S.freeAverage G (r*a) X b w ∂doubleLaw

theorem freePricePath (g : ValidPrice G L D H M) (p : 0 < a x)
    (ca : ContinuousAt a x) (cx : ContinuousAt X x)
    (cb : ContinuousAt b x) (cw : ContinuousAt w x) :
    ContinuousAt (fun u => S.freePrice G (a u) (X u) (b u) (w u)) x := by
  let F := fun u r => S.freeAverage G (r*a u) (X u) (b u) (w u)
  have h : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (F u) doubleLaw := by
    filter_upwards [ca.eventually (lt_mem_nhds p)] with u hu
    apply Integrable.aestronglyMeasurable
    change 0 < a u at hu
    refine windowInt (f := fun r => S.freeAverage G r (X u) (b u) (w u)) doubleSupport hu ?_ (mem_of_mem_nhds (bandMem hu))
    intro r hr
    exact (S.freeAveragePath (a := id) (X := fun _ => X u) (b := fun _ => b u) (w := fun _ => w u)
      g (lt_of_lt_of_le hu hr.1) continuousAt_id continuousAt_const continuousAt_const
      continuousAt_const).continuousWithinAt
  unfold ContinuousAt
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ => M) h ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun u => Eventually.of_forall fun r => ?_
    unfold F freeAverage
    rw [← mul_one M,← show (countsLaw (S.rateAt (r*a u) (w u))).real Set.univ = 1 from probReal_univ]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun _ => (norm_of_nonneg (g.bound _).1).trans_le (g.bound _).2
  filter_upwards [doubleSupport] with r hr
  have q := windowScale p hr (mem_of_mem_nhds (bandMem p))
  exact (S.freeAveragePath (a := fun u => r*a u) g (p.trans q.1)
    (continuousAt_const.mul ca) cx cb cw).tendsto

end SpatialBarrier.Frame.ScaleData

end

/-! ### FreeValuePath -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame

theorem capPath {B x : ℝ} {a b : ℝ → ℝ} (big : 0 < B) (p : 0 < a x)
    (ca : ContinuousAt a x) (cb : ContinuousAt b x) :
    ContinuousAt (fun u => capAverage doubleLaw B (b u) (a u)) x := by
  let F := fun q => capAverage doubleLaw B q 1
  have c (q) : ContinuousAt F q :=
    (unshift (x := q) (f := F) (capInput (b := q) one_pos big).differentiableAt).continuousAt
  have d := cb.div (ca.pow 2) (pow_ne_zero 2 p.ne')
  apply ((ca.pow 2).mul ((c _).comp d)).congr
  filter_upwards [ca.eventually (lt_mem_nhds p)] with u hu
  change 0 < a u at hu
  change a u^2*F (b u / a u^2) = _
  unfold F capAverage
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  simp only [fullCap,mul_one]
  rw [mul_min_of_nonneg _ _ (sq_nonneg _),mul_div_cancel₀ _ (pow_ne_zero _ hu.ne')]
  congr 1
  ring

namespace ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {L D H M x : ℝ} {G : (Fin n → ℝ) → ℝ}
    {X : ℝ → Fin n → ℝ} {b w : ℝ → ι → ℝ} {a : ℝ → ℝ}

noncomputable def freeValue (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (a : ℝ) (X : Fin n → ℝ) (b w : ι → ℝ) :=
  S.freePrice G a X b w + 4*(-log a)*((∑ k ∈ I, X k) +
    ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I),
      w i * capAverage doubleLaw (S.B i) (b i) a)

theorem freeValuePath (I : Finset (Fin n)) (g : ValidPrice G L D H M) (p : 0 < a x)
    (ca : ContinuousAt a x) (cx : ContinuousAt X x)
    (cb : ContinuousAt b x) (cw : ContinuousAt w x) :
    ContinuousAt (fun u => S.freeValue G I (a u) (X u) (b u) (w u)) x := by
  apply ContinuousAt.add (S.freePricePath g p ca cx cb cw)
  refine ContinuousAt.mul (continuousAt_const.mul (ca.log p.ne').neg) (ContinuousAt.add ?_ ?_)
  · exact tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.comp cx
  exact tendsto_finsetSum _ fun i _ =>
    ((continuous_apply i).continuousAt.comp cw).mul (capPath ((S.kp i).trans_lt (S.big i))
      p ca ((continuous_apply i).continuousAt.comp cb))

end ScaleData
end SpatialBarrier.Frame

end

/-! ### CapPlane -/

section

open Real Filter Topology MeasureTheory
namespace SpatialBarrier.Frame

theorem capPlane {B t : ℝ} (tp : 0 < t) (b y : ℝ) :
    capAverage doubleLaw B y t-capAverage doubleLaw B b t ≤ (y-b)*capGate B b t := by
  have c (x) : Continuous (fullCap B x) := by unfold fullCap; fun_prop
  have i (x) := windowInt doubleSupport tp (c x).continuousOn (mem_of_mem_nhds (bandMem tp))
  have j : Integrable (fun r => if b ≤ B*(r*t)^2 then (1:ℝ) else 0) doubleLaw :=
    (integrable_const (1 : ℝ)).indicator
      (show MeasurableSet {r : ℝ | b ≤ B*(r*t)^2} from measurableSet_le measurable_const (by fun_prop))
  unfold capAverage capGate
  rw [← integral_sub (i y) (i b),← integral_const_mul]
  apply integral_mono_ae ((i y).sub (i b)) (j.const_mul (y-b))
  refine Eventually.of_forall fun r => ?_
  simp only [Pi.sub_apply,fullCap]
  split
  next l =>
    rw [min_eq_left l,mul_one]
    linarith only [min_le_left y (B*(r*t)^2)]
  next l =>
    rw [min_eq_right (le_of_not_ge l),mul_zero]
    exact sub_nonpos.mpr (min_le_right _ _)

namespace ScaleData
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {L D H M t : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem meanPlane (g : ValidPrice G L D H M) (tp : 0 < t) (k : Fin n)
    (z h : ℝ) (v : ι → ℝ) (q : stepPoint S.x k (h*z) ∈ positiveCone (Fin n))
    (p : ∀ i, 0 ≤ S.b i+h*v i) :
    S.totalPrice G t (stepPoint S.x k (h*z)) (fun i => S.b i+h*v i) -
      S.totalPrice G t S.x S.b ≤ h*S.rowMean G t k z v := by
  have b (u) := (abs_of_nonneg (g.bound u).1).trans_le (g.bound u).2
  have i := windowInt doubleSupport tp (S.valueContinuous tp g.ray.1 b q p)
    (mem_of_mem_nhds (bandMem tp))
  have j := windowInt doubleSupport tp (S.valueContinuous tp g.ray.1 b S.pos S.bp)
    (mem_of_mem_nhds (bandMem tp))
  have u := S.meanRowPrice g tp k z v
  unfold totalPrice
  rw [← u.2,← integral_sub i j,← integral_const_mul]
  apply integral_mono_ae (i.sub j) (u.1.const_mul h)
  filter_upwards [doubleSupport] with r hr
  have a := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
  have e : stepPoint S.x k (h*z)-S.x = (h*z) • Pi.single k 1 := by simp [stepPoint]
  simpa only [Pi.sub_apply,rowPrice,add_sub_cancel_left,mul_add,Finset.mul_sum,mul_assoc] using!
    S.cloudTangent (tp.trans a.1) S.pos S.bp g.ray g.support b k q p e

end ScaleData
end SpatialBarrier.Frame

end

/-! ### FrozenPlane -/

section

open Real Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {L D H M t : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem frozenPlane (I : Finset (Fin n)) (g : ValidPrice G L D H M) (tp : 0 < t)
    (tu : t ≤ 1) (k : Fin n) (z h : ℝ) (v : ι → ℝ)
    (q : stepPoint S.x k (h*z) ∈ positiveCone (Fin n))
    (p : ∀ i, 0 ≤ S.b i+h*v i) :
    S.frozenSlice G I t k z v h-S.frozenSlice G I t k z v 0 ≤ h*S.rowBase G I k z v t := by
  let s := Finset.univ.filter fun i => S.slot i ∈ I
  have b : (∑ i ∈ s, S.w i*capAverage doubleLaw (S.B i) (S.b i+h*v i) t) -
      (∑ i ∈ s, S.w i*capAverage doubleLaw (S.B i) (S.b i) t) ≤
      h*(∑ i ∈ s, v i*(S.w i*capGate (S.B i) (S.b i) t)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have j := capPlane (B := S.B i) tp (S.b i) (S.b i+h*v i)
    linarith only [mul_le_mul_of_nonneg_left j (S.wp i)]
  have a : (∑ j ∈ I, stepPoint S.x k (h*z) j) =
      (∑ j ∈ I, S.x j)+h*(if k ∈ I then z else 0) := by
    simp [stepPoint,Finset.sum_add_distrib,Pi.single_apply,mul_ite]
  have l : S.rowBase G I k z v t = S.rowMean G t k z v + S.rowBonus I t S.b k z v := by
    unfold rowBase selectedBase donorBase rowMean rowBonus
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    have e : (∑ i, v i*(4*(-log t)*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0))) =
        ∑ i, 4*(-log t)*(v i*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    by_cases j : k ∈ I <;> simp only [j,ite_true,ite_false] <;> ring
  have bp := mul_le_mul_of_nonneg_left b (neg_nonneg.mpr (log_nonpos tp.le tu))
  have m : (∑ i, v i*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0)) =
      ∑ i ∈ s, v i*(S.w i*capGate (S.B i) (S.b i) t) := by
    simp only [s,Finset.sum_filter,mul_ite,mul_zero]
  rw [l]
  unfold frozenSlice actual rowBonus
  simp only [zero_mul,add_zero,show stepPoint S.x k 0 = S.x by simp [stepPoint],a]
  rw [m]
  unfold s at bp ⊢
  linarith only [bp,S.meanPlane g tp k z h v q p]

end SpatialBarrier.Frame.ScaleData

end

/-! ### FreeSlicePath -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {L D H M x : ℝ} {G : (Fin n → ℝ) → ℝ}
    {X : ℝ → Fin n → ℝ} {b w v : ℝ → ι → ℝ} {a z : ℝ → ℝ}

noncomputable def freeSlice (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (a : ℝ) (X : Fin n → ℝ) (b w : ι → ℝ) (k : Fin n) (z : ℝ) (v : ι → ℝ) :=
  deriv (fun h => S.freeValue G I a (stepPoint X k (h*z)) (fun i => b i+h*v i) w) 0

theorem freeSlicePath (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < a x) (small : a x < 1) (k : Fin n)
    (ca : ContinuousAt a x) (cx : ContinuousAt X x)
    (cb : ContinuousAt b x) (cw : ContinuousAt w x)
    (cz : ContinuousAt z x) (cv : ContinuousAt v x)
    (xp : X x ∈ positiveCone (Fin n)) (bp : ∀ i, 0 < b x i)
    (wp : ∀ᶠ u in 𝓝 x, ∀ i, 0 ≤ w u i) :
    ContinuousAt (fun u => S.freeSlice G I (a u) (X u) (b u) (w u) k (z u) (v u)) x := by
  let Y := fun u h => stepPoint (X u) k (h*z u)
  let d := fun u h i => b u i+h*v u i
  let F := fun u h => S.freeValue G I (a u) (Y u h) (d u h) (w u)
  have cy (h) : ContinuousAt (fun u => Y u h) x :=
    cx.add ((continuousAt_const.mul cz).smul continuousAt_const)
  have cd (h) : ContinuousAt (fun u => d u h) x :=
    cb.add ((continuousAt_const (y := h)).smul cv)
  have pos (f : Fin n → ℝ) (q : ι → ℝ) (m : ι → ℝ) (t : ℝ)
      (fp : f ∈ positiveCone (Fin n)) (qp : ∀ i, 0 < q i) (mp : ∀ i, 0 ≤ m i)
      (tp : 0 < t) (y : ℝ) (r : ι → ℝ) :
      HasDerivAt (fun h => S.freeValue G I t (stepPoint f k (h*y)) (fun i => q i+h*r i) m)
        (S.freeSlice G I t f q m k y r) 0 := by
    let A : ScaleData n ι := {S with x := f,b := q,w := m,pos := fp,bp := fun i => (qp i).le,wp := mp}
    exact (A.frozenBase g tp I k y r fun i e => ((qp i).ne' e).elim).differentiableAt.hasDerivAt
  have he (h) (py : Y x h ∈ positiveCone (Fin n)) (pd : ∀ i, 0 < d x h i) :
      ∀ᶠ u in 𝓝 x, Y u h ∈ positiveCone (Fin n) ∧ ∀ i, 0 < d u h i := by
    apply Eventually.and
    · exact eventually_all.mpr fun j =>
        ((continuous_apply j).continuousAt.comp (cy h)).eventually (lt_mem_nhds (py j))
    exact eventually_all.mpr fun i =>
      ((continuous_apply i).continuousAt.comp (cd h)).eventually (lt_mem_nhds (pd i))
  have o := he 0 (by simp [Y,stepPoint];exact xp) (by simpa [d] using! bp)
  apply slopeBySupport (F := F) (f := F x) (C := 0)
    (pos _ _ _ _ xp bp wp.self_of_nhds p (z x) (v x))
  · exact Eventually.of_forall fun h =>
      (S.freeValuePath I g p ca (cy h) (cd h) cw).tendsto
  have j : ∀ᶠ h in 𝓝 (0:ℝ), Y x h ∈ positiveCone (Fin n) := by
    have c : Continuous (Y x) := by unfold Y stepPoint;fun_prop
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).comp c).continuousAt.eventually
      (lt_mem_nhds (show 0 < Y x 0 i by simpa [Y,stepPoint] using! xp i))
  have l : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, 0 < d x h i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun h => d x h i) := by unfold d;fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (show 0 < d x 0 i by simpa [d] using! bp i))
  filter_upwards [j,l] with h jh lh
  filter_upwards [o,wp,he h jh lh,ca.eventually (lt_mem_nhds p),ca.eventually (gt_mem_nhds small)]
    with u ou wu hu pu su
  have xu : X u ∈ positiveCone (Fin n) := by simpa [Y,stepPoint] using! ou.1
  have bu : ∀ i, 0 < b u i := by simpa [d] using! ou.2
  let A : ScaleData n ι := {S with x := X u,b := b u,w := w u,pos := xu, bp := fun i => (bu i).le,wp := wu}
  have r := A.frozenBase g pu I k (z u) (v u) fun i e => ((bu i).ne' e).elim
  change A.frozenSlice G I (a u) k (z u) (v u) h-A.frozenSlice G I (a u) k (z u) (v u) 0 ≤
    deriv (A.frozenSlice G I (a u) k (z u) (v u)) 0*h+0*h^2
  rw [r.deriv,zero_mul,add_zero,mul_comm]
  exact A.frozenPlane I g pu (le_of_lt su) k _ h _ hu.1 (fun i => (hu.2 i).le)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PriceScalePath -/

section

open MeasureTheory Real Filter Topology Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {L D H M x : ℝ} {G : (Fin n → ℝ) → ℝ}
    {X : ℝ → Fin n → ℝ} {b w : ℝ → ι → ℝ} {a : ℝ → ℝ}

theorem priceScalePath (g : ValidPrice G L D H M) (p : 0 < a x)
    (ca : ContinuousAt a x) (cx : ContinuousAt X x)
    (cb : ContinuousAt b x) (cw : ContinuousAt w x) :
    ContinuousAt (fun u => deriv (fun t => S.freePrice G t (X u) (b u) (w u)) (a u)) x := by
  let F := fun u t => S.freePrice G t (X u) (b u) (w u)
  have l : ∀ᶠ z in 𝓝 (x,a x), a x/2 < z.2 :=
    continuousAt_snd.eventually (lt_mem_nhds (half_lt_self p))
  have h (u t) (q : 0 < t) : DifferentiableAt ℝ (F u) t ∧
      DifferentiableAt ℝ (deriv (F u)) t ∧ |deriv (deriv (F u)) t| ≤ 420*M/t^2 := by
    let f := fun v => S.freeAverage G v (X u) (b u) (w u)
    have c : ContinuousOn f (Ioi 0) := fun v hv =>
      (S.freeAveragePath (a := id) (X := fun _ => X u) (b := fun _ => b u) (w := fun _ => w u)
        g (show 0 < v from hv) continuousAt_id continuousAt_const continuousAt_const
        continuousAt_const).continuousWithinAt
    have i : F u =ᶠ[𝓝 t] boxMean (boxMean f) :=
      (lt_mem_nhds q).mono fun _ hv => doubleIntegral c hv
    have j := doubleEstimate c q (b := 0) (M := M) (by
      intro r _
      rw [sub_zero,← norm_eq_abs]
      unfold f freeAverage
      rw [← mul_one M,← show (countsLaw (S.rateAt r (w u))).real univ = 1 from probReal_univ]
      apply norm_integral_le_of_norm_le_const
      exact Eventually.of_forall fun _ => (norm_of_nonneg (g.bound _).1).trans_le (g.bound _).2)
    exact ⟨(boxDerivative (boxContinuous c) q).differentiableAt.congr_of_eventuallyEq i,j.1,j.2.2⟩
  refine slopeAlong (F := F) (C := 420*M/(a x/2)^2) ca ?_ ?_ ?_
  · filter_upwards [(continuousAt_const.add continuousAt_id :
      ContinuousAt (fun v => a x+v) 0).eventually (lt_mem_nhds (by simpa using! p : 0 < a x+0))]
      with v hv
    exact S.freePricePath (a := fun u => a u+v) g hv (ca.add continuousAt_const) cx cb cw
  · filter_upwards [l] with z hz
    exact ⟨(h z.1 _ ((half_pos p).trans hz)).1,(h z.1 _ ((half_pos p).trans hz)).2.1⟩
  filter_upwards [l] with z hz
  have m := (g.bound (X x)).1.trans (g.bound _).2
  exact (h z.1 _ ((half_pos p).trans hz)).2.2.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (half_pos p).le hz.le 2))

end SpatialBarrier.Frame.ScaleData

end

/-! ### CapScalePath -/

section

open Real MeasureTheory Topology Filter
namespace SpatialBarrier.Frame

theorem capScalePath {a b : ℝ → ℝ} {x B : ℝ} (big : 0 < B) (p : 0 < a x)
    (ca : ContinuousAt a x) (cb : ContinuousAt b x) (bp : 0 < b x) :
    ContinuousAt (fun u => deriv (capAverage doubleLaw B (b u)) (a u)) x := by
  have h : ∀ᶠ z in 𝓝 (x,a x), 0 < b z.1 ∧ 0 < z.2 :=
    ((cb.comp continuousAt_fst).eventually (lt_mem_nhds bp)).and
      (continuousAt_snd.eventually (lt_mem_nhds p))
  refine slopeAlong (F := fun u => capAverage doubleLaw B (b u)) (C := 1680*B) ca ?_ ?_ ?_
  · filter_upwards [(continuousAt_const.add continuousAt_id :
      ContinuousAt (fun v => a x+v) 0).eventually (lt_mem_nhds (by simpa using! p : 0 < a x+0))]
      with v hv
    exact capPath (a := fun u => a u+v) big hv (ca.add continuousAt_const) cb
  · filter_upwards [h] with z hz
    exact ⟨(capAverageDeriv doubleSupport hz.2 big).1,(capSecond hz.2 hz.1.le big.le).1⟩
  filter_upwards [h] with z hz
  exact (capSecond hz.2 hz.1.le big.le).2

end SpatialBarrier.Frame

end

/-! ### FreeScalePath -/

section

open Real Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {L D H M x : ℝ} {G : (Fin n → ℝ) → ℝ}
    {X : ℝ → Fin n → ℝ} {b w : ℝ → ι → ℝ} {a : ℝ → ℝ}

theorem freeScalePath (I : Finset (Fin n)) (g : ValidPrice G L D H M) (p : 0 < a x)
    (ca : ContinuousAt a x) (cx : ContinuousAt X x)
    (cb : ContinuousAt b x) (cw : ContinuousAt w x) (bp : ∀ i, 0 < b x i)
    (xp : ∀ᶠ u in 𝓝 x, X u ∈ positiveCone (Fin n)) (wp : ∀ᶠ u in 𝓝 x, ∀ i, 0 ≤ w u i) :
    ContinuousAt (fun u => deriv (fun t => S.freeValue G I t (X u) (b u) (w u)) (a u)) x := by
  let s := Finset.univ.filter (fun i => S.slot i ∈ I)
  let f := fun u t => (∑ k ∈ I, X u k)+∑ i ∈ s, w u i*capAverage doubleLaw (S.B i) (b u i) t
  let j := fun u => ∑ i ∈ s, w u i*deriv (capAverage doubleLaw (S.B i) (b u i)) (a u)
  have big (i) := (S.kp i).trans_lt (S.big i)
  have cf : ContinuousAt (fun u => f u (a u)) x := by
    apply ContinuousAt.add
    · exact tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.comp cx
    exact tendsto_finsetSum _ fun i _ => ((continuous_apply i).continuousAt.comp cw).mul
      (capPath (big i) p ca ((continuous_apply i).continuousAt.comp cb))
  have cj : ContinuousAt j x :=
    tendsto_finsetSum _ fun i _ => ((continuous_apply i).continuousAt.comp cw).mul
      (capScalePath (big i) p ca ((continuous_apply i).continuousAt.comp cb) (bp i))
  have cl : ContinuousAt (fun u => 4*(-(1/a u))) x :=
    continuousAt_const.mul (continuousAt_const.div ca p.ne').neg
  have cm : ContinuousAt (fun u => 4*(-log (a u))) x := continuousAt_const.mul (ca.log p.ne').neg
  apply ((S.priceScalePath g p ca cx cb cw).add ((cl.mul cf).add (cm.mul cj))).congr
  have bo : ∀ᶠ u in 𝓝 x, ∀ i, 0 < b u i := eventually_all.mpr fun i =>
    ((continuous_apply i).continuousAt.comp cb).eventually (lt_mem_nhds (bp i))
  filter_upwards [xp,wp,bo,ca.eventually (lt_mem_nhds p)] with u xu wu bu pu
  change 0 < a u at pu
  let A : ScaleData n ι := {S with x := X u,b := b u,w := w u,pos := xu,bp := fun i => (bu i).le,wp := wu}
  have h : HasDerivAt (f u) (j u) (a u) :=
    (HasDerivAt.fun_sum (u := s) fun i _ => (capAverageDeriv (b := b u i) doubleSupport pu
      (big i)).1.hasDerivAt.const_mul (w u i)).const_add _
  have l : HasDerivAt (fun t => 4*(-log t)) (4*(-(1/a u))) (a u) :=
    ((hasDerivAt_id' _).log pu.ne').neg.const_mul _
  exact ((A.externalFirst pu I g.ray g.bound).1.hasDerivAt.add (l.mul h)).deriv.symm

end SpatialBarrier.Frame.ScaleData

end

/-! ### ScaleIncrement -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D H M y : ℝ} {G : (Fin n → ℝ) → ℝ} {T : ℝ → ℝ} {w : ℝ → ι → ℝ}

theorem scaleIncrement (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < t) (e : T 0 = t) (dt : HasDerivAt T y 0)
    (bp : ∀ i, 0 < S.b i) (cw : ContinuousAt w 0)
    (base : w 0 = S.w) (wp : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, 0 ≤ w u i) :
    HasDerivAt (fun h => S.freeValue G I (T h) S.x S.b (w h) -
        S.freeValue G I t S.x S.b (w h))
      (y*deriv (fun z => S.actual G I z S.x S.b) t) 0 := by
  let f := Function.update (slope T 0) 0 y
  have cf : ContinuousAt f 0 := continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp dt)
  let F := fun h r => S.freeValue G I (t+r*f h) S.x S.b (w h)
  let P := fun h r => f h*deriv (fun z => S.freeValue G I z S.x S.b (w h)) (t+r*f h)
  have h0 : ∀ᶠ h in 𝓝 (0:ℝ), 0 < t+h*f h :=
    (continuousAt_const.add (continuousAt_id.mul cf)).eventually
      (lt_mem_nhds (show 0 < t+0*f 0 by simpa using! p))
  have l : ∀ᶠ h in 𝓝 (0:ℝ), ∀ r ∈ uIcc 0 h, HasDerivAt (F h) (P h r) r := by
    filter_upwards [wp,h0] with h wh ph
    intro r hr
    have j : 0 < t+r*f h := by
      rcases mem_uIcc.mp hr with m|m
      · rcases le_total 0 (f h) with d|d
        · exact add_pos_of_pos_of_nonneg p (mul_nonneg m.1 d)
        exact ph.trans_le (by exact add_le_add le_rfl (mul_le_mul_of_nonpos_right m.2 d))
      rcases le_total 0 (f h) with d|d
      · exact ph.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right m.1 d))
      exact add_pos_of_pos_of_nonneg p (mul_nonneg_of_nonpos_of_nonpos m.2 d)
    let A : ScaleData n ι := {S with w := w h,wp := wh}
    have q : HasDerivAt (fun u => t+u*f h) (f h) r := by
      simpa using! ((hasDerivAt_id' r).mul_const (f h)).const_add t
    unfold P
    rw [mul_comm]
    exact (A.externalFirst j I g.ray g.bound).2.hasDerivAt.comp r q
  have c (r : ℝ → ℝ) (cr : ContinuousAt r 0) (er : r 0 = 0) :
      ContinuousAt (fun h => P h (r h)) 0 := by
    have ca : ContinuousAt (fun h => t+r h*f h) 0 := continuousAt_const.add (cr.mul cf)
    exact cf.mul (S.freeScalePath (X := fun _ => S.x) (b := fun _ => S.b)
      (a := fun h => t+r h*f h) I g (by simpa [er] using! p) ca continuousAt_const
      continuousAt_const cw bp (Eventually.of_forall fun _ => S.pos) wp)
  have m := movingIncrement l c
  have eq (h : ℝ) : t+h*f h = T h := by
    by_cases a : h = 0
    · simp [a,e]
    rw [show f h = slope T 0 h from Function.update_of_ne a _ _,slope_def_field,sub_zero,
      mul_div_cancel₀ _ a,e]
    ring
  have pe : P 0 0 = y*deriv (fun z => S.actual G I z S.x S.b) t := by
    unfold P
    rw [zero_mul,add_zero,base,show f 0 = y by simp [f]]
    rfl
  rw [pe] at m
  simpa only [F,eq,zero_mul,add_zero,e] using! m

end SpatialBarrier.Frame.ScaleData

end

/-! ### SpatialIncrement -/

section

open Real Filter Topology Set
namespace SpatialBarrier

theorem alongShortInterval {P : ℝ × ℝ → Prop} (p : ∀ᶠ q in 𝓝 ((0:ℝ),(0:ℝ)), P q) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ r ∈ uIcc 0 h, P (h,r) := by
  rw [nhds_prod_eq] at p
  obtain ⟨s,hs,t,ht,j⟩ := mem_prod_iff.mp p
  obtain ⟨ε,ep,u⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [hs,Metric.ball_mem_nhds (0:ℝ) ep] with h hh he
  exact fun r hr => j (show (h,r) ∈ s ×ˢ t from ⟨hh,u
    ((convex_ball (0:ℝ) ε).ordConnected.uIcc_subset (Metric.mem_ball_self ep) he hr)⟩)

namespace Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t L D H M y : ℝ} {G : (Fin n → ℝ) → ℝ} {Y T : ℝ → ℝ} {w : ℝ → ι → ℝ}

theorem spatialIncrement (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < t) (tu : t < 1) (e : T 0 = t) (ct : ContinuousAt T 0)
    (k : Fin n) (dy : HasDerivAt Y y 0) (v : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (cw : ContinuousAt w 0)
    (base : w 0 = S.w) (wp : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, 0 ≤ w u i) :
    HasDerivAt (fun h => S.freeValue G I (T h) (stepPoint S.x k (Y h-Y 0))
        (fun i => S.b i+h*v i) (w h)-S.freeValue G I (T h) S.x S.b (w h))
      (S.atSlice G I t k y v S.x S.b) 0 := by
  let f := Function.update (slope Y 0) 0 y
  have cf : ContinuousAt f 0 := continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp dy)
  let X := fun h r => stepPoint S.x k (r*f h)
  let b := fun r i => S.b i+r*v i
  let F := fun h r => S.freeValue G I (T h) (X h r) (b r) (w h)
  let P := fun h r => S.freeSlice G I (T h) (X h r) (b r) (w h) k (f h) v
  have cx : ContinuousAt (fun u : ℝ × ℝ => X u.1 u.2) (0,0) := by
    have i : ContinuousAt f (Prod.fst ((0:ℝ),(0:ℝ))) := cf
    have j : ContinuousAt (fun u : ℝ × ℝ => f u.1) (0,0) := i.comp continuousAt_fst
    exact continuousAt_const.add ((continuousAt_snd.mul j).smul continuousAt_const)
  have cb : Continuous b := by unfold b;fun_prop
  have q : ∀ᶠ h in 𝓝 (0:ℝ), ∀ r ∈ uIcc 0 h, X h r ∈ positiveCone (Fin n) ∧ ∀ i, 0 < b r i := by
    apply alongShortInterval (P := fun u => X u.1 u.2 ∈ positiveCone (Fin n) ∧ ∀ i, 0 < b u.2 i)
    apply Eventually.and
    · refine eventually_all.mpr fun i => ?_
      exact ((continuous_apply i).continuousAt.comp cx).eventually (lt_mem_nhds
        (show 0 < X 0 0 i by simpa [X,stepPoint] using! S.pos i))
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).comp (cb.comp continuous_snd)).continuousAt.eventually
      (lt_mem_nhds (show 0 < b 0 i by simpa [b] using! bp i))
  have l : ∀ᶠ h in 𝓝 (0:ℝ), ∀ r ∈ uIcc 0 h, HasDerivAt (F h) (P h r) r := by
    filter_upwards [wp,q,ct.eventually (lt_mem_nhds (show 0 < T 0 by rwa [e]))] with h wh qh ph
    intro r hr
    have j := qh r hr
    let A : ScaleData n ι := {S with w := w h,x := X h r,b := b r,wp := wh,pos := j.1,bp := fun i => (j.2 i).le}
    have a := (A.frozenBase g ph I k (f h) v fun i u => ((j.2 i).ne' u).elim).differentiableAt.hasDerivAt
    have eq : A.frozenSlice G I (T h) k (f h) v = fun z => F h (r+z) := by
      funext z
      have ex : stepPoint (X h r) k (z*f h) = X h (r+z) := by
        simp only [X,stepPoint,add_mul,add_smul,add_assoc]
      have eb : (fun i => b r i+z*v i) = b (r+z) := by funext i;unfold b;ring
      change S.freeValue G I (T h) (stepPoint (X h r) k (z*f h)) (fun i => b r i+z*v i) (w h) = _
      rw [ex,eb]
    change HasDerivAt (F h) (deriv (A.frozenSlice G I (T h) k (f h) v) 0) r
    rw [eq]
    rw [eq] at a
    exact unshift a.differentiableAt
  have c (r : ℝ → ℝ) (cr : ContinuousAt r 0) (er : r 0 = 0) :
      ContinuousAt (fun h => P h (r h)) 0 := by
    have j : ContinuousAt (fun h => X h (r h)) 0 :=
      continuousAt_const.add ((cr.mul cf).smul continuousAt_const)
    exact S.freeSlicePath (X := fun h => X h (r h)) (b := fun h => b (r h)) (v := fun _ => v)
      I g (by rwa [e]) (by rwa [e]) k ct j (cb.continuousAt.comp cr) cw cf continuousAt_const
      (by simpa [X,er,stepPoint] using! S.pos) (by simpa [er,b] using! bp) wp
  have m := movingIncrement l c
  have eq (h) : h*f h = Y h-Y 0 := by
    by_cases a : h = 0
    · simp [a]
    rw [show f h = slope Y 0 h from Function.update_of_ne a _ _,slope_def_field,sub_zero,
      mul_div_cancel₀ _ a]
  have pe : P 0 0 = S.atSlice G I t k y v S.x S.b := by
    simp only [P,e,base,X,b,zero_mul,add_zero,show stepPoint S.x k 0 = S.x by simp [stepPoint],
      show f 0 = y by simp [f]]
    rfl
  rw [pe] at m
  simpa only [F,X,b,eq,zero_mul,add_zero,show stepPoint S.x k 0 = S.x by simp [stepPoint]] using! m

end Frame.ScaleData
end SpatialBarrier

end

/-! ### WeightLine -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V L D H M x : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem weightLine (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V)
    (k : Fin n) (w d : ι → ℝ) (pos : ∀ i, 0 < w i+x*d i)
    (bd : ∀ i, |d i| ≤ V) (out : ∀ i, S.slot i ≠ k → d i = 0) :
    DifferentiableAt ℝ (fun u => S.weightValue G I t (fun i => w i+u*d i)) x ∧
    DifferentiableAt ℝ (deriv (fun u => S.weightValue G I t (fun i => w i+u*d i))) x ∧
    |deriv (deriv (fun u => S.weightValue G I t (fun i => w i+u*d i))) x| ≤
      S.residentRate V L D*t^2*(-log t) := by
  let W := fun u i => w i+u*d i
  have h : ∀ᶠ u in 𝓝 x, ∀ i, 0 < W u i := by
    refine eventually_all.mpr fun i => ?_
    exact (show Continuous (fun u => W u i) by unfold W;fun_prop).continuousAt.eventually
      (lt_mem_nhds (pos i))
  have j (u i) : HasDerivAt (fun y => W y i) (d i) u := by
    simpa [W] using! ((hasDerivAt_id' u).mul_const (d i)).const_add (w i)
  have b := S.weightSlopeDrift (w := W) (d := fun _ => d) (e := fun _ => d)
    (x := x) I g tp tu late vp k (h.mono fun u hu i =>
      ⟨hu i,j u i,continuousAt_const,differentiableAt_const _,bd i,bd i,
        by simpa using! vp,fun e => ⟨out i e,out i e⟩⟩)
  have l : ∀ᶠ u in 𝓝 x, HasDerivAt (fun y => S.weightValue G I t (W y))
      (S.weightSlope G I t (W u) d) u :=
    h.eventually_nhds.mono fun u hu => (S.weightValueSlope (w := W) (d := fun _ => d) I g tp tu
      late vp (hu.mono fun v hv i => ⟨(hv i).le,j v i,continuousAt_const,bd i⟩)).1
  have e : deriv (fun y => S.weightValue G I t (W y)) =ᶠ[𝓝 x] fun u => S.weightSlope G I t (W u) d :=
    l.mono fun _ hu => hu.deriv
  exact ⟨l.self_of_nhds.differentiableAt,b.1.congr_of_eventuallyEq e,(congrArg abs e.deriv_eq).trans_le b.2⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### FreeDriftPath -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {L D H M x V : ℝ} {G : (Fin n → ℝ) → ℝ}
    {X : ℝ → Fin n → ℝ} {b w d : ℝ → ι → ℝ} {a : ℝ → ℝ}

noncomputable def freeDrift (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (a : ℝ) (X : Fin n → ℝ) (b w d : ι → ℝ) :=
  deriv (fun h => S.freeValue G I a X b (fun i => w i+h*d i)) 0

theorem freeDriftPath (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < a x) (small : 2*a x < 1) (late : 1 < -log (a x)) (vp : 0 ≤ V)
    (k : Fin n) (ca : ContinuousAt a x) (cx : ContinuousAt X x)
    (cb : ContinuousAt b x) (cw : ContinuousAt w x) (cd : ContinuousAt d x)
    (xp : ∀ᶠ u in 𝓝 x, X u ∈ positiveCone (Fin n)) (bp : ∀ᶠ u in 𝓝 x, ∀ i, 0 ≤ b u i)
    (wp : ∀ i, 0 < w x i) (dv : ∀ᶠ u in 𝓝 x, ∀ i, |d u i| ≤ V)
    (out : ∀ᶠ u in 𝓝 x, ∀ i, S.slot i ≠ k → d u i = 0) :
    ContinuousAt (fun u => S.freeDrift G I (a u) (X u) (b u) (w u) (d u)) x := by
  let F := fun u h => S.freeValue G I (a u) (X u) (b u) (fun i => w u i+h*d u i)
  let K := fun u => S.residentRate V L D*(a u)^2*(-log (a u))
  have c : ContinuousAt K x := (continuousAt_const.mul (ca.pow 2)).mul (ca.log p.ne').neg
  have j : ∀ᶠ z in 𝓝 (x,(0:ℝ)), ∀ i, 0 < w z.1 i+z.2*d z.1 i := by
    refine eventually_all.mpr fun i => ?_
    have m : ContinuousAt (fun z : ℝ × ℝ => w z.1) (x,0) := cw.comp continuousAt_fst
    have n' : ContinuousAt (fun z : ℝ × ℝ => d z.1) (x,0) := cd.comp continuousAt_fst
    have l : ContinuousAt (fun z : ℝ × ℝ => w z.1 i+z.2*d z.1 i) (x,0) :=
      ((continuous_apply i).continuousAt.comp m).add
        (continuousAt_snd.mul ((continuous_apply i).continuousAt.comp n'))
    exact l.eventually (lt_mem_nhds (show 0 < w x i+0*d x i by simpa using! wp i))
  rw [nhds_prod_eq] at j
  obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp j
  obtain ⟨ε,ep,e⟩ := Metric.mem_nhds_iff.mp ht
  refine slopeBySecond (F := F) (C := K x+1) ep ?_ ?_
  · exact Eventually.of_forall fun h => S.freeValuePath I g p ca cx cb
      (cw.add ((continuousAt_const (y := h)).smul cd))
  filter_upwards [hs,xp,bp,dv,out,ca.eventually (lt_mem_nhds p),
    (continuousAt_const.mul ca).eventually (gt_mem_nhds small),
    (ca.log p.ne').neg.eventually (lt_mem_nhds late),
    c.eventually (gt_mem_nhds (lt_add_one (K x)))] with u us xu bu du ou pu su lu ku
  intro r hr
  let T : ScaleData n ι := {S with x := X u,b := b u,pos := xu,bp := bu}
  have eq : F u = fun v => T.weightValue G I (a u) (fun i => w u i+v*d u i) := by
    funext v
    unfold F freeValue weightValue bonusMove bonusCredit
    simp only [mul_add,Finset.mul_sum,← add_assoc]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    ring
  rw [eq]
  have m := T.weightLine (x := r) I g pu (le_of_lt su) (le_of_lt lu) vp k (w u) (d u)
    (h (show (u,r) ∈ s ×ˢ t from ⟨us,e hr⟩)) du ou
  exact ⟨m.1,m.2.1,m.2.2.trans (le_of_lt ku)⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### PathDerivative -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V L D H M y : ℝ} {G : (Fin n → ℝ) → ℝ} {Y T : ℝ → ℝ} {w d : ℝ → ι → ℝ}

noncomputable def pathSlope (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) (y : ℝ) (v d : ι → ℝ) :=
  S.scalePart G I k y v S.x S.b t + S.weightSlope G I t S.w d

theorem pathDerivative (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V)
    (e : T 0 = t) (dt : HasDerivAt T y 0)
    (k : Fin n) (dy : HasDerivAt Y y 0) (v : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (base : w 0 = S.w)
    (hw : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, 0 ≤ w u i ∧ HasDerivAt (fun z => w z i) (d u i) u ∧
      ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V) :
    HasDerivAt (fun h => S.freeValue G I (T h) (stepPoint S.x k (Y h-Y 0))
        (fun i => S.b i+h*v i) (w h)) (S.pathSlope G I t k y v (d 0)) 0 := by
  have wp := hw.mono fun _ h i => (h i).1
  have cw : ContinuousAt w 0 := tendsto_pi_nhds.mpr fun i => (hw.self_of_nhds i).2.1.continuousAt
  have j := S.spatialIncrement I g tp (by linarith) e dt.continuousAt k dy v bp cw base wp
  have a := S.scaleIncrement I g tp e dt bp cw base wp
  have b := (S.weightValueSlope I g tp tu late vp hw).1
  rw [base] at b
  have l := (j.add a).add b
  have eq (u : ι → ℝ) : S.weightValue G I t u = S.freeValue G I t S.x S.b u := by
    unfold freeValue weightValue bonusMove bonusCredit
    simp only [mul_add,Finset.mul_sum,← add_assoc]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    ring
  apply l.congr_of_eventuallyEq
  exact Eventually.of_forall fun h => by simp only [Pi.add_apply,eq];ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### FreePart -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V L D H M y : ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def freePart (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (X : Fin n → ℝ) (b w : ι → ℝ) (k : Fin n) (y : ℝ) (v : ι → ℝ) :=
  S.freeSlice G I t X b w k y v + y*deriv (fun r => S.freeValue G I r X b w) t

theorem freePartEq (I : Finset (Fin n)) (g : ValidPrice G L D H M) (tp : 0 < t)
    (k : Fin n) (z : ℝ) (v w : ι → ℝ) (bp : ∀ i, 0 < S.b i) (wp : ∀ i, 0 ≤ w i) :
    S.freePart G I t S.x S.b w k z v = S.livePart G I t k z v w := by
  let A : ScaleData n ι := {S with w := w,wp := wp}
  exact (A.livePartEq I g tp k z v bp).symm

omit [DecidableEq ι] in
theorem freeWeightEq (I : Finset (Fin n)) (G : (Fin n → ℝ) → ℝ) (t : ℝ) (w : ι → ℝ) :
    S.freeValue G I t S.x S.b w = S.weightValue G I t w := by
  symm
  unfold freeValue weightValue bonusMove bonusCredit
  simp only [mul_add,Finset.mul_sum,← add_assoc]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  ring

omit [DecidableEq ι] in
theorem freeDriftEq (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V)
    (w d : ι → ℝ) (wp : ∀ i, 0 < w i) (bd : ∀ i, |d i| ≤ V) :
    HasDerivAt (fun u => S.freeValue G I t S.x S.b (fun i => w i+u*d i))
      (S.weightSlope G I t w d) 0 ∧
    S.freeDrift G I t S.x S.b w d = S.weightSlope G I t w d := by
  let W := fun u i => w i+u*d i
  have h : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, 0 < W u i := by
    refine eventually_all.mpr fun i => ?_
    exact (show Continuous (fun u => W u i) by unfold W;fun_prop).continuousAt.eventually
      (lt_mem_nhds (show 0 < W 0 i by simpa [W] using! wp i))
  have j (u i) : HasDerivAt (fun y => W y i) (d i) u := by
    simpa [W] using! ((hasDerivAt_id' u).mul_const (d i)).const_add (w i)
  have m := (S.weightValueSlope (w := W) (d := fun _ => d) I g tp tu late vp
    (h.mono fun v hv i => ⟨(hv i).le,j v i,continuousAt_const,bd i⟩)).1
  rw [show W 0 = w by funext; simp [W]] at m
  simp only [freeDrift,S.freeWeightEq]
  exact ⟨m,m.deriv⟩

theorem chordDerivative (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : t < 1) (k : Fin n) (y : ℝ) (v w : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (wp : ∀ i, 0 ≤ w i) :
    HasDerivAt (fun h => S.freeValue G I (t+h*y) (stepPoint S.x k (h*y))
        (fun i => S.b i+h*v i) w) (S.freePart G I t S.x S.b w k y v) 0 := by
  let A : ScaleData n ι := {S with w := w,wp := wp}
  have dy : HasDerivAt (fun h => h*y) y (0:ℝ) := by simpa using! (hasDerivAt_id' (0:ℝ)).mul_const y
  have dt := dy.const_add t
  have j := A.spatialIncrement (w := fun _ => w) I g tp tu (by simp) dt.continuousAt k dy v
    bp continuousAt_const rfl (Eventually.of_forall fun _ => wp)
  have a := (A.externalFirst tp I g.ray g.bound).2.hasDerivAt.comp_of_eq 0 dt (by simp)
  have r := j.add a
  rw [mul_comm (deriv _ t) y] at r
  apply r.congr_of_eventuallyEq
  filter_upwards with h
  simp only [Pi.add_apply,Function.comp_apply,zero_mul,sub_zero]
  exact (sub_add_cancel _ _).symm

end SpatialBarrier.Frame.ScaleData

end

/-! ### FreePartBound -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V B L D H M u r y : ℝ} {G : (Fin n → ℝ) → ℝ} {w d : ℝ → ι → ℝ}

def WeightArc (k : Fin n) (V : ℝ) (w d : ℝ → ι → ℝ) (u : ℝ) :=
  ∀ i, 0 ≤ w u i ∧ HasDerivAt (fun z => w z i) (d u i) u ∧
    ContinuousAt (fun z => d z i) u ∧ |d u i| ≤ V ∧ |w u i| ≤ V ∧ (S.slot i ≠ k → d u i = 0)

theorem freePartBound (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (vp : 0 ≤ V)
    (k : Fin n) (low : S.x k ≤ t) (v : ι → ℝ) (bp : ∀ i, 0 < S.b i)
    (bn : 0 ≤ B) (yy : y^2 ≤ B*S.x k) (vv : ∀ i, (v i)^2 ≤ B*S.b i)
    (out : ∀ i, S.slot i ≠ k → v i = 0)
    (hw : ∀ s ∈ uIcc r u, ∀ᶠ m in 𝓝 s, S.WeightArc k V w d m) :
    |S.freePart G I t S.x S.b (w u) k y v-S.freePart G I t S.x S.b (w r) k y v| ≤
      S.weightCost V L D B*t*(-log t)*|u-r| := by
  rw [S.freePartEq I g tp k y v _ bp (fun i => ((hw u right_mem_uIcc).self_of_nhds i).1),
    S.freePartEq I g tp k y v _ bp (fun i => ((hw r left_mem_uIcc).self_of_nhds i).1)]
  have m := S.partBound tp late (by linarith) k low vp bn g.lp g.dp yy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m (abs_nonneg _))
  rcases le_total r u with j|j
  · rw [uIcc_of_le j] at hw
    rw [abs_of_nonneg (sub_nonneg.mpr j)]
    exact S.partDrift I g tp tu late vp j k low y v bp bn vv out hw
  rw [uIcc_of_ge j] at hw
  rw [abs_sub_comm,abs_sub_comm u r,abs_of_nonneg (sub_nonneg.mpr j)]
  exact S.partDrift I g tp tu late vp j k low y v bp bn vv out hw

omit [Fintype ι] [DecidableEq ι] in
theorem affineArc [Finite ι] (k : Fin n) (a e : ι → ℝ) (pos : ∀ i, 0 < a i)
    (av : ∀ i, a i < V) (ev : ∀ i, |e i| ≤ V) (out : ∀ i, S.slot i ≠ k → e i = 0) :
    ∀ᶠ u in 𝓝 (0:ℝ), S.WeightArc k V (fun r i => a i+r*e i) (fun _ => e) u := by
  unfold WeightArc
  refine eventually_all.mpr fun i => ?_
  have c : Continuous (fun r : ℝ => a i+r*e i) := by fun_prop
  filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds
    (show 0 < a i+0*e i by simpa using! pos i)
    (show a i+0*e i < V by simpa using! av i))] with r hr
  change a i+r*e i ∈ Ioo (0:ℝ) V at hr
  refine ⟨hr.1.le,?_,continuousAt_const,ev i,(abs_of_pos hr.1).trans_le hr.2.le,out i⟩
  simpa using! ((hasDerivAt_id' r).mul_const (e i)).const_add (a i)

end SpatialBarrier.Frame.ScaleData

end

/-! ### ReversePart -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V B L D H M C h y : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem reversePart (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (vp : 0 ≤ V) (bn : 0 ≤ B) (k : Fin n) (v w d : ι → ℝ) (hp : 0 ≤ h)
    (wp : ∀ i, 0 < w i) (wv : ∀ i, w i < V) (dv : ∀ i, |d i| ≤ V)
    (out : ∀ i, S.slot i ≠ k → v i = 0) (fix : ∀ i, S.slot i ≠ k → d i = 0)
    (q : ∀ s ∈ Icc 0 h, stepPoint S.x k (s*y) ∈ positiveCone (Fin n))
    (b : ∀ s ∈ Icc 0 h, ∀ i, 0 < S.b i+s*v i)
    (j : ∀ s ∈ Icc 0 h, 0 < t+s*y ∧ 2*(t+s*y) ≤ 1 ∧ 1 ≤ -log (t+s*y) ∧
      stepPoint S.x k (s*y) k ≤ t+s*y ∧ y^2 ≤ B*stepPoint S.x k (s*y) k ∧
      (∀ i, (v i)^2 ≤ B*(S.b i+s*v i)) ∧ S.weightCost V L D B*(t+s*y)*(-log (t+s*y)) ≤ C) :
    |S.freeDrift G I (t+h*y) (stepPoint S.x k (h*y)) (fun i => S.b i+h*v i) w d -
      S.freeDrift G I t S.x S.b w d| ≤ C*h := by
  let X := fun s => stepPoint S.x k (s*y)
  let U := fun s i => S.b i+s*v i
  let T := fun s => t+s*y
  let W := fun r i => w i+r*d i
  let A := fun s (hs : s ∈ Icc 0 h) =>
    ({S with x := X s,b := U s,pos := q s hs,bp := fun i => (b s hs i).le} : ScaleData n ι)
  let F := fun s r => S.freeValue G I (T s) (X s) (U s) (W r)
  let P := fun s r => S.freePart G I (T s) (X s) (U s) (W r) k y v
  have l (s) (hs : s ∈ Icc 0 h) : DifferentiableAt ℝ (F s) 0 :=
    ((A s hs).freeDriftEq I g (j s hs).1 (j s hs).2.1 (j s hs).2.2.1 vp w d wp dv).1.differentiableAt
  have u := S.affineArc k w d wp wv dv fix
  have r : ∀ᶠ z in 𝓝 (0:ℝ), ∀ s ∈ Icc 0 h, HasDerivAt (fun r => F r z) (P s z) s := by
    filter_upwards [u] with z hz
    intro s hs
    have m := (A s hs).chordDerivative I g (j s hs).1
      (by linarith [(j s hs).2.1])
      k y v (W z) (b s hs) (fun i => (hz i).1)
    have a : HasDerivAt (fun r => F (s+r) z) (P s z) 0 := by
      apply m.congr_of_eventuallyEq
      refine Eventually.of_forall fun r => ?_
      have ex : stepPoint (X s) k (r*y) = X (s+r) := by
        simp only [X,stepPoint,add_mul,add_smul,add_assoc]
      have eb : (fun i => U s i+r*v i) = U (s+r) := by funext i; unfold U; ring
      unfold F
      change S.freeValue G I (T (s+r)) (X (s+r)) (U (s+r)) (W z) = S.freeValue G I (T s+r*y) (stepPoint (X s) k (r*y))
        (fun i => U s i+r*v i) (W z)
      rw [ex,eb,show T s+r*y=T (s+r) by unfold T; ring]
    have e := unshift (f := fun r => F r z) (x := s) a.differentiableAt
    rw [a.deriv] at e
    exact e
  have c : ∀ᶠ z in 𝓝 (0:ℝ), ∀ s ∈ Icc 0 h, |P s z-P s 0| ≤ C*|z-0| := by
    have hu : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuousAt_snd
    have hj := hu.eventually u.eventually_nhds
    filter_upwards [alongShortInterval (P := fun p => ∀ᶠ r in 𝓝 p.2,
      S.WeightArc k V W (fun _ => d) r) hj] with z hz
    intro s hs
    obtain ⟨p,a,e,f,m,n',cost⟩ := j s hs
    exact ((A s hs).freePartBound (r := 0) (u := z) (w := W) (d := fun _ => d)
      I g p a e vp k f v (b s hs) bn m n' out hz).trans
        (mul_le_mul_of_nonneg_right cost (abs_nonneg _))
  have m := swapBound hp (l _ (left_mem_Icc.mpr hp)) (l _ (right_mem_Icc.mpr hp)) r c
  simpa only [F,T,X,U,W,zero_mul,add_zero,sub_zero,show stepPoint S.x k 0 = S.x by simp [stepPoint],
    freeDrift] using m

end SpatialBarrier.Frame.ScaleData

end

/-! ### ShortSegment -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t V B L D C y : ℝ} {Y : ℝ → ℝ}

def Segment (t B C V L D : ℝ) (k : Fin n) (v : ι → ℝ) (h y : ℝ) :=
  ∀ s ∈ Icc 0 h, stepPoint S.x k (s*y) ∈ positiveCone (Fin n) ∧
    (∀ i, 0 < S.b i+s*v i) ∧ 0 < t+s*y ∧ 2*(t+s*y) ≤ 1 ∧ 1 ≤ -log (t+s*y) ∧
    stepPoint S.x k (s*y) k ≤ t+s*y ∧ y^2 ≤ B*stepPoint S.x k (s*y) k ∧
    (∀ i, (v i)^2 ≤ B*(S.b i+s*v i)) ∧ S.weightCost V L D B*(t+s*y)*(-log (t+s*y)) ≤ C

theorem shortSegment (p : 0 < t) (small : 2*t < 1) (late : 1 < -log t)
    (k : Fin n) (low : S.x k ≤ t) (v : ι → ℝ) (bp : ∀ i, 0 < S.b i)
    (yy : y^2 < B*S.x k) (vv : ∀ i, (v i)^2 < B*S.b i)
    (c : S.weightCost V L D B*t*(-log t) < C) (dy : HasDerivAt Y y 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ z, h*z = Y h-Y 0 ∧ S.Segment t B C V L D k v h z := by
  let f := Function.update (slope Y 0) 0 y
  have cf : ContinuousAt f 0 := continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp dy)
  let o : ℝ × ℝ := (0,0)
  let T := fun q : ℝ × ℝ => t+q.2*f q.1
  let X := fun q : ℝ × ℝ => stepPoint S.x k (q.2*f q.1)
  let b := fun (q : ℝ × ℝ) i => S.b i+q.2*v i
  have cf' : ContinuousAt (fun q : ℝ × ℝ => f q.1) o := by
    have j : ContinuousAt f (Prod.fst o) := cf
    exact j.comp continuousAt_fst
  have ct : ContinuousAt T o := continuousAt_const.add (continuousAt_snd.mul cf')
  have cx : ContinuousAt X o := continuousAt_const.add ((continuousAt_snd.mul cf').smul continuousAt_const)
  have cb (i) : ContinuousAt (fun q => b q i) o := by unfold b;fun_prop
  have et : T o = t := by simp [T,o]
  have ex : X o = S.x := by simp [X,o,stepPoint]
  have eb (i) : b o i = S.b i := by simp [b,o]
  have ep : 0 < T o := et.symm ▸ p
  have j : ∀ᶠ q in 𝓝 o, X q ∈ positiveCone (Fin n) ∧ (∀ i, 0 < b q i) ∧ 0 < T q ∧
      2*T q < 1 ∧ 1 < -log (T q) ∧ (f q.1)^2 < B*X q k ∧ (∀ i, (v i)^2 < B*b q i) ∧
      S.weightCost V L D B*T q*(-log (T q)) < C := by
    refine Eventually.and (eventually_all.mpr fun i => ((continuous_apply i).continuousAt.comp cx).eventually
      (lt_mem_nhds (show 0 < X o i by rw [ex];exact S.pos i))) ?_
    refine Eventually.and (eventually_all.mpr fun i => (cb i).eventually
      (lt_mem_nhds (show 0 < b o i by rw [eb];exact bp i))) ?_
    refine Eventually.and (ct.eventually (lt_mem_nhds ep)) ?_
    refine Eventually.and ((continuousAt_const.mul ct).eventually
      (gt_mem_nhds (show 2*T o < 1 by rwa [et]))) ?_
    refine Eventually.and ((ct.log ep.ne').neg.eventually
      (lt_mem_nhds (show 1 < -log (T o) by rwa [et]))) ?_
    refine Eventually.and ((cf'.pow 2).eventually_lt (continuousAt_const.mul
      ((continuous_apply k).continuousAt.comp cx)) (by simpa [ex,f,o,Function.comp_def,X,stepPoint] using! yy)) ?_
    refine Eventually.and (eventually_all.mpr fun i => (continuousAt_const.mul (cb i)).eventually
      (lt_mem_nhds (show (v i)^2 < B*b o i by rw [eb];exact vv i))) ?_
    exact ((continuousAt_const.mul ct).mul (ct.log ep.ne').neg).eventually
      (gt_mem_nhds (show S.weightCost V L D B*T o*(-log (T o)) < C by rwa [et]))
  have u := alongShortInterval j
  filter_upwards [u.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h uh hp
  change 0 < h at hp
  refine ⟨f h,?_,?_⟩
  · rw [show f h = slope Y 0 h from Function.update_of_ne hp.ne' _ _,slope_def_field,sub_zero,
      mul_div_cancel₀ _ hp.ne']
  intro s hs
  obtain ⟨a,l,r,m,n',i,o',q⟩ := uh s (by rwa [uIcc_of_le hp.le])
  exact ⟨a,l,r,m.le,n'.le,by rw [stepDiag]; exact add_le_add low le_rfl,i.le,fun j => (o' j).le,q.le⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### ReverseShort -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V B L D H M C y : ℝ} {G : (Fin n → ℝ) → ℝ} {Y : ℝ → ℝ} {w d : ℝ → ι → ℝ}

theorem reverseShort (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < t) (small : 2*t < 1) (late : 1 < -log t)
    (k : Fin n) (low : S.x k ≤ t) (v : ι → ℝ) (bp : ∀ i, 0 < S.b i)
    (vp : 0 ≤ V) (bn : 0 ≤ B) (yy : y^2 < B*S.x k) (vv : ∀ i, (v i)^2 < B*S.b i)
    (c : S.weightCost V L D B*t*(-log t) < C) (dy : HasDerivAt Y y 0)
    (out : ∀ i, S.slot i ≠ k → v i = 0)
    (hw : ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, 0 < w u i ∧ w u i < V ∧ |d u i| ≤ V ∧
      (S.slot i ≠ k → d u i = 0)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      |S.freeDrift G I (t+(Y h-Y 0)) (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) (w h) (d h) -
        S.weightSlope G I t (w h) (d h)| ≤ C*h := by
  filter_upwards [S.shortSegment p small late k low v bp yy vv c dy,
    hw.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h seg wh ph
  obtain ⟨z,e,l⟩ := seg
  have a (i) := (wh i).1
  have b (i) := (wh i).2.2.1
  have j := S.reversePart (y := z) I g vp bn k v (w h) (d h) (show 0 < h from ph).le a
    (fun i => (wh i).2.1) b out (fun i => (wh i).2.2.2)
    (fun s hs => (l s hs).1) (fun s hs => (l s hs).2.1) (fun s hs => (l s hs).2.2)
  rw [e,(S.freeDriftEq I g p small.le late.le vp (w h) (d h) a b).2] at j
  exact j

theorem forwardShort (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < t) (small : 2*t < 1) (late : 1 < -log t)
    (k : Fin n) (low : S.x k ≤ t) (v u : ι → ℝ) (bp : ∀ i, 0 < S.b i)
    (vp : 0 ≤ V) (bn : 0 ≤ B) (yy : y^2 < B*S.x k) (vv : ∀ i, (v i)^2 < B*S.b i)
    (c : S.weightCost V L D B*t*(-log t) < C) (dy : HasDerivAt Y y 0)
    (out : ∀ i, S.slot i ≠ k → u i = 0) (z : ℝ) (zz : z^2 < B*S.x k)
    (uu : ∀ i, (u i)^2 < B*S.b i)
    (hw : ∀ᶠ r in 𝓝 (0:ℝ), S.WeightArc k V w d r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      |S.freePart G I (t+(Y h-Y 0)) (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) (w h) k z u -
        S.freePart G I (t+(Y h-Y 0)) (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) (w 0) k z u| ≤ C*h := by
  have j : ∀ᶠ r in 𝓝 (0:ℝ), z^2 < B*(S.x k+(Y r-Y 0)) :=
    (continuousAt_const.mul (continuousAt_const.add (dy.continuousAt.sub continuousAt_const))).eventually
      (lt_mem_nhds (show z^2 < B*(S.x k+(Y 0-Y 0)) by simpa using! zz))
  have m : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, (u i)^2 < B*(S.b i+r*v i) := by
    refine eventually_all.mpr fun i => ?_
    have h : Continuous (fun r : ℝ => B*(S.b i+r*v i)) := by fun_prop
    exact h.continuousAt.eventually (lt_mem_nhds (show (u i)^2 < B*(S.b i+0*v i) by simpa using! uu i))
  have hu : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuousAt_snd
  have a := alongShortInterval (P := fun q => ∀ᶠ r in 𝓝 q.2, S.WeightArc k V w d r)
    (hu.eventually hw.eventually_nhds)
  filter_upwards [S.shortSegment p small late k low v bp yy vv c dy,
    ((j.and m).and a).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h seg e ph
  obtain ⟨r,eq,l⟩ := seg
  have hp := (show 0 < h from ph).le
  obtain ⟨q,b,pt,tu,lt,kl,_,_,cost⟩ := l h (right_mem_Icc.mpr hp)
  let A : ScaleData n ι := {S with x := stepPoint S.x k (h*r),b := fun i => S.b i+h*v i,pos := q,bp := fun i => (b i).le}
  have z' : z^2 ≤ B*A.x k := by
    change z^2 ≤ B*stepPoint S.x k (h*r) k
    rw [stepDiag,eq]
    exact e.1.1.le
  have f := (A.freePartBound I g pt tu lt vp k kl u b bn z' (fun i => (e.1.2 i).le) out e.2).trans
    (mul_le_mul_of_nonneg_right cost (abs_nonneg _))
  rw [← eq]
  simpa only [sub_zero,abs_of_nonneg hp] using! f

end SpatialBarrier.Frame.ScaleData

end

/-! ### MotionFloor -/

section

open Real Filter Topology
namespace SpatialBarrier

theorem RightFloor.motion {f g a b : ℝ → ℝ} {W L C D : ℝ}
    (p : 0 ≤ W) (h : RightFloor (fun u => -W*f u) 0 L)
    (j : DifferentiableAt ℝ g 0) (d : |deriv g 0| ≤ D)
    (e : a 0 = f 0) (q : b 0 = g 0)
    (x : ∀ᶠ u in 𝓝[>] (0:ℝ), |a u-f u| ≤ C*u)
    (y : ∀ᶠ u in 𝓝[>] (0:ℝ), |b u-g u| ≤ C*u) :
    RightFloor (fun u => -W*(a u+b u)) 0 (L-W*(D+2*C)) := by
  have t := h.plus (RightFloor.ofDeriv (j.hasDerivAt.const_mul (-W)))
  intro m hm
  have lt : m+2*W*C < L+ -W*deriv g 0 := by
    linarith only [hm,mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) d) p]
  filter_upwards [t _ lt,x,y] with u hu xu yu
  rw [zero_add] at hu ⊢
  rw [e,q]
  linarith only [hu,mul_le_mul_of_nonneg_left ((le_abs_self _).trans xu) p,
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans yu) p]

end SpatialBarrier

namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {t V B L D H M W A y : ℝ} {G : (Fin n → ℝ) → ℝ} {Y : ℝ → ℝ} {w d e : ℝ → ι → ℝ}

def SmoothArc (k : Fin n) (V : ℝ) (w d e : ℝ → ι → ℝ) :=
  ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, 0 < w u i ∧ HasDerivAt (fun z => w z i) (d u i) u ∧
    ContinuousAt (fun z => d z i) u ∧ DifferentiableAt ℝ (fun z => e z i) u ∧
    |d u i| ≤ V ∧ |e u i| ≤ V ∧ |deriv (fun z => e z i) u| ≤ V ∧
    (S.slot i ≠ k → d u i = 0 ∧ e u i = 0) ∧ w u i < V

noncomputable def arcLoss (V L D B : ℝ) :=
  2*|S.residentRate V L D|+4*|S.weightCost V L D B+1|

noncomputable def freeSlope (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (X : Fin n → ℝ) (b w : ι → ℝ) (k : Fin n) (z : ℝ) (u e : ι → ℝ) :=
  S.freePart G I t X b w k z u + S.freeDrift G I t X b w e

theorem motionFloor (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < t) (small : 2*t < 1) (late : 1 < -log t)
    (k : Fin n) (low : S.x k ≤ t) (v u : ι → ℝ) (bp : ∀ i, 0 < S.b i)
    (vp : 0 ≤ V) (bn : 0 ≤ B) (yy : y^2 < B*S.x k) (vv : ∀ i, (v i)^2 < B*S.b i)
    (dy : HasDerivAt Y y 0) (out : ∀ i, S.slot i ≠ k → u i = 0)
    (out' : ∀ i, S.slot i ≠ k → v i = 0) (z : ℝ) (zz : z^2 < B*S.x k)
    (uu : ∀ i, (u i)^2 < B*S.b i) (hw : S.SmoothArc k V w d e) (base : w 0 = S.w)
    (wp : 0 ≤ W) (wt : W*t*(-log t) ≤ 2)
    (h : RightFloor (fun r => -W*S.scalePart G I k z u (stepPoint S.x k (Y r-Y 0))
      (fun i => S.b i+r*v i) (t+(Y r-Y 0))) 0 A) :
    RightFloor (fun r => -W*S.freeSlope G I (t+(Y r-Y 0)) (stepPoint S.x k (Y r-Y 0))
      (fun i => S.b i+r*v i) (w r) k z u (e r)) 0 (A-S.arcLoss V L D B) := by
  unfold SmoothArc at hw
  have a : ∀ᶠ r in 𝓝 (0:ℝ), S.WeightArc k V w d r := by
    filter_upwards [hw] with r hr i
    obtain ⟨j,b,c,_,f,_,_,o,m⟩ := hr i
    exact ⟨j.le,b,c,f,by rw [abs_of_pos j]; exact m.le,fun l => (o l).1⟩
  have b : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, 0 < w r i ∧ w r i < V ∧ |e r i| ≤ V ∧
      (S.slot i ≠ k → e r i = 0) := by
    filter_upwards [hw] with r hr i
    obtain ⟨j,_,_,_,_,f,_,o,m⟩ := hr i
    exact ⟨j,m,f,fun l => (o l).2⟩
  have j := S.weightSlopeDrift (w := w) (d := d) (e := e) (x := 0) I g p small.le late.le vp k
    (hw.mono fun r hr i => by
      obtain ⟨j,l,m,f,r',s,o,q,_⟩ := hr i
      exact ⟨j,l,m,f,r',s,o,q⟩)
  have lp : 0 < -log t := by linarith
  have c : S.weightCost V L D B*t*(-log t) < (S.weightCost V L D B+1)*t*(-log t) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) p) lp
  have f := S.forwardShort I g p small late k low v u bp vp bn yy vv c dy out z zz uu a
  have r := S.reverseShort I g p small late k low v bp vp bn yy vv c dy out' b
  rw [base] at f
  refine (RightFloor.motion wp h j.1 j.2 ?_ ?_ f r).weaken ?_
  · rw [base]; rfl
  · simp only [sub_self,add_zero,zero_mul,stepPoint,zero_smul]
    exact (S.freeDriftEq I g p small.le late.le vp (w 0) (e 0)
      (fun i => (b.self_of_nhds i).1) (fun i => (b.self_of_nhds i).2.2.1)).2
  · have u1 : 0 ≤ W*t*(-log t) := by positivity
    have u2 : W*t*(-log t)*t ≤ 2 := (mul_le_of_le_one_right u1 (by linarith)).trans wt
    unfold arcLoss
    linarith only [mul_le_mul (le_abs_self (S.residentRate V L D)) u2 (mul_nonneg u1 p.le)
      (abs_nonneg _),mul_le_mul (le_abs_self (S.weightCost V L D B+1)) wt u1 (abs_nonneg _)]

end SpatialBarrier.Frame.ScaleData

end

/-! ### ArcContinuous -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t V L D H M : ℝ} {a z : ℝ → ℝ} {X : ℝ → Fin n → ℝ}
    {b w d e : ℝ → ι → ℝ}

theorem arcContinuous (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < a 0) (small : 2*a 0 < 1) (late : 1 < -log (a 0)) (vp : 0 ≤ V)
    (k : Fin n) (ca : ContinuousAt a 0) (cx : ContinuousAt X 0)
    (cb : ContinuousAt b 0) (cz : ContinuousAt z 0) (u : ι → ℝ)
    (xp : X 0 ∈ positiveCone (Fin n)) (bp : ∀ i, 0 < b 0 i)
    (arc : S.SmoothArc k V w d e) :
    ContinuousAt (fun h => S.freeSlope G I (a h) (X h) (b h) (w h) k (z h) u (e h)) 0 := by
  unfold SmoothArc at arc
  have cw : ContinuousAt w 0 := tendsto_pi_nhds.mpr fun i => (arc.self_of_nhds i).2.1.continuousAt
  have ce : ContinuousAt e 0 := tendsto_pi_nhds.mpr fun i => (arc.self_of_nhds i).2.2.2.1.continuousAt
  have ax : ∀ᶠ h in 𝓝 (0:ℝ), X h ∈ positiveCone (Fin n) :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp cx i).eventually (lt_mem_nhds (xp i))
  have ab : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, 0 ≤ b h i :=
    eventually_all.mpr fun i => ((tendsto_pi_nhds.mp cb i).eventually (lt_mem_nhds (bp i))).mono
      fun _ h => le_of_lt h
  have aw := arc.mono fun _ h i => (h i).1.le
  have f := S.freeSlicePath I g p (by linarith) k ca cx cb cw cz (show ContinuousAt (fun _ : ℝ => u) 0 from continuousAt_const) xp bp aw
  have j := S.freeScalePath I g p ca cx cb cw bp ax aw
  exact (f.add (cz.mul j)).add (S.freeDriftPath I g p small late vp k ca cx cb cw ce ax ab
    (fun i => (arc.self_of_nhds i).1) (arc.mono fun _ h i => (h i).2.2.2.2.2.1)
    (arc.mono fun _ h i q => ((h i).2.2.2.2.2.2.2.1 q).2))

theorem velocitySplit (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < t) (k : Fin n) (X : Fin n → ℝ) (b w e v : ι → ℝ)
    (xp : X ∈ positiveCone (Fin n)) (bp : ∀ i, 0 < b i) (wp : ∀ i, 0 ≤ w i) (y z : ℝ) :
    S.freeSlope G I t X b w k y v e - S.freeSlope G I t X b w k z v e =
      (y-z)*S.freePart G I t X b w k 1 0 := by
  let A : ScaleData n ι := {S with x := X,b := b,w := w,pos := xp,bp := fun i => (bp i).le,wp := wp}
  unfold freeSlope
  rw [add_sub_add_right_eq_sub]
  change A.scalePart G I k y v A.x A.b t - A.scalePart G I k z v A.x A.b t =
    (y-z)*A.scalePart G I k 1 0 A.x A.b t
  rw [A.scaleSplit g I p k v y bp,A.scaleSplit g I p k v z bp,A.scaleSplit g I p k 0 1 bp]
  simp
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### VaryingFloor -/

section

open Real Filter Topology
namespace SpatialBarrier

theorem RightFloor.velocity {f g P Z : ℝ → ℝ} {W A y : ℝ}
    (h : RightFloor (fun r => -W*f r) 0 A)
    (dz : HasDerivAt Z y 0) (c : ContinuousAt P 0)
    (j : ∀ᶠ r in 𝓝 (0:ℝ), g r-f r = (Z r-Z 0)*P r) :
    RightFloor (fun r => -W*g r) 0 (A+ -W*y*P 0) := by
  have d := (dz.sub_const (Z 0)).const_mul (-W)
  have m : RightFloor (fun r => -W*(Z 0-Z 0)*P r) 0 0 := by
    simp only [sub_self,mul_zero,zero_mul]
    exact RightFloor.ofDeriv (hasDerivAt_const _ _)
  have l := h.plus (RightFloor.factor (g := fun r => -W*(Z r-Z 0)) m c d)
  rw [zero_add] at l
  intro a ha
  filter_upwards [l a ha,j.filter_mono nhdsWithin_le_nhds] with u hu ju
  rw [zero_add] at hu ⊢
  linarith only [hu,congrArg (fun x => W*x) ju,congrArg (fun x => W*x) j.self_of_nhds]

end SpatialBarrier

namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t V L D H M A W y : ℝ} {a Z : ℝ → ℝ} {X : ℝ → Fin n → ℝ}
    {b w d e : ℝ → ι → ℝ}

theorem varyingFloor (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (p : 0 < t) (small : 2*t < 1)
    (k : Fin n) (ca : ContinuousAt a 0) (cx : ContinuousAt X 0)
    (cb : ContinuousAt b 0) (dz : HasDerivAt Z y 0) (u : ι → ℝ)
    (at0 : a 0 = t) (xt : X 0 = S.x) (bt : b 0 = S.b) (wt : w 0 = S.w)
    (bp : ∀ i, 0 < S.b i) (arc : S.SmoothArc k V w d e)
    (h : RightFloor (fun r => -W*S.freeSlope G I (a r) (X r) (b r) (w r) k (Z 0) u (e r)) 0 A) :
    RightFloor (fun r => -W*S.freeSlope G I (a r) (X r) (b r) (w r) k (Z r) u (e r)) 0
      (A+ -W*y*deriv (S.selectedStep G I t k) 0) := by
  have xp : X 0 ∈ positiveCone (Fin n) := by rw [xt]; exact S.pos
  have b0 : ∀ i, 0 < b 0 i := by rw [bt]; exact bp
  have ap : 0 < a 0 := by rwa [at0]
  have ax : ∀ᶠ h in 𝓝 (0:ℝ), X h ∈ positiveCone (Fin n) :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp cx i).eventually (lt_mem_nhds (xp i))
  have ab : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, 0 < b h i :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp cb i).eventually (lt_mem_nhds (b0 i))
  have aw := (show ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, 0 ≤ w r i from
    Filter.Eventually.mono arc fun _ l i => (l i).1.le)
  have cw : ContinuousAt w 0 := tendsto_pi_nhds.mpr fun i =>
    ((Filter.Eventually.self_of_nhds arc) i).2.1.continuousAt
  have j := S.freeSlicePath I g ap (by rw [at0]; linarith) k ca cx cb cw
    (show ContinuousAt (fun _ : ℝ => (1:ℝ)) 0 from continuousAt_const)
    (show ContinuousAt (fun _ : ℝ => (0:ι → ℝ)) 0 from continuousAt_const) xp b0 aw
  have c : ContinuousAt (fun r => S.freePart G I (a r) (X r) (b r) (w r) k 1 0) 0 :=
    j.add (continuousAt_const.mul (S.freeScalePath I g ap ca cx cb cw b0 ax aw))
  have eq : S.freePart G I (a 0) (X 0) (b 0) (w 0) k 1 0 = deriv (S.selectedStep G I t k) 0 := by
    rw [at0,xt,bt,wt]
    change S.scalePart G I k 1 0 S.x S.b t = _
    rw [S.scaleSplit g I p k 0 1 bp]
    simp
  rw [← eq]
  refine RightFloor.velocity h dz c ?_
  filter_upwards [ax,ab,aw,ca.eventually (lt_mem_nhds ap)] with r x q l m
  exact S.velocitySplit I g m k _ _ _ _ _ x q l _ _

end SpatialBarrier.Frame.ScaleData

end

/-! ### MixFloor -/

section

open Real Filter Topology
namespace SpatialBarrier

variable {J : Type*} [Fintype J] {f : ℝ → ℝ} {A c W : ℝ}

theorem RightFloor.scale (h : RightFloor f 0 A) (p : 0 ≤ c) :
    RightFloor (fun r => c*f r) 0 (c*A) := by
  rcases p.eq_or_lt with e|e
  · simp only [← e,zero_mul]
    exact RightFloor.ofDeriv (hasDerivAt_const _ _)
  intro m hm
  filter_upwards [h (m/c) ((div_lt_iff₀' e).mpr hm)] with r hr
  rw [div_mul_eq_mul_div] at hr
  linarith only [(div_le_iff₀ e).mp hr]

omit [Fintype J] in
theorem RightFloor.sum (s : Finset J) (F : J → ℝ → ℝ) (a : J → ℝ)
    (h : ∀ i, RightFloor (F i) 0 (a i)) :
    RightFloor (fun r => ∑ i ∈ s, F i r) 0 (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact RightFloor.ofDeriv (hasDerivAt_const _ _)
  | @insert i s o ih =>
    simp only [Finset.sum_insert o]
    exact (h i).plus ih

noncomputable def mixSlope (p b F P : J → ℝ → ℝ) (r : ℝ) :=
  ∑ i, (p i r*P i r+b i r*F i r)

theorem RightFloor.mix (p b F P : J → ℝ → ℝ) (a d y L : J → ℝ)
    (hp : ∀ i, 0 ≤ p i 0) (dp : ∀ i, HasDerivAt (p i) (a i) 0)
    (db : ∀ i, HasDerivAt (b i) (d i) 0) (df : ∀ i, HasDerivAt (F i) (y i) 0)
    (cp : ∀ i, ContinuousAt (P i) 0)
    (h : ∀ i, RightFloor (fun r => -W*P i r) 0 (L i)) :
    RightFloor (fun r => -W*mixSlope p b F P r) 0
      (∑ i, (p i 0*L i-W*(a i*P i 0+d i*F i 0+b i 0*y i))) := by
  unfold mixSlope
  simp only [Finset.mul_sum]
  refine RightFloor.sum Finset.univ (fun i r => -W*(p i r*P i r+b i r*F i r)) _ fun i => ?_
  have j := RightFloor.factor (g := p i) ((h i).scale (hp i))
    (continuousAt_const.mul (cp i)) (dp i)
  have m := j.plus (RightFloor.ofDeriv (((db i).mul (df i)).const_mul (-W)))
  convert! m using 1
  · funext r
    simp only [Pi.mul_apply]
    ring
  · ring

end SpatialBarrier

end

/-! ### MixKeep -/

section

open Real Filter Topology
namespace SpatialBarrier

variable {J : Type*} [Fintype J] {δ R D A E T : ℝ}

noncomputable def mixValue (p F : J → ℝ → ℝ) (r : ℝ) :=
  ∑ i, p i r*F i r

theorem mixChain (p b F P : J → ℝ → ℝ) (a d y L : J → ℝ)
    (hd : 0 < δ) (up : 0 < mixValue p F 0)
    (hp : ∀ i, 0 ≤ p i 0) (dp : ∀ i, HasDerivAt (p i) (a i) 0)
    (db : ∀ i, HasDerivAt (b i) (d i) 0) (df : ∀ i, HasDerivAt (F i) (y i) 0)
    (cp : ∀ i, ContinuousAt (P i) 0)
    (h : ∀ i, RightFloor (fun r => -outerWeight δ (mixValue p F 0)*P i r) 0 (L i)) :
    RightFloor (fun r => -outerWeight δ (mixValue p F r)*mixSlope p b F P r) 0
      ((∑ i, (p i 0*L i-outerWeight δ (mixValue p F 0)*(a i*P i 0+d i*F i 0+b i 0*y i)))+
       outerCurv δ (mixValue p F 0)*(∑ i, (a i*F i 0+p i 0*y i))*mixSlope p b F P 0) := by
  have j : HasDerivAt (mixValue p F) (∑ i, (a i*F i 0+p i 0*y i)) 0 :=
    HasDerivAt.fun_sum fun i _ => (dp i).mul (df i)
  have c : ContinuousAt (mixSlope p b F P) 0 := by
    unfold mixSlope
    exact tendsto_finsetSum _ fun i _ =>
      ((dp i).continuousAt.mul (cp i)).add ((db i).continuousAt.mul (df i).continuousAt)
  exact RightFloor.outerSlope hd up (RightFloor.mix p b F P a d y L hp dp db df cp h) c j

theorem mixKeep (p b F P : J → ℝ → ℝ) (a d y L : J → ℝ)
    (hd : 0 < δ) (up : 0 < mixValue p F 0)
    (hp : ∀ i, 0 ≤ p i 0) (dp : ∀ i, HasDerivAt (p i) (a i) 0)
    (db : ∀ i, HasDerivAt (b i) (d i) 0) (df : ∀ i, HasDerivAt (F i) (y i) 0)
    (cp : ∀ i, ContinuousAt (P i) 0)
    (h : ∀ i, RightFloor (fun r => -outerWeight δ (mixValue p F 0)*P i r) 0 (L i))
    (dr : 0 < D ∧ 1 ≤ R*D ∧ D ≤ R)
    (left : outerCurv δ (mixValue p F 0)*((∑ i, (a i*F i 0+p i 0*y i))-A)^2 ≤ E)
    (right : outerCurv δ (mixValue p F 0)*(mixSlope p b F P 0-D*A)^2 ≤ E)
    (cost : -(outerCurv δ (mixValue p F 0)*D*A^2/4)-T ≤
      ∑ i, (p i 0*L i-outerWeight δ (mixValue p F 0)*(a i*P i 0+d i*F i 0+b i 0*y i))) :
    RightFloor (fun r => -outerWeight δ (mixValue p F r)*mixSlope p b F P r) 0
      (outerCurv δ (mixValue p F 0)*D*A^2/4-(T+R*E)) := by
  have j := mixChain p b F P a d y L hd up hp dp db df cp h
  have qp := (sq_nonneg _).trans (outerBounds hd up).2.2.2.2
  have m := reserveMixed (a := A) qp dr.1 dr.2.1 dr.2.2 left right
  simp only [add_sub_cancel] at m
  apply j.weaken
  linarith only [cost,m]

end SpatialBarrier

end

/-! ### MixResidual -/

section

open Real
namespace SpatialBarrier

variable {J : Type*} [Fintype J] {Q U δ x : ℝ}

theorem rootError {r E : ℝ} (qp : 0 ≤ Q) (h : Q*r^2 ≤ E) : |√Q*r| ≤ √E := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,mul_pow,sq_sqrt qp,sq_sqrt ((mul_nonneg qp (sq_nonneg _)).trans h)]
  exact h

theorem rootRange {f : ℝ} (hd : 0 < δ) (up : 0 < U) (fp : 0 ≤ f) (hi : f ≤ 22*U) :
    |√(outerCurv δ U)*f| ≤ 22 := by
  have o := outerBounds hd up
  have j := o.2.2.2.1.trans (div_le_div_of_nonneg_right o.2.1 up.le)
  have b : √(outerCurv δ U) ≤ 1/U := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,j.trans_eq (by field_simp)⟩
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul b hi fp (by positivity)).trans_eq (by field_simp)

noncomputable def mixError (E V : J → ℝ) := (∑ i, (22*V i+√(E i)))^2

theorem mixResidual (p a F y z E V : J → ℝ)
    (qp : 0 ≤ Q) (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (f : ∀ i, |√Q*F i| ≤ 22) (v : ∀ i, |a i| ≤ V i)
    (h : ∀ i, Q*(y i-z i*x)^2 ≤ E i) :
    Q*((∑ i, (a i*F i+p i*y i))-(∑ i, p i*z i)*x)^2 ≤ mixError E V := by
  let r := fun i => √Q*(a i*F i+p i*(y i-z i*x))
  have m (i) : |r i| ≤ 22*V i+√(E i) := by
    have u : p i ≤ 1 := (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans_eq norm
    unfold r
    rw [show √Q*(a i*F i+p i*(y i-z i*x)) =
      √Q*F i*a i+p i*(√Q*(y i-z i*x)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (f i) (v i) (abs_nonneg _) (by norm_num)
    rw [abs_mul,abs_of_nonneg (hp i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) u).trans (rootError qp (h i))
  have j := pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs r Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => m i))) 2
  rw [sq_abs] at j
  have eq : ∑ i, r i = √Q*((∑ i, (a i*F i+p i*y i))-(∑ i, p i*z i)*x) := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold r; ring
  rw [eq,mul_pow,sq_sqrt qp] at j
  exact j

end SpatialBarrier

end

/-! ### MixCost -/

section

open Real
namespace SpatialBarrier

variable {J : Type*} [Fintype J] {Q W A C D R : ℝ}

theorem linearCharge (w : W^2 ≤ Q) (dp : 0 < D) (rp : 1 ≤ R*D) :
    C*|W*A| ≤ Q*D*A^2/8+2*R*C^2 := by
  apply le_of_mul_le_mul_left _ dp
  have h := sq_nonneg (D*|W*A|-4*C)
  rw [sub_sq,mul_pow,sq_abs] at h
  linarith only [h,mul_le_mul_of_nonneg_right w (sq_nonneg (D*A)),
    mul_le_mul_of_nonneg_right rp (sq_nonneg C)]

noncomputable def mixLoss (B V : J → ℝ) (R : ℝ) :=
  (∑ i, |B i|)+(∑ i, V i)+2*R*(∑ i, V i)^2

theorem mixCost (p B V c : J → ℝ) (norm : ∑ i, p i = 1)
    (w : W^2 ≤ Q) (dp : 0 < D) (rp : 1 ≤ R*D)
    (h : ∀ i, -(Q*D*A^2/8)*p i-|B i|-V i*(|W*A|+1) ≤ c i) :
    -(Q*D*A^2/4)-mixLoss B V R ≤ ∑ i, c i := by
  have j := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,norm,← Finset.sum_mul] at j
  unfold mixLoss
  linarith only [j,linearCharge (C := ∑ i, V i) (A := A) w dp rp]

theorem patchCharge {p a b d y z f B e V K : ℝ}
    (hp : 0 ≤ p) (pu : p ≤ 1) (va : |a| ≤ V) (vb : |b| ≤ V) (vd : |d| ≤ V)
    (vy : |W*y| ≤ K*(|W*A|+1)) (vz : |W*z| ≤ K*(|W*A|+1))
    (vf : |W*f| ≤ 22) (ve : |W*e| ≤ K*(|W*A|+1)) :
    -(Q*D*A^2/8)*p-|B|-(K+2*V*K+22*V)*(|W*A|+1) ≤
      p*(-(Q*D*A^2/8)-B-W*e)-W*(a*z+d*f+b*y) := by
  have vp := (abs_nonneg _).trans va
  have h : p*B ≤ |B| := (mul_le_mul_of_nonneg_left (le_abs_self B) hp).trans
    (mul_le_of_le_one_left (abs_nonneg B) pu)
  have j : p*(W*e) ≤ K*(|W*A|+1) :=
    ((mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans
      (mul_le_of_le_one_left (abs_nonneg _) pu)).trans ve
  have m {x u t : ℝ} (v : |x| ≤ V) (l : |W*u| ≤ t) : x*(W*u) ≤ V*t :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul v l (abs_nonneg _) vp))
  linarith only [h,j,m va vz,m vb vy,m vd vf,mul_nonneg vp (abs_nonneg (W*A))]

end SpatialBarrier

end

/-! ### PatchBound -/

section

open Real
namespace SpatialBarrier

variable {W Q E A y z x R V t u : ℝ}

theorem scaledError (w : W^2 ≤ Q) (h : Q*y^2 ≤ E) : |W*y| ≤ √E := by
  have q := (sq_nonneg _).trans w
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_abs,mul_pow,sq_sqrt ((mul_nonneg q (sq_nonneg y)).trans h)]
  exact (mul_le_mul_of_nonneg_right w (sq_nonneg _)).trans h

theorem patchBound (w : W^2 ≤ Q) (h : Q*(y-z*x)^2 ≤ E) (r : 0 ≤ R)
    (b : |z| ≤ R*A) :
    |W*y| ≤ (R+√E)*(|W*(A*x)|+1) := by
  have a : |W*(z*x)| ≤ R*|W*(A*x)| := by
    rw [abs_mul,abs_mul,abs_mul W,abs_mul A]
    linarith only [mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
      (le_abs_self A) r)) (mul_nonneg (abs_nonneg W) (abs_nonneg x))]
  have j := (abs_sub_le (W*y) (W*(z*x)) 0)
  rw [sub_zero,sub_zero,← mul_sub] at j
  linarith only [j,a,scaledError w h,r,mul_nonneg (sqrt_nonneg E) (abs_nonneg (W*(A*x)))]

theorem accelerationBound (wp : 0 ≤ W) (wt : W*t ≤ 2)
    (vp : 0 ≤ V) (h : |y| ≤ V*(|x|+u)) (b : |z| ≤ 14*A) (s : u*|z| ≤ 7*t) :
    |W*(y*z)| ≤ 14*V*(|W*(A*x)|+1) := by
  rw [abs_mul,abs_of_nonneg wp,abs_mul,abs_mul W,abs_of_nonneg wp,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg wp (abs_nonneg z)),
    mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_left (le_abs_self A)
      (by norm_num))) (mul_nonneg (mul_nonneg wp vp) (abs_nonneg x)),
    mul_le_mul_of_nonneg_left s (mul_nonneg wp vp),mul_le_mul_of_nonneg_left wt vp]

end SpatialBarrier

end

/-! ### CutoffCharge -/

section

open Real
namespace SpatialBarrier

variable {Q W A R d x H y E a c : ℝ}

theorem cutoffCharge (w : W^2 ≤ Q) (dp : 0 < d) (rp : 1 ≤ R*d)
    (h : Q*(y-c*A)^2 ≤ E) (b : |c| ≤ R)
    (xp : 0 ≤ x) (ha : |a| ≤ H*√x) (ab : |a| ≤ H) :
    a*(W*y) ≤ x*Q*d*A^2/8+2*R*(H*R)^2+H*√E := by
  have hp := (abs_nonneg _).trans ab
  have m : a*(W*(y-c*A)) ≤ H*√E := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ab (scaledError w h) (abs_nonneg _) hp
  have f : a*(W*(c*A)) ≤ H*R*|(√x*W)*A| := by
    apply (le_abs_self _).trans
    rw [show a*(W*(c*A)) = a*c*(W*A) by ring,abs_mul,abs_mul a,
      mul_assoc (√x),abs_mul (√x),abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ha b (abs_nonneg _) (by positivity))
      (abs_nonneg _)).trans_eq (by ring)
  have g : (√x*W)^2 ≤ x*Q := by
    rw [mul_pow,sq_sqrt xp]
    exact mul_le_mul_of_nonneg_left w xp
  linarith only [f,m,linearCharge (A := A) (C := H*R) g dp rp]

theorem outerSize {δ : ℝ} (hd : 0 < δ) (du : δ ≤ 1) (xp : 0 ≤ x) (xu : x ≤ 11) :
    |outer δ x| ≤ 14+|log δ| := by
  have m : √δ ≤ √x + √(x+δ) :=
    (Real.sqrt_le_sqrt (by linarith : δ ≤ x+δ)).trans (le_add_of_nonneg_left (sqrt_nonneg _))
  have j := log_le_log (sqrt_pos.2 hd) m
  rw [Real.log_sqrt hd.le] at j
  have a : √x ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have b : √(x+δ) ≤ 4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h := log_le_sub_one_of_pos ((sqrt_pos.2 hd).trans_le m)
  unfold outer
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log δ)],by linarith [abs_nonneg (log δ)]⟩

end SpatialBarrier

end

/-! ### LocalizedFloor -/

section

open Real
namespace SpatialBarrier

variable {δ R d A E B H x y z : ℝ} {F P χ ψ : ℝ → ℝ}

noncomputable def localizedLoss (R H E B δ : ℝ) :=
  H*|B|+4*R*(H*R)^2+2*H*√E+H*(14+|log δ|)

theorem RightFloor.localized (hd : 0 < δ) (du : δ ≤ 1)
    (fp : 0 < F 0) (fu : F 0 ≤ 11) (df : HasDerivAt F y 0)
    (cp : ContinuousAt P 0)
    (h : RightFloor (fun r => -outerWeight δ (F r)*P r) 0
      (outerCurv δ (F 0)*d*A^2/4-B))
    (left : outerCurv δ (F 0)*(y-A)^2 ≤ E)
    (right : outerCurv δ (F 0)*(P 0-d*A)^2 ≤ E)
    (dr : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R) (rp : 1 ≤ R)
    (dc : HasDerivAt χ x 0) (ds : HasDerivAt ψ z 0)
    (hp : 0 ≤ χ 0) (hu : χ 0 ≤ H)
    (bx : |x| ≤ H*√(χ 0)) (bs : |ψ 0| ≤ H*√(χ 0))
    (ax : |x| ≤ H) (as' : |ψ 0| ≤ H) (az : |z| ≤ H) :
    RightFloor (fun r => χ r*(-outerWeight δ (F r)*P r)+ψ r*outer δ (F r)) 0
      (-localizedLoss R H E B δ) := by
  have c : ContinuousAt (fun r => -outerWeight δ (F r)*P r) 0 :=
    (((weightDerivative hd fp).comp 0 df).continuousAt.neg).mul cp
  have j := RightFloor.factor (g := χ) (h.scale hp) c dc
  have o := ds.mul ((outerDerivative hd fp).comp 0 df)
  apply (j.plus (RightFloor.ofDeriv o)).weaken
  have w := (outerBounds hd fp).2.2.2.2
  have l := cutoffCharge w dr.1 dr.2.1 (c := 1) (by simpa using! left :
    outerCurv δ (F 0)*(y-1*A)^2 ≤ E) (by simpa using! rp) hp bs as'
  have r := cutoffCharge w dr.1 dr.2.1 right ((abs_of_pos dr.1).trans_le dr.2.2) hp bx ax
  have b := (mul_le_mul_of_nonneg_left (le_abs_self B) hp).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg B))
  have a : -(H*(14+|log δ|)) ≤ z*outer δ (F 0) := by
    apply neg_le.mp
    exact (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul az (outerSize hd du fp.le fu)
      (abs_nonneg _) (hp.trans hu)))
  unfold localizedLoss
  simp only [Function.comp_apply]
  linarith only [a,b,l,r]

end SpatialBarrier

end
