module

/- Adapted from spatial-global-attractor, Spatial/Part07.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.SelectorMoves
public import SpatialRelaxation.SelectorDemand
public import SpatialRelaxation.SelectorSecants

@[expose] public section

/-! ### ArcPaid -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M U δ B R d η a : ℝ} {Y : ℝ → ℝ} {V : ℝ} {a₁ a₂ a₃ : ℝ → ι → ℝ} {s : Finset ι}


private theorem strictMotion {x r b : ℝ} (p : 0 < b) (bn : 0 ≤ B) (tu : t ≤ 1)
    (x1 : x^2 ≤ B*b) (x2 : r^2 ≤ B*t*b) : (x+r)^2 < (4*B+1)*b := by
  linarith only [p,x1,x2,sq_nonneg (x-r),mul_le_mul_of_nonneg_right tu (mul_nonneg bn p.le)]

theorem arcPaid (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (I : Finset (Fin n)) (k : Fin n) (v d' : ι → ℝ) (x r z : ℝ)
    (bp : ∀ i, 0 < S.b i) (mass : ∑ i, S.x i = t)
    (safe : S.SafeCloud G H t)
    (dy : HasDerivAt Y (x+r) 0) (vp : 0 ≤ V) (arc : S.SmoothArc k V a₁ a₂ a₃) (base : a₁ 0 = S.w)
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
    RightFloor (fun h => -outerWeight δ U*S.freeSlope G I (t+(Y h-Y 0))
      (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) (a₁ h) k (d*x+z) (fun i => d' i*v i) (a₃ h)) 0
      (-(outerCurv δ U*d*(a*x)^2/8)-S.rowLoss s L B η R D-S.arcLoss V L D (4*B+1)) := by
  have T := (dy.sub_const (Y 0)).const_add t
  have h := S.rowPaid g tp small I k v d' x r z bp mass safe dy T (by simp) hd late lo hi rp dr ep pay
    cut ext slope bn slot out kp w m m'
  have low : S.x k ≤ t :=
    (Finset.single_le_sum (fun j _ => (S.pos j).le) (Finset.mem_univ k)).trans_eq mass
  have tu : t ≤ U := by linarith only [lo,mul_le_mul_of_nonneg_left late tp.le]
  have o := outerBounds hd (tp.trans_le tu)
  have wt : outerWeight δ U*t*(-log t) ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left lo o.1.le,(le_div_iff₀ (tp.trans_le tu)).mp o.2.1]
  have cutv (i) (q : S.slot i ≠ k) := out i (fun j => q ((slot i).mp j))
  refine S.motionFloor I g tp small (by linarith) k low v _ bp vp (by positivity)
    (strictMotion (S.pos k) bn (by linarith) m.member m.residual) ?_ dy
    (fun i q => by rw [cutv i q,mul_zero]) cutv _
    (strictMotion (S.pos k) bn (by linarith) m'.member m'.residual) ?_ arc base o.1.le wt h
  · intro i
    by_cases j : i ∈ s
    · exact (m.donor i j).trans_lt (mul_lt_mul_of_pos_right (by linarith) (bp i))
    rw [out i j]
    have := bp i
    simpa using! (show 0 < (4*B+1)*S.b i by positivity)
  · intro i
    by_cases j : i ∈ s
    · exact (m'.donor i j).trans_lt (mul_lt_mul_of_pos_right (by linarith) (bp i))
    rw [out i j,mul_zero]
    have := bp i
    simpa using! (show 0 < (4*B+1)*S.b i by positivity)

end SpatialBarrier.Frame.ScaleData

end

/-! ### ArcResidual -/

section

open Real Topology Filter
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M B U δ V : ℝ}

noncomputable def arcError (V L D B : ℝ) :=
  2*(3528*B+8*(S.extraRate L B)^2)+8*(S.weightRate V L D)^2

theorem arcResidual (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (p : 0 < t) (small : 2*t ≤ 1) (late : 1 ≤ -log t) (bn : 0 ≤ B)
    (bp : ∀ i, 0 < S.b i) (v : ι → ℝ) (vv : ∀ i, (v i)^2 ≤ B*S.b i)
    (k : Fin n) (low : S.x k ≤ t) (x r : ℝ) (rr : r^2 ≤ B*t*S.x k)
    (hd : 0 < δ) (lo : t*(-log t)/2 ≤ U)
    (upper : |deriv (S.selectedStep G I t k) 0| ≤ 7*(-log (S.x k)))
    (vp : 0 ≤ V) (e : ι → ℝ) (wp : ∀ i, 0 < S.w i) (wv : ∀ i, S.w i < V)
    (ev : ∀ i, |e i| ≤ V) (out : ∀ i, S.slot i ≠ k → e i = 0) :
    outerCurv δ U*(S.pathSlope G I t k (x+r) v e -
      deriv (S.selectedStep G I t k) 0*x)^2 ≤ S.arcError V L D B := by
  let w := fun u i => S.w i+u*e i
  have a := S.affineArc k S.w e wp wv ev out
  have m := (S.weightValueSlope (w := w) (d := fun _ => e) I g p small late vp
    (a.mono fun _ h i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,(h i).2.2.2.1⟩)).2
  rw [show w 0 = S.w by funext; simp [w]] at m
  have lp := zero_lt_one.trans_le late
  have up := lt_of_lt_of_le (by positivity : 0 < t*(-log t)/2) lo
  have o := outerBounds hd up
  have qp := (sq_nonneg _).trans o.2.2.2.2
  have j := o.2.2.2.1.trans (div_le_div_of_nonneg_right o.2.1 up.le)
  let z := S.weightSlope G I t S.w e
  have h : outerCurv δ U*z^2 ≤ 4*(S.weightRate V L D)^2 := by
    apply (mul_le_mul_of_nonneg_right j (sq_nonneg z)).trans
    have b := pow_le_pow_left₀ (abs_nonneg z) m 2
    rw [sq_abs] at b
    have u : t^2*(-log t)/2 ≤ U := by
      apply le_trans _ lo
      linarith only [mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) lp.le]
    field_simp
    linarith only [b,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2)
      (sq_nonneg (S.weightRate V L D))]
  have c := S.firstResidual g I p small late bn bp v vv k low x r rr hd lo upper
  unfold pathSlope arcError
  unfold z at h
  linarith only [c,h,mul_nonneg qp (sq_nonneg (S.scalePart G I k (x+r) v S.x S.b t -
    deriv (S.selectedStep G I t k) 0*x - S.weightSlope G I t S.w e))]

end SpatialBarrier.Frame.ScaleData

end

/-! ### MovingMixture -/

section

open Real
namespace SpatialBarrier

variable {J : Type*} [Fintype J] {δ R D A x U t u l : ℝ}

noncomputable def patchRate (E V R : ℝ) := 14*R+√E+14*V
noncomputable def patchLoss (E V R : ℝ) :=
  patchRate E V R+2*V*patchRate E V R+22*V

theorem movingMixture (p b F P : J → ℝ → ℝ) (a d y z B E V : J → ℝ)
    (hd : 0 < δ) (up : 0 < U) (eq : mixValue p F 0 = U)
    (hp : ∀ i, 0 ≤ p i 0) (norm : ∑ i, p i 0 = 1)
    (dp : ∀ i, HasDerivAt (p i) (a i) 0)
    (db : ∀ i, HasDerivAt (b i) (d i) 0) (df : ∀ i, HasDerivAt (F i) (y i) 0)
    (cp : ∀ i, ContinuousAt (P i) 0)
    (h : ∀ i, RightFloor (fun r => -outerWeight δ U*P i r) 0
      (-(outerCurv δ U*D*(A*x)^2/8)-B i-outerWeight δ U*(l*z i)))
    (dr : 0 < D ∧ 1 ≤ R*D ∧ D ≤ R) (rp : 1 ≤ R)
    (left : ∀ i, outerCurv δ U*(y i-z i*x)^2 ≤ E i)
    (right : ∀ i, outerCurv δ U*(P i 0-z i*(D*x))^2 ≤ E i)
    (mean : ∑ i, p i 0*z i = A) (bound : ∀ i, |z i| ≤ 14*A)
    (cost : ∀ i, u*|z i| ≤ 7*t) (tu : t ≤ U)
    (range : ∀ i, 0 ≤ F i 0 ∧ F i 0 ≤ 22*U)
    (v : ∀ i, |a i| ≤ V i ∧ |b i 0| ≤ V i ∧ |d i| ≤ V i ∧ |l| ≤ V i*(|x|+u)) :
    RightFloor (fun r => -outerWeight δ (mixValue p F r)*mixSlope p b F P r) 0
      (outerCurv δ U*D*(A*x)^2/4-(mixLoss B (fun i => patchLoss (E i) (V i) R) R+R*mixError E V)) := by
  subst U
  let W := outerWeight δ (mixValue p F 0)
  have o := outerBounds hd up
  have qp := (sq_nonneg _).trans o.2.2.2.2
  have f (i) := rootRange hd up (range i).1 (range i).2
  refine mixKeep (A := A*x) p b F P a d y _ hd up hp dp db df cp h dr ?_ ?_ ?_
  · have j := mixResidual (fun i => p i 0) a (fun i => F i 0) y z E V qp hp norm f
      (fun i => (v i).1) left
    rwa [mean] at j
  · have j := mixResidual (fun i => p i 0) (fun i => b i 0) (fun i => F i 0)
      (fun i => P i 0) z E V qp hp norm f (fun i => (v i).2.1) right
    rw [mean,mul_left_comm A D x] at j
    unfold mixSlope
    simpa only [add_comm] using! j
  refine mixCost (fun i => p i 0) B _ _ norm o.2.2.2.2 dr.1 dr.2.1 ?_
  intro i
  have vp := (abs_nonneg _).trans (v i).1
  have wt : W*t ≤ 2 := by
    have j := (mul_le_mul_of_nonneg_left tu o.1.le).trans ((le_div_iff₀ up).mp o.2.1)
    exact j.trans (by norm_num)
  have pu := (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ i)).trans_eq norm
  refine patchCharge (K := patchRate (E i) (V i) R) (hp i) pu (v i).1 (v i).2.1 (v i).2.2.1 ?_ ?_ ?_ ?_
  · refine (patchBound o.2.2.2.2 (left i) (by norm_num) (bound i)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold patchRate
    linarith
  · have az : 0 ≤ A := by linarith [bound i,abs_nonneg (z i)]
    have bz : |z i*D| ≤ 14*R*A := by
      rw [abs_mul,abs_of_pos dr.1]
      linarith only [mul_le_mul (bound i) dr.2.2 dr.1.le (by positivity)]
    have rr := right i
    rw [← mul_assoc (z i)] at rr
    refine (patchBound o.2.2.2.2 rr (by linarith) bz).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold patchRate
    linarith
  · rw [abs_of_nonneg (mul_nonneg o.1.le (range i).1)]
    linarith only [mul_le_mul_of_nonneg_left (range i).2 o.1.le,(le_div_iff₀ up).mp o.2.1]
  · refine (accelerationBound o.1.le wt vp (v i).2.2.2 (bound i) (cost i)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold patchRate
    linarith [sqrt_nonneg (E i)]

end SpatialBarrier

end

/-! ### PatchArc -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame

structure PatchArc (n : ℕ) (ι : Type*) where
  S : ScaleData n ι
  v : ι → ℝ
  diff : ι → ℝ
  w : ℝ → ι → ℝ
  first : ℝ → ι → ℝ
  second : ℝ → ι → ℝ
  group : Finset ι

namespace PatchArc

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (C : PatchArc n ι)
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {k : Fin n}
    {Y Z : ℝ → ℝ} {t L D H M U δ B R d η a V x r z l : ℝ}

noncomputable def other (i : ι) := C.diff i*C.v i

noncomputable def value (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) (Y : ℝ → ℝ) (h : ℝ) :=
  C.S.freeValue G I (t+(Y h-Y 0)) (stepPoint C.S.x k (Y h-Y 0))
    (fun i => C.S.b i+h*C.v i) (C.w h)

noncomputable def slope (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) (Y Z : ℝ → ℝ) (h : ℝ) :=
  C.S.freeSlope G I (t+(Y h-Y 0)) (stepPoint C.S.x k (Y h-Y 0))
    (fun i => C.S.b i+h*C.v i) (C.w h) k (Z h) C.other (C.second h)

noncomputable def rate (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) := deriv (C.S.selectedStep G I t k) 0

noncomputable def loss (L B η R D V : ℝ) :=
  C.S.rowLoss C.group L B η R D+C.S.arcLoss V L D (4*B+1)

structure Ready (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (k : Fin n)
    (t L H B R d η V x r z : ℝ) : Prop where
  bp : ∀ i, 0 < C.S.b i
  mass : ∑ i, C.S.x i = t
  safe : C.S.SafeCloud G H t
  arc : C.S.SmoothArc k V C.w C.first C.second
  base : C.w 0 = C.S.w
  cut : 1760*C.S.refCost L H*t+286/(-log t) ≤ η
  ext : C.S.externalCost I L t ≤ 5/t
  upper : |C.rate G I t k| ≤ 7*(-log (C.S.x k))
  slot : ∀ i, i ∈ C.group ↔ C.S.slot i = k
  out : ∀ i, i ∉ C.group → C.v i = 0
  kp : ∀ i, 0 < C.S.K i
  diff : ∀ i, 0 < C.diff i ∧ 1 ≤ R*C.diff i ∧ C.diff i ≤ R
  m : C.S.Motion C.group k t B x r C.v
  m' : C.S.Motion C.group k t B (d*x) z C.other

theorem patchPath (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (late : 2 ≤ -log t) (vp : 0 ≤ V) (dy : HasDerivAt Y (x+r) 0)
    (dz : HasDerivAt Z l 0) (q : C.Ready G I k t L H B R d η V x r z) :
    HasDerivAt (C.value G I t k Y) (C.S.pathSlope G I t k (x+r) C.v (C.first 0)) 0 ∧
    ContinuousAt (C.slope G I t k Y Z) 0 ∧
    C.slope G I t k Y Z 0 = C.S.pathSlope G I t k (Z 0) C.other (C.second 0) := by
  have dt := (dy.sub_const (Y 0)).const_add t
  have hw := q.arc
  unfold ScaleData.SmoothArc at hw
  refine ⟨C.S.pathDerivative I g tp small.le (by linarith) vp (by simp) dt k dy C.v q.bp q.base
    (hw.mono fun _ h i => ⟨(h i).1.le,(h i).2.1,(h i).2.2.1,(h i).2.2.2.2.1⟩),?_,?_⟩
  · have cy := dy.continuousAt
    unfold slope
    refine C.S.arcContinuous I g (by simpa using! tp) (by simpa using! small)
      (by simp only [sub_self,add_zero]; linarith) vp k dt.continuousAt
      (by unfold stepPoint; fun_prop) (by fun_prop) dz.continuousAt _ ?_ ?_ hw
    · simpa [stepPoint] using! C.S.pos
    · simpa using! q.bp
  · unfold slope
    simp only [sub_self,add_zero,zero_mul,stepPoint,zero_smul]
    unfold ScaleData.freeSlope ScaleData.pathSlope
    rw [(C.S.freeDriftEq I g tp small.le (by linarith) vp (C.w 0) (C.second 0)
      (fun i => (hw.self_of_nhds i).1) (fun i => (hw.self_of_nhds i).2.2.2.2.2.1)).2,q.base]
    rfl

end PatchArc
end SpatialBarrier.Frame

end

/-! ### PatchPaid -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.PatchArc

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (C : PatchArc n ι)
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {k : Fin n}
    {Y Z : ℝ → ℝ} {t L D H M U δ B R d η a V x r z l : ℝ}

theorem patchPaid (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (late : 2 ≤ -log t) (vp : 0 ≤ V) (dy : HasDerivAt Y (x+r) 0)
    (dz : HasDerivAt Z l 0) (eq : Z 0 = d*x+z) (q : C.Ready G I k t L H B R d η V x r z)
    (hd : 0 < δ) (lo : t*(-log t)/2 ≤ U) (hi : U ≤ 11*t*(-log t))
    (rp : 1 ≤ R) (dr : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (ep : 0 < η) (pay : 128*η*R*(1+R^2) ≤ 1)
    (slopeLo : -log (C.S.x k)/2 ≤ a) (bn : 0 ≤ B) :
    RightFloor (fun h => -outerWeight δ U*C.slope G I t k Y Z h) 0
      (-(outerCurv δ U*d*(a*x)^2/8)-C.loss L B η R D V-outerWeight δ U*(l*C.rate G I t k)) := by
  have j := C.S.arcPaid g tp small I k C.v C.diff x r z q.bp q.mass q.safe dy vp q.arc q.base
    hd late lo hi rp dr ep pay q.cut q.ext slopeLo bn q.slot q.out q.kp q.diff q.m q.m'
  have dt := (dy.sub_const (Y 0)).const_add t
  rw [← eq] at j
  have cy := dy.continuousAt
  have f := C.S.varyingFloor (X := fun h => stepPoint C.S.x k (Y h-Y 0))
    (b := fun h i => C.S.b i+h*C.v i) I g tp small k dt.continuousAt
    (by unfold stepPoint; fun_prop) (by fun_prop) dz C.other (by simp) (by simp [stepPoint])
    (by simp) q.base q.bp q.arc j
  apply f.weaken
  unfold loss rate
  linarith

theorem patchResidual (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (late : 2 ≤ -log t) (vp : 0 ≤ V) (dy : HasDerivAt Y (x+r) 0)
    (dz : HasDerivAt Z l 0) (eq : Z 0 = d*x+z) (q : C.Ready G I k t L H B R d η V x r z)
    (hd : 0 < δ) (lo : t*(-log t)/2 ≤ U) (bn : 0 ≤ B) :
    outerCurv δ U*(C.S.pathSlope G I t k (x+r) C.v (C.first 0)-C.rate G I t k*x)^2 ≤
      C.S.arcError V L D B ∧
    outerCurv δ U*(C.slope G I t k Y Z 0-C.rate G I t k*(d*x))^2 ≤ C.S.arcError V L D B := by
  rw [(C.patchPath g tp small late vp dy dz q).2.2,eq]
  have hw := q.arc
  unfold ScaleData.SmoothArc at hw
  have h := hw.self_of_nhds
  rw [q.base] at h
  have wp (i) := (h i).1
  have wv (i) := (h i).2.2.2.2.2.2.2.2
  have low : C.S.x k ≤ t :=
    (Finset.single_le_sum (fun j _ => (C.S.pos j).le) (Finset.mem_univ k)).trans_eq q.mass
  have v (i) : (C.v i)^2 ≤ B*C.S.b i := by
    by_cases j : i ∈ C.group
    · exact q.m.donor i j
    rw [q.out i j]; simpa using! mul_nonneg bn (q.bp i).le
  have u (i) : (C.other i)^2 ≤ B*C.S.b i := by
    by_cases j : i ∈ C.group
    · exact q.m'.donor i j
    unfold other
    rw [q.out i j,mul_zero]; simpa using! mul_nonneg bn (q.bp i).le
  exact ⟨C.S.arcResidual g I tp small.le (by linarith) bn q.bp C.v v k low x r q.m.residual
      hd lo q.upper vp _ wp wv (fun i => (h i).2.2.2.2.1) (fun i o => ((h i).2.2.2.2.2.2.2.1 o).1),
    C.S.arcResidual g I tp small.le (by linarith) bn q.bp C.other u k low (d*x) z q.m'.residual
      hd lo q.upper vp _ wp wv (fun i => (h i).2.2.2.2.2.1) (fun i o => ((h i).2.2.2.2.2.2.2.1 o).2)⟩

end SpatialBarrier.Frame.PatchArc

end

/-! ### PatchRange -/

section

open Real Set
namespace SpatialBarrier.Frame.PatchArc

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (C : ∀ i, PatchArc n (ι i)) {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {t u : ℝ} {k : Fin n} {p : J → ℝ → ℝ}

noncomputable def meanRate (p : J → ℝ → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (t : ℝ) (k : Fin n) := ∑ i, p i 0*(C i).rate G I t k

theorem patchRange (Y : ℝ → ℝ) (c : J → ℝ) (up : 0 < u) (ut : u ≤ t) (late : 2 ≤ -log t)
    (hp : ∀ i, 0 ≤ p i 0) (norm : ∑ i, p i 0 = 1)
    (base : ∀ i, (C i).w 0 = (C i).S.w)
    (good : ∀ i, GoodSlice ((C i).S.selectedStep G I t k) t u (c i)) :
    mixValue p (fun i => (C i).value G I t k Y) 0 ∈ Icc (t*(-log t)/2) (11*t*(-log t)) ∧
    -log u/2 ≤ meanRate C p G I t k ∧
    ∀ i, (C i).value G I t k Y 0 ∈ Icc (t*(-log t)/2) (11*t*(-log t)) ∧
      |(C i).rate G I t k| ≤ 14*meanRate C p G I t k ∧
      u/2*|(C i).rate G I t k| ≤ 7*(t*(-log t)/2) := by
  have f (i) : (C i).value G I t k Y 0 ∈ Icc (t*(-log t)/2) (11*t*(-log t)) := by
    unfold value
    simp only [sub_self,add_zero,zero_mul,stepPoint,zero_smul,base i]
    have j := (good i).1.1
    rw [(C i).S.stepZero] at j
    exact j
  have h (i) : -log u/2 ≤ (C i).rate G I t k := (good i).1.2.2.1
  have lower (x : J → ℝ) (a : ℝ) (b : ∀ i, a ≤ x i) : a ≤ ∑ i, p i 0*x i := by
    have j := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (b i) (hp i)
    rwa [← Finset.sum_mul,norm,one_mul] at j
  have m := lower (fun i => (C i).rate G I t k) _ h
  refine ⟨⟨lower _ _ (fun i => (f i).1),?_⟩,m,fun i => ⟨f i,?_⟩⟩
  · have j := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (f i).2 (hp i)
    rw [← Finset.sum_mul,norm,one_mul] at j
    exact j
  have l := log_le_log up ut
  have z : (C i).rate G I t k ≤ 7*(-log u) := (good i).2
  rw [abs_of_nonneg (show 0 ≤ (C i).rate G I t k by linarith [h i])]
  have j := log_le_sub_one_of_pos (div_pos (up.trans_le ut) up)
  rw [log_div (up.trans_le ut).ne' up.ne',le_sub_iff_add_le,le_div_iff₀ up] at j
  unfold meanRate
  exact ⟨by linarith,by linarith only [mul_le_mul_of_nonneg_left z up.le,j,
    mul_le_mul_of_nonneg_left late (sub_nonneg.mpr ut),ut]⟩

end SpatialBarrier.Frame.PatchArc

end

/-! ### PatchMix -/

section

open Real Set
namespace SpatialBarrier.Frame.PatchArc

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (C : ∀ i, PatchArc n (ι i))
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {k : Fin n}
    {Y Z : ℝ → ℝ} {t L D H M u δ B R d η V x r z l : ℝ}

noncomputable def bill (L B η R D V : ℝ) :=
  mixLoss (fun i => (C i).loss L B η R D V)
    (fun i => patchLoss ((C i).S.arcError V L D B) V R) R +
  R*mixError (fun i => (C i).S.arcError V L D B) (fun _ => V)

theorem patchMix (p b : J → ℝ → ℝ) (a e c : J → ℝ)
    (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (late : 2 ≤ -log t) (vp : 0 ≤ V) (dy : HasDerivAt Y (x+r) 0)
    (dz : HasDerivAt Z l 0) (eq : Z 0 = d*x+z)
    (q : ∀ i, (C i).Ready G I k t L H B R d η V x r z)
    (hd : 0 < δ) (rp : 1 ≤ R) (dr : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (ep : 0 < η) (pay : 128*η*R*(1+R^2) ≤ 1) (bn : 0 ≤ B)
    (up : 0 < u) (ut : u ≤ t) (same : ∀ i, (C i).S.x k = u)
    (hp : ∀ i, 0 ≤ p i 0) (norm : ∑ i, p i 0 = 1)
    (good : ∀ i, GoodSlice ((C i).S.selectedStep G I t k) t u (c i))
    (dp : ∀ i, HasDerivAt (p i) (a i) 0) (db : ∀ i, HasDerivAt (b i) (e i) 0)
    (v : ∀ i, |a i| ≤ V ∧ |b i 0| ≤ V ∧ |e i| ≤ V)
    (vl : |l| ≤ V*(|x|+u/2)) :
    RightFloor (fun h => -outerWeight δ (mixValue p (fun i => (C i).value G I t k Y) h)*
      mixSlope p b (fun i => (C i).value G I t k Y) (fun i => (C i).slope G I t k Y Z) h) 0
      (outerCurv δ (mixValue p (fun i => (C i).value G I t k Y) 0)*d*
        (meanRate C p G I t k*x)^2/4-bill C L B η R D V) := by
  let F := fun i => (C i).value G I t k Y
  let P := fun i => (C i).slope G I t k Y Z
  let U := mixValue p F 0
  let y := fun i => (C i).S.pathSlope G I t k (x+r) (C i).v ((C i).first 0)
  obtain ⟨⟨lo,hi⟩,low,range⟩ := patchRange C Y c up ut late hp norm (fun i => (q i).base) good
  have lp : 0 < -log t := by linarith
  have pos : 0 < U := lt_of_lt_of_le (by positivity : 0 < t*(-log t)/2) lo
  have path (i) := (C i).patchPath g tp small late vp dy dz (q i)
  have res (i) := (C i).patchResidual g tp small late vp dy dz eq (q i) hd lo bn
  refine movingMixture (l := l) (u := u/2) (x := x) (A := meanRate C p G I t k)
    p b F P a e y (fun i => (C i).rate G I t k) (fun i => (C i).loss L B η R D V)
    (fun i => (C i).S.arcError V L D B) (fun _ => V) hd pos rfl hp norm dp db
    (fun i => (path i).1) (fun i => (path i).2.1) ?_ dr rp
    (fun i => (res i).1) (fun i => (res i).2) rfl (fun i => (range i).2.1)
    (fun i => (range i).2.2) lo ?_ (fun i => ⟨(v i).1,(v i).2.1,(v i).2.2,vl⟩)
  · intro i
    have j := (C i).patchPaid g tp small late vp dy dz eq (q i) hd lo hi rp dr ep pay
      (a := meanRate C p G I t k) (by rw [same]; exact low) bn
    exact j
  · intro i
    exact ⟨(show 0 ≤ t*(-log t)/2 by positivity).trans (range i).1.1,
      (range i).1.2.trans (by linarith only [lo])⟩

end SpatialBarrier.Frame.PatchArc

end

/-! ### PatchLocal -/

section

open Real Set
namespace SpatialBarrier.Frame.PatchArc

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (C : ∀ i, PatchArc n (ι i))
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {k : Fin n}
    {Y Z : ℝ → ℝ} {t L D H M u δ B R d η V x r z l : ℝ}

noncomputable def localBill (L B η R D V T δ : ℝ) :=
  localizedLoss R T (mixError (fun i => (C i).S.arcError V L D B) (fun _ => V))
    (bill C L B η R D V) δ

theorem patchLocal (p b : J → ℝ → ℝ) (a e c : J → ℝ)
    (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (late : 2 ≤ -log t) (vp : 0 ≤ V) (dy : HasDerivAt Y (x+r) 0)
    (dz : HasDerivAt Z l 0) (eq : Z 0 = d*x+z)
    (q : ∀ i, (C i).Ready G I k t L H B R d η V x r z)
    (hd : 0 < δ) (rp : 1 ≤ R) (dr : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (ep : 0 < η) (pay : 128*η*R*(1+R^2) ≤ 1) (bn : 0 ≤ B)
    (up : 0 < u) (ut : u ≤ t) (same : ∀ i, (C i).S.x k = u)
    (hp : ∀ i, 0 ≤ p i 0) (norm : ∑ i, p i 0 = 1)
    (good : ∀ i, GoodSlice ((C i).S.selectedStep G I t k) t u (c i))
    (dp : ∀ i, HasDerivAt (p i) (a i) 0) (db : ∀ i, HasDerivAt (b i) (e i) 0)
    (v : ∀ i, |a i| ≤ V ∧ |b i 0| ≤ V ∧ |e i| ≤ V)
    (vl : |l| ≤ V*(|x|+u/2))
    {χ ψ : ℝ → ℝ} {α β T : ℝ} (du : δ ≤ 1)
    (dc : HasDerivAt χ α 0) (ds : HasDerivAt ψ β 0)
    (cp : 0 ≤ χ 0) (cu : χ 0 ≤ T)
    (ba : |α| ≤ T*√(χ 0)) (bs : |ψ 0| ≤ T*√(χ 0))
    (aa : |α| ≤ T) (as' : |ψ 0| ≤ T) (ab : |β| ≤ T) :
    RightFloor (fun h => χ h*(-outerWeight δ (mixValue p (fun i => (C i).value G I t k Y) h)*
      mixSlope p b (fun i => (C i).value G I t k Y) (fun i => (C i).slope G I t k Y Z) h)+
      ψ h*outer δ (mixValue p (fun i => (C i).value G I t k Y) h)) 0
      (-localBill C L B η R D V T δ) := by
  let F := fun i => (C i).value G I t k Y
  let P := fun i => (C i).slope G I t k Y Z
  let U := mixValue p F 0
  let y := fun i => (C i).S.pathSlope G I t k (x+r) (C i).v ((C i).first 0)
  obtain ⟨⟨lo,hi⟩,low,range⟩ := patchRange C Y c up ut late hp norm (fun i => (q i).base) good
  have lp : 0 < -log t := by linarith
  have pos : 0 < U := lt_of_lt_of_le (by positivity : 0 < t*(-log t)/2) lo
  have path (i) := (C i).patchPath g tp small late vp dy dz (q i)
  have res (i) := (C i).patchResidual g tp small late vp dy dz eq (q i) hd lo bn
  have h := patchMix C p b a e c g tp small late vp dy dz eq q hd rp dr ep pay bn up ut same
    hp norm good dp db v vl
  have fu : U ≤ 11 := by
    have j := log_le_sub_one_of_pos (inv_pos.mpr tp)
    rw [log_inv,le_sub_iff_add_le,← one_div,le_div_iff₀ tp] at j
    exact hi.trans (by linarith)
  have df (i) : HasDerivAt (F i) (y i) 0 := (path i).1
  have m : HasDerivAt (mixValue p F) (∑ i, (a i*F i 0+p i 0*y i)) 0 :=
    HasDerivAt.fun_sum fun i _ => (dp i).mul (df i)
  have cont : ContinuousAt (mixSlope p b F P) 0 :=
    tendsto_finsetSum _ fun i _ =>
      ((dp i).continuousAt.mul (path i).2.1).add ((db i).continuousAt.mul (df i).continuousAt)
  have qp := (sq_nonneg _).trans (outerBounds hd pos).2.2.2.2
  have f (i) : |√(outerCurv δ U)*F i 0| ≤ 22 :=
    rootRange hd pos ((show 0 ≤ t*(-log t)/2 by positivity).trans (range i).1.1)
      ((range i).1.2.trans (by unfold U F; linarith only [lo]))
  refine RightFloor.localized hd du pos fu m cont h ?_ ?_ dr rp dc ds cp cu ba bs aa as' ab
  · exact mixResidual (fun i => p i 0) a (fun i => F i 0) y (fun i => (C i).rate G I t k)
      _ (fun _ => V) qp hp norm f (fun i => (v i).1) (fun i => (res i).1)
  · have j := mixResidual (fun i => p i 0) (fun i => b i 0) (fun i => F i 0)
      (fun i => P i 0) (fun i => (C i).rate G I t k)
      (fun i => (C i).S.arcError V L D B) (fun _ => V) qp hp norm f
      (fun i => (v i).2.1) (fun i => (res i).2)
    unfold mixSlope meanRate
    rw [mul_left_comm d _ x]
    simpa only [add_comm] using! j

end SpatialBarrier.Frame.PatchArc

end

/-! ### PatchCover -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} {S R : ScaleData n ι}

structure Covers (S R : ScaleData n ι) : Prop where
  slot : R.slot = S.slot
  big : R.B = S.B
  short : R.K = S.K
  denom : R.P = S.P
  weight : R.w ≤ S.w

variable [Fintype ι] {G : (Fin n → ℝ) → ℝ} {L H D t a : ℝ}

theorem Covers.credit (h : S.Covers R) : R.creditBound ≤ S.creditBound := by
  unfold creditBound
  rw [h.big]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.weight i) ((S.kp i).trans (S.big i).le)) (by norm_num)

theorem Covers.load (h : S.Covers R) : R.loadRate ≤ S.loadRate := by
  unfold loadRate
  rw [h.short,h.denom]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (h.weight i) (add_nonneg (S.kp i) (S.pp i).le)

theorem Covers.error (h : S.Covers R) (lp : 0 ≤ L) (hp : 0 ≤ H) (lt : 1 ≤ -log t) :
    R.topError L H t ≤ S.topError L H t := by
  unfold topError
  rw [h.short]
  exact add_le_add (mul_le_mul_of_nonneg_right h.load (by linarith))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Finset.sum_le_sum
      fun i _ => mul_le_mul_of_nonneg_right (h.weight i) (S.kp i)) hp) (Nat.cast_nonneg n))

theorem Covers.reference (h : S.Covers R) (lp : 0 ≤ L) : R.refCost L H ≤ S.refCost L H := by
  unfold refCost
  rw [h.short]
  exact add_le_add (mul_le_mul_of_nonneg_right h.load (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Finset.sum_le_sum
      fun i _ => mul_le_mul_of_nonneg_right (h.weight i) (S.kp i)) (abs_nonneg _))
      (Nat.cast_nonneg n))

theorem Covers.external (h : S.Covers R) (lp : 0 ≤ L) (lt : 1 ≤ -log t)
    (I : Finset (Fin n)) : R.externalCost I L t ≤ S.externalCost I L t := by
  have z : R.capMass I ≤ S.capMass I := by
    unfold capMass
    rw [h.slot,h.big]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (h.weight i) ((S.kp i).trans (S.big i).le)
  have j := sub_nonneg.mpr h.credit
  have k := sub_nonneg.mpr z
  unfold externalCost
  linarith only [j,k,mul_nonneg lp j,mul_nonneg (zero_le_one.trans lt) j,
    mul_nonneg (zero_le_one.trans lt) k]

theorem Covers.curve (h : S.Covers R) (ap : 0 ≤ a) (dp : 0 ≤ D) :
    R.curveCost D a ≤ S.curveCost D a := by
  have e i := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.weight i) (S.kp i)) ap)
    (by norm_num : (0:ℝ) ≤ 2)
  unfold curveCost loadBound
  rw [h.short,h.denom]
  refine mul_le_mul (add_le_add le_rfl (Finset.sum_le_sum fun i _ => e i))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum
      fun i _ => add_le_add (e i) le_rfl)) dp) ?_ ?_
  · exact mul_nonneg dp (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (R.wp i) (S.kp i)) ap))
        (div_nonneg (S.kp i) (S.pp i).le)))
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) ap))

theorem Covers.maxEq (h : S.Covers R) : R.curveMax D = S.curveMax D := by
  simp only [curveMax,curveCost,loadBound,h.short,h.denom,mul_zero]

end SpatialBarrier.Frame.ScaleData

end

/-! ### PatchThreshold -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S R : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {t L H D M : ℝ}

theorem Covers.small (h : S.Covers R) (s : S.SmallScale G H t) : R.SmallScale G H t := by
  obtain ⟨p,u,l,f,z⟩ := s
  refine ⟨p,u,l,?_,?_⟩
  · rw [h.short]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.weight i)
      (mul_nonneg (S.kp i) (by positivity))).trans f
  intro x q mass b a ha v hv hi
  let d := fun i => max (b i) 0
  apply z x q mass d a ha v hv
  apply hi.trans
  intro k
  simp only [cloud,jumpPoint,Pi.zero_apply,Nat.cast_zero,zero_mul,add_zero,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h.slot]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
    (by simp [Pi.single_apply]; split <;> norm_num))
  unfold baseAt basePart shortCap fullCap
  rw [h.big,h.short,h.slot]
  apply le_trans (mul_le_mul_of_nonneg_left
    (min_le_min (min_le_min (le_max_left (b i) 0) le_rfl) le_rfl) (R.wp i))
  exact mul_le_mul_of_nonneg_right (h.weight i)
    (le_min (le_min (le_max_right _ _) (mul_nonneg ((S.kp i).trans (S.big i).le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (S.kp i) (q _).le) ha.1.le))

structure Threshold (S : ScaleData n ι) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (L D H t : ℝ) : Prop where
  scale : S.SmallScale G H t
  late : 2*(1+n+n*L) ≤ -log t
  cost : (L+5)*(S.creditBound+n)*t ≤ 1
  loss : S.topLoss L H t ≤ -log t/2
  start : 704*t*S.topRise I L H t ≤ -log t
  rate : 28160*t*S.loadRate ≤ 1
  lp : L ≤ -log t
  curve : 2*S.curveCost D (2*t) ≤ S.curveMax D
  localPrice : ∀ x ∈ positiveCone (Fin n), ∑ j, x j = t →
    |G x - ideal x| ≤ n*L*‖x‖ ∧ ∀ k, |slopeField G k x+log (x k)| ≤ L

variable {I : Finset (Fin n)}

theorem Covers.threshold (h : S.Covers R) (lp : 0 ≤ L) (dp : 0 ≤ D) (hp : 0 ≤ H)
    (s : S.Threshold G I L D H t) : R.Threshold G I L D H t := by
  have p := s.scale.1
  have e := h.error lp hp s.scale.2.2.1
  refine ⟨h.small s.scale,s.late,?_,?_,?_,?_,s.lp,?_,s.localPrice⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h.credit le_rfl)
      (by positivity : 0 ≤ L+5)) p.le).trans s.cost
  · apply le_trans _ s.loss
    unfold topLoss
    gcongr
    exact h.credit
  · apply le_trans _ s.start
    have a := h.external lp s.scale.2.2.1 I
    unfold topRise
    gcongr
  · exact (mul_le_mul_of_nonneg_left h.load (by positivity : 0 ≤ 28160*t)).trans s.rate
  rw [h.maxEq]
  exact (mul_le_mul_of_nonneg_left (h.curve (by positivity) dp)
    (by norm_num : (0:ℝ) ≤ 2)).trans s.curve

theorem eventuallyThreshold (S : ScaleData n ι) (v : ValidPrice G L D H M)
    (I : Finset (Fin n)) : ∀ᶠ t in 𝓝[>] (0:ℝ), S.Threshold G I L D H t := by
  have cc : Continuous (fun t => 2*S.curveCost D (2*t)) := by unfold curveCost loadBound; fun_prop
  have z : 2*S.curveCost D (2*0) < S.curveMax D := by
    rw [mul_zero]
    exact (le_abs_self _).trans_lt (lt_add_one _)
  filter_upwards [S.smallScale (G := G) (H := H) (v.near.mono fun _ j q => (j q).2.1),
    S.lateCosts I L H,S.cloudTube v.near,logDominates (fun _ => L) continuousAt_const,
    (cc.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds z)]
    with t s a tube l e
  obtain ⟨_,late,cost,loss,start,rate⟩ := a
  refine ⟨s,late,cost,loss,start,rate,l,e.le,?_⟩
  intro x q mass
  obtain ⟨i,_,j⟩ := (tube x q mass).1
  exact ⟨i,j⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### UniformReady -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {t L H D M : ℝ} {I : Finset (Fin n)}

theorem Threshold.good (s : S.Threshold G I L D H t) (g : ValidPrice G L D H M)
    (kp : ∀ i, 0 < S.K i) (x : Fin n → ℝ) (q : x ∈ positiveCone (Fin n))
    (mass : ∑ j, x j = t) (b : ι → ℝ) (u : ∀ i, 0 ≤ b i) (k : Fin n) :
    GoodSlice ((S.input x b q u).selectedStep G I t k) t (x k) (S.curveMax D) := by
  let R := S.input x b q u
  obtain ⟨p,tu,_,_,seg⟩ := s.scale
  obtain ⟨err,price⟩ := s.localPrice x q mass
  have w (a) (ha : a ∈ Icc t (2*t)) (v) (hv : R.x ≤ v) (hi : v ≤ R.cloud a R.x R.b 0) :=
    seg x q mass b a ⟨p.trans_le ha.1,ha.2⟩ v hv hi
  have h := R.selectedQuad p tu k I mass g.lp g.dp g.support g.smooth g.ray g.bound w
  have z := R.numeratorRange doubleSupport p tu mass I g.lp g.ray g.bound err s.late s.cost
  have j := R.selectedReady p tu k I mass g.lp g.dp g.support g.smooth g.ray g.bound w
    kp err (price k) s.late s.cost s.loss s.start s.rate
  refine ⟨⟨?_,h.1,j.2.1,?_⟩,R.selectedUpper p tu k I mass g.lp g.dp g.support g.smooth
    g.ray g.bound w (price k) s.lp s.start s.rate⟩
  · rw [R.stepZero]
    exact z
  have r : R.rise k I L H t ≤ -log (x k)/(704*t) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact R.riseSmall tu k I mass s.start s.rate
  have a : R.swing D t k ≤ S.curveMax D / x k := by
    change S.curveCost D (2*t)/(x k/2) ≤ _
    rw [show S.curveCost D (2*t)/(x k/2) = 2*S.curveCost D (2*t)/x k by ring]
    exact div_le_div_of_nonneg_right s.curve (q k).le
  exact h.2.mono fun _ hz => ⟨(neg_le_neg (add_le_add a r)).trans hz.1,hz.2.trans r⟩

end SpatialBarrier.Frame.ScaleData

namespace SpatialBarrier.Frame.OutputSlot
open ScaleData
variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {G : (Fin n → ℝ) → ℝ} {L D H A M β : ℝ}

theorem uniformReady (S : ∀ i, ScaleData n (ι i))
    (I : Finset (Fin n)) (v : ValidPrice G L D H M) (hp : 0 ≤ H)
    (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ∀ (R : ∀ i, ScaleData n (ι i)), (∀ i, (S i).Covers (R i)) →
      ∀ (U : OutputSlot R A β) (a d : ℝ), 0 < a → U.total d < ε → U.Ready G I D H a d := by
  have e := eventually_all.mpr fun i => eventuallyThreshold (S i) v I
  obtain ⟨ε,ep,z⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  refine ⟨ε,ep,?_⟩
  intro R cov U a d p h
  have j (x) (xp : 0 < x) (l : U.total x < ε) (i) :=
    (cov i).threshold v.lp v.dp hp
      (z (show U.total x ∈ Ioo 0 ε from ⟨U.totalPos xp,l⟩) i)
  have m (x) (hx : x ∈ Icc a d) : U.total x < ε :=
    lt_of_le_of_lt (add_le_add le_rfl hx.2) h
  refine ⟨?_,fun x hx i => (j x (p.trans_le hx.1) (m x hx) i).scale⟩
  intro x hx
  have f : Continuous U.total := by unfold total; fun_prop
  filter_upwards [lt_mem_nhds (p.trans_le hx.1),
    f.continuousAt.eventually (gt_mem_nhds (m x hx))] with y yp l
  have q := U.atPos yp
  have mass := U.atMass y
  have le : y ≤ U.total y := by
    rw [← mass]
    exact (U.atSlot y).symm.le.trans (Finset.single_le_sum (fun k _ => (q k).le)
      (Finset.mem_univ U.k))
  have i : Nonempty J := by
    by_contra! empty
    have w := U.wm
    simp at w
  obtain ⟨i⟩ := i
  refine ⟨yp,le,(j y yp l i).scale.2.2.1,?_⟩
  unfold line
  rw [mixTranslate R I U.x U.b U.k U.w y q U.bp]
  have g (i) := (j y yp l i).good v (by rw [(cov i).short]; exact kp i)
    _ q mass (U.b i) (U.bp i) U.k
  have b := goodMean U.wp U.wm g
  rw [U.atSlot] at b
  exact b

end SpatialBarrier.Frame.OutputSlot

end

/-! ### BillPath -/

section

open Real Set
namespace SpatialBarrier.Frame.PatchArc
open ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)

noncomputable def replay (k : Fin n) (w : ι → ℝ) : PatchArc n ι where
  S := {S with w := fun i => max 0 (w i),wp := fun _ => le_max_left _ _}
  v := 0
  diff := 0
  w := 0
  first := 0
  second := 0
  group := Finset.univ.filter (fun i => S.slot i = k)

theorem continuousLoss (k : Fin n) (L B η R D V : ℝ) :
    Continuous (fun w => (replay S k w).loss L B η R D V) := by
  have j : ∀ w, (replay S k w).S.arcLoss V L D (4*B+1) = S.arcLoss V L D (4*B+1) :=
    fun _ => rfl
  simp only [loss,j]
  simp only [rowLoss,principalCost,rowCost,yCost,allMoves,moveCost,rowLoad,
    scaleLoss,extraRate,crossRate,replay]
  fun_prop (disch := first | assumption | exact (S.pp _).ne')

theorem continuousError (k : Fin n) (L B D V : ℝ) :
    Continuous (fun w => (replay S k w).S.arcError V L D B) := by
  have j : ∀ w, (replay S k w).S.weightRate V L D = S.weightRate V L D := fun _ => rfl
  simp only [arcError,j]
  simp only [extraRate,crossRate,replay]
  fun_prop

theorem lossEq (k : Fin n) (C : PatchArc n ι) (h : S.Covers C.S)
    (s : ∀ i, i ∈ C.group ↔ C.S.slot i = k) (L B η R D V : ℝ) :
    C.loss L B η R D V = (replay S k C.S.w).loss L B η R D V ∧
    C.S.arcError V L D B = (replay S k C.S.w).S.arcError V L D B := by
  have e : C.group = (replay S k C.S.w).group := by
    ext i
    simp [replay,s,h.slot]
  have f : (replay S k C.S.w).S.w = C.S.w := funext fun i => max_eq_right (C.S.wp i)
  have a : C.S.arcLoss V L D (4*B+1) = (replay S k C.S.w).S.arcLoss V L D (4*B+1) := by
    simp only [arcLoss,residentRate,weightCost,externalRate,ownRate,velocityRate,bonusRate,
      donorDriftRate,flowRate,mixedRate,driftRate,driftMass,fluxRate,h.big,h.short,h.denom]
    rfl
  have b : C.S.weightRate V L D = (replay S k C.S.w).S.weightRate V L D := by
    simp only [weightRate,velocityRate,bonusRate,fluxRate,h.big,h.short,h.denom]
    rfl
  simp only [loss,e,a,rowLoss,principalCost,rowCost,yCost,allMoves,moveCost,rowLoad,
    scaleLoss,arcError,b,extraRate,crossRate,f,h.big,h.short,h.denom]
  exact ⟨rfl,rfl⟩

end SpatialBarrier.Frame.PatchArc

end

/-! ### UniformBill -/

section

open Real Set
namespace SpatialBarrier.Frame.PatchArc

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i))

noncomputable def budget (k : Fin n) (L B η R D V T : ℝ) (w : ∀ i, ι i → ℝ) :=
  localBill (fun i => replay (S i) k (w i)) L B η R D V T 1

theorem continuousBudget (k : Fin n) (L B η R D V T : ℝ) :
    Continuous (budget S k L B η R D V T) := by
  have a (i : J) : Continuous (fun w : ∀ i, ι i → ℝ =>
      (replay (S i) k (w i)).loss L B η R D V) :=
    (continuousLoss (S i) k L B η R D V).comp (continuous_apply i)
  have b (i : J) : Continuous (fun w : ∀ i, ι i → ℝ =>
      (replay (S i) k (w i)).S.arcError V L D B) :=
    (continuousError (S i) k L B D V).comp (continuous_apply i)
  unfold budget localBill localizedLoss bill mixLoss patchLoss patchRate mixError
  fun_prop

theorem uniformBill (k : Fin n) (L B η R D V T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ∀ i, PatchArc n (ι i)), (∀ i, (S i).Covers (C i).S) →
      (∀ i j, j ∈ (C i).group ↔ (C i).S.slot j = k) →
      ∀ δ, localBill C L B η R D V T δ ≤ K*(1+|log δ|) := by
  let F := budget S k L B η R D V T
  obtain ⟨A,h⟩ := (isCompact_Icc (a := (0 : ∀ i, ι i → ℝ)) (b := fun i => (S i).w)).exists_bound_of_continuousOn
    (f := F) (continuousBudget S k L B η R D V T).continuousOn
  refine ⟨|A|+|T|,by positivity,?_⟩
  intro C cov slot δ
  let w := fun i => (C i).S.w
  have m := h w ⟨fun i => (C i).S.wp,fun i => (cov i).weight⟩
  rw [Real.norm_eq_abs] at m
  have j i := lossEq (S i) k (C i) (cov i) (slot i) L B η R D V
  have e : localBill C L B η R D V T δ = F w + T*|log δ| := by
    simp only [F,budget,localBill,localizedLoss,bill,mixLoss,patchLoss,patchRate,mixError,
      fun i => (j i).1,fun i => (j i).2,w,log_one,abs_zero]
    ring
  rw [e]
  linarith only [(le_abs_self _).trans (m.trans (le_abs_self A)),abs_nonneg T,
    mul_nonneg (abs_nonneg A) (abs_nonneg (log δ)),
    mul_le_mul_of_nonneg_right (le_abs_self T) (abs_nonneg (log δ))]

end SpatialBarrier.Frame.PatchArc

end

/-! ### SafeCover -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {S R : ScaleData n ι}
    {G : (Fin n → ℝ) → ℝ} {t L H D M η : ℝ}

theorem Covers.safe (h : S.Covers R) (p : 0 < t) (s : S.SafeCloud G H t) :
    R.SafeCloud G H t := by
  intro x q mass b a ha v hv hi
  let d := fun i => max (b i) 0
  apply s x q mass d a ha v hv
  apply hi.trans
  intro k
  simp only [cloud,jumpPoint,Pi.zero_apply,Nat.cast_zero,zero_mul,add_zero,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h.slot]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
    (by simp [Pi.single_apply]; split <;> norm_num))
  unfold baseAt basePart shortCap fullCap
  rw [h.big,h.short,h.slot]
  apply le_trans (mul_le_mul_of_nonneg_left
    (min_le_min (min_le_min (le_max_left (b i) 0) le_rfl) le_rfl) (R.wp i))
  exact mul_le_mul_of_nonneg_right (h.weight i)
    (le_min (le_min (le_max_right _ _) (mul_nonneg ((S.kp i).trans (S.big i).le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (S.kp i) (q _).le) (le_trans (by positivity) ha.1)))

theorem uniformSmall (S : ScaleData n ι) (I : Finset (Fin n)) (g : ValidPrice G L D H M)
    (hp : 0 ≤ H) (ep : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ R, S.Covers R →
      R.Threshold G I L D H t ∧ R.SafeCloud G H t ∧
      1760*R.refCost L H*t+286/(-log t) ≤ η ∧ R.externalCost I L t ≤ 5/t := by
  have j : Continuous (fun t => 1760*S.refCost L H*t) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,eventuallyThreshold S g I,S.safeSmall g,S.externalLate I L,
    logDominates (fun _ => (1:ℝ)) continuousAt_const,
    logDominates (fun _ => 572/η) continuousAt_const,
    (j.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (show 1760*S.refCost L H*0 < η/2 by simpa using! half_pos ep))]
    with t pt th a b l z y
  change 0 < t at pt
  intro R h
  refine ⟨h.threshold g.lp g.dp hp th,h.safe pt a,?_,(h.external g.lp l I).trans b⟩
  have m : 286/(-log t) ≤ η/2 := by
    rw [div_le_iff₀ (by linarith : 0 < -log t)]
    linarith only [(div_le_iff₀ ep).mp z]
  change 1760*S.refCost L H*t < η/2 at y
  linarith only [y,m,mul_le_mul_of_nonneg_right (h.reference (H := H) g.lp) pt.le]

end SpatialBarrier.Frame.ScaleData

end

/-! ### UniformLocal -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.PatchArc

structure Physical {n : ℕ} {ι : Type*} [Fintype ι] (C : PatchArc n ι)
    (k : Fin n) (t B R d V x r z : ℝ) : Prop where
  bp : ∀ i, 0 < C.S.b i
  mass : ∑ i, C.S.x i = t
  arc : C.S.SmoothArc k V C.w C.first C.second
  base : C.w 0 = C.S.w
  slot : ∀ i, i ∈ C.group ↔ C.S.slot i = k
  out : ∀ i, i ∉ C.group → C.v i = 0
  diff : ∀ i, 0 < C.diff i ∧ 1 ≤ R*C.diff i ∧ C.diff i ≤ R
  m : C.S.Motion C.group k t B x r C.v
  m' : C.S.Motion C.group k t B (d*x) z C.other

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M B R V : ℝ}

theorem uniformLocal (g : ValidPrice G L D H M) (I : Finset (Fin n)) (k : Fin n)
    (hp' : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j)
    (rp : 1 ≤ R) (bn : 0 ≤ B) (vp : 0 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (C : ∀ i, PatchArc n (ι i))
      (p b : J → ℝ → ℝ) (a e : J → ℝ) (Y Z χ ψ : ℝ → ℝ)
      (x r z l d δ u α β : ℝ),
      (∀ i, (S i).Covers (C i).S) → (∀ i, (C i).Physical k t B R d V x r z) →
      HasDerivAt Y (x+r) 0 → HasDerivAt Z l 0 → Z 0 = d*x+z →
      0 < δ → δ ≤ 1 → (0 < d ∧ 1 ≤ R*d ∧ d ≤ R) →
      0 < u → u ≤ t → (∀ i, (C i).S.x k = u) →
      (∀ i, 0 ≤ p i 0) → (∑ i, p i 0) = 1 →
      (∀ i, HasDerivAt (p i) (a i) 0) → (∀ i, HasDerivAt (b i) (e i) 0) →
      (∀ i, |a i| ≤ V ∧ |b i 0| ≤ V ∧ |e i| ≤ V) → |l| ≤ V*(|x|+u/2) →
      HasDerivAt χ α 0 → HasDerivAt ψ β 0 → 0 ≤ χ 0 → χ 0 ≤ T →
      |α| ≤ T*√(χ 0) → |ψ 0| ≤ T*√(χ 0) → |α| ≤ T → |ψ 0| ≤ T → |β| ≤ T →
    RightFloor (fun h => χ h*(-outerWeight δ (mixValue p (fun i => (C i).value G I t k Y) h)*
      mixSlope p b (fun i => (C i).value G I t k Y) (fun i => (C i).slope G I t k Y Z) h)+
      ψ h*outer δ (mixValue p (fun i => (C i).value G I t k Y) h)) 0
      (-(K*(1+|log δ|))) := by
  have rr : 0 < R := by linarith
  let η := 1/(128*R*(1+R^2))
  have ep : 0 < η := by unfold η; positivity
  have pay : 128*η*R*(1+R^2) ≤ 1 := by
    unfold η
    exact le_of_eq (by field_simp)
  obtain ⟨K,kn,m⟩ := uniformBill S k L B η R D V T
  refine ⟨K,kn,?_⟩
  filter_upwards [self_mem_nhdsWithin,logDominates (fun _ => (2:ℝ)) continuousAt_const,
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1/2).filter_mono
      nhdsWithin_le_nhds,eventually_all.mpr (fun i => (S i).uniformSmall I g hp' ep)]
    with t pt late small hs
  change 0 < t at pt
  intro C p b a e Y Z χ ψ x r z l d δ u α β cov q dy dz eq hd du dr up ut same hp norm dp db v vl dc ds cp cu ba bs aa ab ac
  have pos i : ∀ j, 0 < (C i).S.K j := by rw [(cov i).short]; exact kp i
  have h i := hs i _ (cov i)
  have good i : GoodSlice ((C i).S.selectedStep G I t k) t u ((C i).S.curveMax D) := by
    rw [← same i]
    exact (h i).1.good g (pos i) _ (C i).S.pos (q i).mass _ (C i).S.bp k
  have ready i : (C i).Ready G I k t L H B R d η V x r z := by
    have j := q i
    have f := good i
    refine ⟨j.bp,j.mass,(h i).2.1,j.arc,j.base,(h i).2.2.1,(h i).2.2.2,?_,
      j.slot,j.out,pos i,j.diff,j.m,j.m'⟩
    unfold rate
    rw [same i,abs_of_nonneg (le_trans (by linarith [log_le_log up ut] : 0 ≤ -log u/2) f.1.2.2.1)]
    exact f.2
  exact (patchLocal C p b a e _ g pt (by linarith) late vp dy dz eq ready hd rp dr ep pay bn up ut
    same hp norm good dp db v vl du dc ds cp cu ba bs aa ab ac).weaken
    (neg_le_neg (m C cov (fun i => (q i).slot) δ))

end SpatialBarrier.Frame.PatchArc

end

/-! ### ShiftVelocity -/

section

open Real
namespace SpatialBarrier.Frame

variable {V A m u τ ξ d a b c t : ℝ}

theorem shiftMember (vp : 1 ≤ V) (lo : 1 ≤ A) (hi : A ≤ V)
    (mp : 0 ≤ m) (tp : 0 < τ) (near : |u-m| ≤ τ/(4*V)) :
    0 < u*A+τ ∧ m ≤ u*A+τ ∧ |u| ≤ u*A+τ := by
  have v : 0 < V := by linarith
  have j := (le_div_iff₀ (by positivity : 0 < 4*V)).mp near
  have h := mul_le_mul_of_nonneg_left hi (abs_nonneg (u-m))
  have r := mul_le_mul_of_nonneg_left lo mp
  have z := mul_le_mul_of_nonneg_right (neg_le_abs (u-m)) (by linarith : 0 ≤ A)
  have p : m+3*τ/4 ≤ u*A+τ := by linarith only [j,h,r,z]
  have l := mul_le_mul_of_nonneg_left vp (abs_nonneg (u-m))
  exact ⟨by linarith,by linarith,abs_le.mpr
    ⟨by linarith [neg_le_abs (u-m)],by linarith [le_abs_self (u-m)]⟩⟩

theorem memberSpeed (vp : 1 ≤ V) (lo : 1 ≤ A) (hi : A ≤ V)
    (mp : 0 ≤ m) (tp : 0 < τ) (near : |u-m| ≤ τ/(4*V))
    (speed : ξ^2 ≤ 4*m) (dd : |d| ≤ V) :
    (d*(ξ*A))^2 ≤ 4*V^4*(u*A+τ) := by
  have h := shiftMember vp lo hi mp tp near
  have ap : 0 ≤ A := by linarith
  have v := pow_le_pow_left₀ (abs_nonneg d) dd 2
  rw [sq_abs] at v
  have e := mul_le_mul v (pow_le_pow_left₀ ap hi 2) (sq_nonneg _) (sq_nonneg _)
  have j := mul_le_mul e (speed.trans (mul_le_mul_of_nonneg_left h.2.1 (by norm_num)))
    (sq_nonneg _) (by positivity)
  linarith only [j]

theorem memberResidual (vp : 1 ≤ V) (yt : u*A+τ ≤ t)
    (yp : 0 ≤ u*A+τ) (up : |u| ≤ u*A+τ) (ab : |a| ≤ V) :
    (u*a)^2 ≤ 4*V^4*t*(u*A+τ) := by
  have v : 0 ≤ V := by linarith
  have p := pow_le_pow_left₀ (abs_nonneg u) up 2
  have q := pow_le_pow_left₀ (abs_nonneg a) ab 2
  rw [sq_abs] at p q
  have j : V^2 ≤ 4*V^4 := by
    have h := pow_le_pow_right₀ vp (by decide : 2 ≤ 4)
    linarith [sq_nonneg (V^2)]
  rw [mul_pow]
  exact (mul_le_mul p (q.trans j) (sq_nonneg _) (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right yt (mul_nonneg (by positivity : 0 ≤ V^4) yp)])

theorem memberAcceleration (vp : 1 ≤ V) (lo : 1 ≤ A) (up : |u| ≤ u*A+τ)
    (dd : |d| ≤ V) (ab : |a| ≤ V) (bb : |b| ≤ V) (cb : |c| ≤ V) :
    |d*ξ*a+(ξ*b+u*c)| ≤ (V+1)*V*(|ξ*A|+(u*A+τ)/2) := by
  have v : 0 ≤ V := by linarith
  have xp : |ξ| ≤ |ξ*A| := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < A)]
    exact le_mul_of_one_le_right (abs_nonneg _) lo
  have j := mul_le_mul (mul_le_mul dd xp (abs_nonneg _) v) ab (abs_nonneg _) (by positivity)
  rw [← abs_mul,← abs_mul] at j
  have k := mul_le_mul xp bb (abs_nonneg _) (abs_nonneg _)
  have l := mul_le_mul up cb (abs_nonneg _) ((abs_nonneg _).trans up)
  rw [← abs_mul] at k l
  have y := mul_le_mul_of_nonneg_right vp (mul_nonneg v ((abs_nonneg _).trans up))
  linarith only [j,k,l,y,abs_add_le (d*ξ*a) (ξ*b+u*c),abs_add_le (ξ*b) (u*c)]

end SpatialBarrier.Frame

end

/-! ### MemberLine -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame

structure MemberLine where
  center : ℝ
  u : ℝ
  speed : ℝ
  diff : ℝ
  shift : ℝ
  invProb : ℝ → ℝ
  cross : ℝ → ℝ

namespace MemberLine

variable (A : MemberLine) {t V : ℝ}

noncomputable def input (h : ℝ) := (A.u+h*A.speed)*A.invProb h+A.shift
noncomputable def velocity (h : ℝ) :=
  A.diff*A.speed*A.invProb h+(A.u+h*A.speed)*A.cross h
noncomputable def x := A.speed*A.invProb 0
noncomputable def r := A.u*deriv A.invProb 0
noncomputable def z := A.u*A.cross 0
noncomputable def acceleration := A.diff*A.speed*deriv A.invProb 0+
  (A.speed*A.cross 0+A.u*deriv A.cross 0)

structure Admissible (V : ℝ) : Prop where
  mp : 0 ≤ A.center
  tp : 0 < A.shift
  near : |A.u-A.center| ≤ A.shift/(4*V)
  root : A.speed^2 ≤ 4*A.center
  dd : |A.diff| ≤ V
  lo : 1 ≤ A.invProb 0
  hi : A.invProb 0 ≤ V
  da : DifferentiableAt ℝ A.invProb 0
  db : DifferentiableAt ℝ A.cross 0
  av : |deriv A.invProb 0| ≤ V
  bv : |A.cross 0| ≤ V
  cv : |deriv A.cross 0| ≤ V

theorem derivatives (q : A.Admissible V) :
    HasDerivAt A.input (A.x+A.r) 0 ∧ HasDerivAt A.velocity A.acceleration 0 ∧
    A.velocity 0 = A.diff*A.x+A.z := by
  have h : HasDerivAt (fun r => A.u+r*A.speed) A.speed 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const A.speed).const_add A.u)
  refine ⟨?_,?_,?_⟩
  · unfold input
    simpa [x,r,Pi.mul_def] using! ((h.mul q.da.hasDerivAt).add_const A.shift)
  · simpa [velocity,acceleration,Pi.add_def,Pi.mul_def] using!
      ((q.da.hasDerivAt.const_mul (A.diff*A.speed)).add (h.mul q.db.hasDerivAt))
  simp [velocity,x,z,mul_assoc]

theorem motion (vp : 1 ≤ V) (q : A.Admissible V) (m : A.input 0 ≤ t) :
    0 < A.input 0 ∧ A.x^2 ≤ 4*V^4*A.input 0 ∧
    (A.diff*A.x)^2 ≤ 4*V^4*A.input 0 ∧
    A.r^2 ≤ 4*V^4*t*A.input 0 ∧ A.z^2 ≤ 4*V^4*t*A.input 0 ∧
    |A.acceleration| ≤ (V+1)*V*(|A.x|+A.input 0/2) := by
  have j := shiftMember vp q.lo q.hi q.mp q.tp q.near
  have h {d : ℝ} (b : |d| ≤ V) := memberSpeed vp q.lo q.hi q.mp q.tp q.near q.root b
  simp only [input,zero_mul,add_zero] at m ⊢
  have f {a : ℝ} (b : |a| ≤ V) := memberResidual vp m j.1.le j.2.2 b
  exact ⟨j.1,by simpa [x] using! h (d := 1) (by simpa using! vp),h q.dd,f q.av,f q.bv,
    memberAcceleration vp q.lo j.2.2 q.dd q.av q.bv q.cv⟩

end MemberLine
end SpatialBarrier.Frame

end

/-! ### ShiftedPhysical -/

section

open Real
namespace SpatialBarrier.Frame.PatchArc

variable {n : ℕ} {ι : Type*} [Fintype ι] (C : PatchArc n ι) (A : MemberLine)
    {V t : ℝ} {k : Fin n}

theorem shiftedPhysical (vp : 1 ≤ V) (q : A.Admissible V)
    (same : C.S.x k = A.input 0) (mass : ∑ i, C.S.x i = t)
    (arc : C.S.SmoothArc k ((V+1)*V) C.w C.first C.second) (base : C.w 0 = C.S.w)
    (slot : ∀ i, i ∈ C.group ↔ C.S.slot i = k)
    (out : ∀ i, i ∉ C.group → C.v i = 0)
    (diff : ∀ i, 0 < C.diff i ∧ 1 ≤ V*C.diff i ∧ C.diff i ≤ V)
    (m : ι → ℝ) (mp : ∀ i, 0 ≤ m i) (root : ∀ i, (C.v i)^2 ≤ 4*m i)
    (near : ∀ i, |C.S.b i-A.shift-m i| ≤ A.shift/(4*V)) :
    C.Physical k t (4*V^4) V A.diff ((V+1)*V) A.x A.r A.z := by
  have le : A.input 0 ≤ t := same.symm.le.trans ((Finset.single_le_sum
    (fun j _ => (C.S.pos j).le) (Finset.mem_univ k)).trans_eq mass)
  have j := A.motion vp q le
  have b (i) : 0 < C.S.b i ∧ m i ≤ C.S.b i := by
    have h := shiftMember vp le_rfl vp (mp i) q.tp (near i)
    simpa using! And.intro h.1 h.2.1
  have d (i) (a : ℝ) (h : |a| ≤ V) : (a*C.v i)^2 ≤ 4*V^4*C.S.b i := by
    simpa using! memberSpeed vp le_rfl vp (mp i) q.tp (near i) (root i) h
  rw [← same] at j
  exact ⟨fun i => (b i).1,mass,arc,base,slot,out,diff,
    ⟨j.2.1,j.2.2.2.1,fun i _ => by simpa using! d i 1 (by simpa using! vp)⟩,
    ⟨j.2.2.1,j.2.2.2.2.1,fun i _ => d i _ ((abs_of_pos (diff i).1).trans_le (diff i).2.2)⟩⟩

end SpatialBarrier.Frame.PatchArc

end

/-! ### KernelProfile -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame

structure Profile (n : ℕ) {J : Type*} (ι : J → Type*) where
  x : Fin n → ℝ
  b : ∀ i, ι i → ℝ
  w : ∀ i, ι i → ℝ
  p : J → ℝ
  χ : ℝ

namespace Profile
variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (δ : ℝ) (k : Fin n) (P Q : Profile n ι)

noncomputable def total := ∑ j, P.x j

noncomputable def amount (i : J) :=
  (S i).freeValue G I P.total P.x (P.b i) (P.w i)

noncomputable def mean := ∑ i, P.p i*P.amount S G I i

noncomputable def kernel := P.χ*outer δ (P.mean S G I)

noncomputable def partialValue (i : J) :=
  (S i).freeSlope G I P.total P.x (P.b i) (P.w i) k (Q.x k) (Q.b i) (Q.w i)

noncomputable def partialMean :=
  ∑ i, (P.p i*P.partialValue S G I k Q i+Q.p i*P.amount S G I i)

noncomputable def partialKernel :=
  P.χ*(-outerWeight δ (P.mean S G I)*P.partialMean S G I k Q)+Q.χ*outer δ (P.mean S G I)

structure Positive : Prop where
  xp : P.x ∈ positiveCone (Fin n)
  bp : ∀ i j, 0 < P.b i j
  wp : ∀ i j, 0 < P.w i j

noncomputable def atPoint (q : P.Positive) (i : J) : ScaleData n (ι i) :=
  {S i with x := P.x,b := P.b i,w := P.w i,pos := q.xp,bp := fun j => (q.bp i j).le,wp := fun j => (q.wp i j).le}

omit [Fintype J] [∀ i, Fintype (ι i)] in
theorem cover (q : P.Positive) (h : ∀ i j, P.w i j ≤ (S i).w j) (i : J) :
    (S i).Covers (P.atPoint S q i) :=
  ⟨rfl,rfl,rfl,rfl,h i⟩

variable {G I δ k P Q} {L D H M V : ℝ} {X : ℝ → Profile n ι}

structure Tangent (k : Fin n) (V : ℝ) (X : ℝ → Profile n ι) (Q : Profile n ι) : Prop where
  step : ∀ᶠ r in 𝓝 (0:ℝ), (X r).x = stepPoint (X 0).x k ((X r).x k-(X 0).x k)
  dx : HasDerivAt (fun r => (X r).x k) (Q.x k) 0
  donor : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), (X r).b i = fun j => (X 0).b i j+r*Q.b i j
  weight : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, 0 ≤ (X r).w i j ∧
    DifferentiableAt ℝ (fun s => (X s).w i j) r ∧
    ContinuousAt (deriv (fun s => (X s).w i j)) r ∧ |deriv (fun s => (X s).w i j) r| ≤ V
  dw : ∀ i j, deriv (fun s => (X s).w i j) 0 = Q.w i j
  dp : ∀ i, HasDerivAt (fun r => (X r).p i) (Q.p i) 0
  dc : HasDerivAt (fun r => (X r).χ) Q.χ 0

omit [Fintype J] [∀ i, Fintype (ι i)] in
theorem totalStep (h : Tangent k V X Q) :
    ∀ᶠ r in 𝓝 (0:ℝ), (X r).total = (X 0).total+((X r).x k-(X 0).x k) := by
  filter_upwards [h.step] with r hr
  unfold total
  conv_lhs => rw [hr]
  simp [stepPoint,Finset.sum_add_distrib,Pi.single_apply]

omit [Fintype J] in
theorem amountDerivative [∀ i, DecidableEq (ι i)] (g : ValidPrice G L D H M)
    (h : Tangent k V X Q) (q : (X 0).Positive) (vp : 0 ≤ V)
    (tp : 0 < (X 0).total) (small : 2*(X 0).total < 1) (late : 1 ≤ -log (X 0).total)
    (i : J) :
    HasDerivAt (fun r => (X r).amount S G I i) ((X 0).partialValue S G I k Q i) 0 := by
  let A := (X 0).atPoint S q i
  let w := fun r => (X r).w i
  let d := fun r j => deriv (fun s => (X s).w i j) r
  have hw : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, 0 ≤ w r j ∧ HasDerivAt (fun s => w s j) (d r j) r ∧
      ContinuousAt (fun s => d s j) r ∧ |d r j| ≤ V :=
    (h.weight i).mono fun _ l j => ⟨(l j).1,(l j).2.1.hasDerivAt,(l j).2.2⟩
  have f := A.pathDerivative (w := w) I g tp small.le late vp (by simp)
    ((h.dx.sub_const ((X 0).x k)).const_add (X 0).total) k h.dx (Q.b i) (q.bp i) rfl hw
  have u := (A.freeDriftEq I g tp small.le late vp A.w (d 0) (q.wp i)
    (fun j => (hw.self_of_nhds j).2.2.2)).2
  unfold ScaleData.pathSlope at f
  rw [← u,show d 0 = Q.w i from funext (h.dw i)] at f
  apply f.congr_of_eventuallyEq
  filter_upwards [h.step,h.donor i,totalStep h] with r hr br tr
  unfold amount
  have e := congrArg (fun x => (S i).freeValue G I (X r).total x ((X r).b i) ((X r).w i)) hr
  refine e.trans ?_
  rw [tr,br]
  rfl

end Profile
end SpatialBarrier.Frame

end

/-! ### KernelDerivative -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {k : Fin n} {L D H M V δ : ℝ}
    {X : ℝ → Profile n ι} {Q : Profile n ι}

theorem kernelDerivative (g : ValidPrice G L D H M)
    (h : Tangent k V X Q) (q : (X 0).Positive) (vp : 0 ≤ V)
    (tp : 0 < (X 0).total) (small : 2*(X 0).total < 1) (late : 1 ≤ -log (X 0).total)
    (hd : 0 < δ) (pos : 0 < (X 0).mean S G I) :
    HasDerivAt (fun r => (X r).kernel S G I δ) ((X 0).partialKernel S G I δ k Q) 0 := by
  have m : HasDerivAt (fun r => (X r).mean S G I) ((X 0).partialMean S G I k Q) 0 := by
    unfold mean partialMean
    refine HasDerivAt.fun_sum fun i _ => ?_
    rw [add_comm]
    exact (h.dp i).mul (amountDerivative (I := I) S g h q vp tp small late i)
  unfold partialKernel
  rw [add_comm]
  have j := h.dc.mul ((outerDerivative hd pos).comp 0 m)
  exact j

end SpatialBarrier.Frame.Profile

end

/-! ### ProfileArc -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (δ : ℝ) {k : Fin n} {V : ℝ} {X : ℝ → Profile n ι} {Q : Profile n ι}
    (Z : ℝ → Profile n ι) (diff : ∀ i, ι i → ℝ)

noncomputable def traceArc (k : Fin n) (X : ℝ → Profile n ι) (Q : Profile n ι)
    (q : (X 0).Positive) (i : J) : PatchArc n (ι i) where
  S := (X 0).atPoint S q i
  v := Q.b i
  diff := diff i
  w := fun h => (X h).w i
  first := fun h j => deriv (fun r => (X r).w i j) h
  second := fun h => (Z h).w i
  group := Finset.univ.filter fun j => (S i).slot j = k

omit [Fintype J] in
theorem traceValues (q : (X 0).Positive) (h : Tangent k V X Q)
    (i : J) (other : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, (Z r).b i j = diff i j*Q.b i j) :
    ∀ᶠ r in 𝓝 (0:ℝ), (X r).amount S G I i =
        (traceArc S Z diff k X Q q i).value G I (X 0).total k (fun s => (X s).x k) r ∧
      (X r).partialValue S G I k (Z r) i =
        (traceArc S Z diff k X Q q i).slope G I (X 0).total k (fun s => (X s).x k)
          (fun s => (Z s).x k) r := by
  filter_upwards [h.step,h.donor i,totalStep h,other] with r hr br tr vr
  constructor
  · unfold amount
    refine (congrArg (fun x => (S i).freeValue G I (X r).total x ((X r).b i) ((X r).w i)) hr).trans ?_
    rw [tr,br]
    rfl
  · unfold partialValue
    refine (congrArg (fun x => (S i).freeSlope G I (X r).total x ((X r).b i) ((X r).w i)
      k ((Z r).x k) ((Z r).b i) ((Z r).w i)) hr).trans ?_
    rw [tr,br,show (Z r).b i = fun j => diff i j*Q.b i j from funext vr]
    rfl

end SpatialBarrier.Frame.Profile

end

/-! ### ProfileTrace -/

section

open Real Filter Topology
namespace SpatialBarrier

theorem RightFloor.congrZero {f g : ℝ → ℝ} {L : ℝ} (h : RightFloor f 0 L)
    (e : g =ᶠ[𝓝 0] f) : RightFloor g 0 L := by
  intro m hm
  filter_upwards [h m hm,e.filter_mono nhdsWithin_le_nhds] with r hr er
  rw [zero_add,er,e.self_of_nhds]
  simpa using! hr

namespace Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (δ : ℝ) {k : Fin n} {V : ℝ} {X : ℝ → Profile n ι} {Q : Profile n ι}
    (Z : ℝ → Profile n ι) (diff : ∀ i, ι i → ℝ)

theorem traceKernel (q : (X 0).Positive) (h : Tangent k V X Q)
    (other : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, (Z r).b i j = diff i j*Q.b i j) :
    (fun r => (X r).partialKernel S G I δ k (Z r)) =ᶠ[𝓝 0]
    (fun r => (X r).χ*(-outerWeight δ (mixValue (fun i s => (X s).p i)
        (fun i => (traceArc S Z diff k X Q q i).value G I (X 0).total k (fun s => (X s).x k)) r)*
      mixSlope (fun i s => (X s).p i) (fun i s => (Z s).p i)
        (fun i => (traceArc S Z diff k X Q q i).value G I (X 0).total k (fun s => (X s).x k))
        (fun i => (traceArc S Z diff k X Q q i).slope G I (X 0).total k (fun s => (X s).x k)
          (fun s => (Z s).x k)) r)+
      (Z r).χ*outer δ (mixValue (fun i s => (X s).p i)
        (fun i => (traceArc S Z diff k X Q q i).value G I (X 0).total k (fun s => (X s).x k)) r)) := by
  filter_upwards [eventually_all.mpr fun i => traceValues S G I Z diff q h i (other i)] with r hr
  simp only [partialKernel,mean,partialMean,mixValue,mixSlope,fun i => (hr i).1,fun i => (hr i).2]

end Frame.Profile
end SpatialBarrier

end

/-! ### ProfileContinuity -/

section

open Real Filter Topology
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {k : Fin n} {L D H M V δ : ℝ}
    {X Z : ℝ → Profile n ι} {Q : Profile n ι}

theorem partialContinuous (g : ValidPrice G L D H M)
    (h : Tangent k V X Q) (q : (X 0).Positive) (vp : 0 ≤ V)
    (tp : 0 < (X 0).total) (small : 2*(X 0).total < 1) (late : 1 < -log (X 0).total)
    (hd : 0 < δ) (pos : 0 < (X 0).mean S G I)
    (cz : ContinuousAt (fun r => (Z r).x k) 0)
    (cp : ∀ i, ContinuousAt (fun r => (Z r).p i) 0)
    (cc : ContinuousAt (fun r => (Z r).χ) 0)
    (other : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), (Z r).b i = (Z 0).b i)
    (arc : ∀ i, (S i).SmoothArc k V (fun r => (X r).w i)
        (fun r j => deriv (fun s => (X s).w i j) r) (fun r => (Z r).w i)) :
    ContinuousAt (fun r => (X r).partialKernel S G I δ k (Z r)) 0 := by
  have ca (i) := (amountDerivative (I := I) S g h q vp tp small late.le i).continuousAt
  have cm : ContinuousAt (fun r => (X r).mean S G I) 0 :=
    tendsto_finsetSum _ fun i _ => (h.dp i).continuousAt.mul (ca i)
  have cy := h.dx.continuousAt
  have ct : ContinuousAt (fun r => (X r).total) 0 :=
    (continuousAt_const.add (cy.sub continuousAt_const)).congr ((totalStep h).mono fun _ e => e.symm)
  have cx : ContinuousAt (fun r => (X r).x) 0 := by
    refine ContinuousAt.congr (f := fun r => stepPoint (X 0).x k ((X r).x k-(X 0).x k)) ?_ (h.step.mono fun _ e => e.symm)
    unfold stepPoint
    fun_prop
  have cs (i) : ContinuousAt (fun r => (X r).partialValue S G I k (Z r) i) 0 := by
    have cb : ContinuousAt (fun r => (X r).b i) 0 := by
      refine ContinuousAt.congr (f := fun r j => (X 0).b i j+r*Q.b i j) ?_ ((h.donor i).mono fun _ e => e.symm)
      fun_prop
    apply ((S i).arcContinuous I g tp small late vp k ct cx cb cz ((Z 0).b i)
      q.xp (q.bp i) (arc i)).congr
    filter_upwards [other i] with r hr
    unfold partialValue
    rw [hr]
  have u : ContinuousAt (fun r => (X r).partialMean S G I k (Z r)) 0 :=
    tendsto_finsetSum _ fun i _ => ((h.dp i).continuousAt.mul (cs i)).add ((cp i).mul (ca i))
  have w := (weightDerivative hd pos).continuousAt.comp (f := fun r => (X r).mean S G I) cm
  have o := (outerDerivative hd pos).continuousAt.comp (f := fun r => (X r).mean S G I) cm
  exact (h.dc.continuousAt.mul (w.neg.mul u)).add (cc.mul o)

end SpatialBarrier.Frame.Profile

end

/-! ### ProfileGeometry -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {k : Fin n} {V T : ℝ}
    {X Z : ℝ → Profile n ι} {Q : Profile n ι}

structure Geometry (k : Fin n) (V T : ℝ) (X Z : ℝ → Profile n ι) (Q : Profile n ι) where
  A : MemberLine
  diff : ∀ i, ι i → ℝ
  center : ∀ i, ι i → ℝ
  ep : J → ℝ
  ec : ℝ
  line : A.Admissible V
  lower : 0 < A.diff ∧ 1 ≤ V*A.diff
  pos : (X 0).Positive
  same : (X 0).x k = A.input 0
  along : Tangent k ((V+1)*V) X Q
  speed : Q.x k = A.x+A.r
  transverse : (Z 0).x k = A.diff*A.x+A.z
  accel : HasDerivAt (fun r => (Z r).x k) A.acceleration 0
  rates : ∀ i j, 0 < diff i j ∧ 1 ≤ V*diff i j ∧ diff i j ≤ V
  mp : ∀ i j, 0 ≤ center i j
  root : ∀ i j, (Q.b i j)^2 ≤ 4*center i j
  near : ∀ i j, |(X 0).b i j-A.shift-center i j| ≤ A.shift/(4*V)
  out : ∀ i j, (S i).slot j ≠ k → Q.b i j = 0
  other : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, (Z r).b i j = diff i j*Q.b i j
  cover : ∀ i j, (X 0).w i j ≤ (S i).w j
  arc : ∀ i, (S i).SmoothArc k ((V+1)*V) (fun r => (X r).w i)
    (fun r j => deriv (fun s => (X s).w i j) r) (fun r => (Z r).w i)
  prob : ∀ i, 0 ≤ (X 0).p i
  norm : ∑ i, (X 0).p i = 1
  probD : ∀ i, HasDerivAt (fun r => (Z r).p i) (ep i) 0
  probB : ∀ i, |Q.p i| ≤ (V+1)*V ∧ |(Z 0).p i| ≤ (V+1)*V ∧ |ep i| ≤ (V+1)*V
  cutD : HasDerivAt (fun r => (Z r).χ) ec 0
  cut : 0 ≤ (X 0).χ ∧ (X 0).χ ≤ T
  cutA : |Q.χ| ≤ T*√((X 0).χ) ∧ |(Z 0).χ| ≤ T*√((X 0).χ)
  cutB : |Q.χ| ≤ T ∧ |(Z 0).χ| ≤ T ∧ |ec| ≤ T

theorem geometricMotion (vp : 1 ≤ V) (h : Geometry S k V T X Z Q) (i : J) :
    (traceArc S Z h.diff k X Q h.pos i).Physical k (X 0).total (4*V^4) V h.A.diff
      ((V+1)*V) h.A.x h.A.r h.A.z := by
  refine PatchArc.shiftedPhysical _ h.A vp h.line h.same rfl (h.arc i) rfl ?_ ?_
    (h.rates i) (h.center i) (h.mp i) (h.root i) (h.near i)
  · intro j
    simp [traceArc,atPoint]
  intro j hj
  exact h.out i j (fun e => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,e⟩))

end SpatialBarrier.Frame.Profile

end

/-! ### GeometryFloor -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {k : Fin n} {L D H M V : ℝ}

theorem geometryFloor (g : ValidPrice G L D H M) (I : Finset (Fin n)) (k : Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε > (0:ℝ), ∀ (X Z : ℝ → Profile n ι) (Q : Profile n ι),
      Geometry S k V T X Z Q → (X 0).total < ε →
      ∀ δ, 0 < δ → δ ≤ 1 →
      RightFloor (fun r => (X r).partialKernel S G I δ k (Z r)) 0 (-(K*(1+|log δ|))) := by
  have v : 0 < V := by linarith
  obtain ⟨K,kn,h⟩ := PatchArc.uniformLocal S g I k hp kp vp (B := 4*V^4)
    (by positivity) (V := (V+1)*V) (by positivity) T
  obtain ⟨ε,ep,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  refine ⟨K,kn,ε,ep,?_⟩
  intro X Z Q f small δ hd du
  have p := f.pos.xp k
  have low : (X 0).x k ≤ (X 0).total :=
    Finset.single_le_sum (fun j _ => (f.pos.xp j).le) (Finset.mem_univ k)
  have j := m (show (X 0).total ∈ Ioo 0 ε from ⟨p.trans_le low,small⟩)
  have a := (f.A.motion vp f.line (f.same.symm.le.trans low)).2.2.2.2.2
  rw [← f.same] at a
  have y := f.along.dx
  rw [f.speed] at y
  refine RightFloor.congrZero ?_ (traceKernel S G I δ Z f.diff f.pos f.along f.other)
  exact j (traceArc S Z f.diff k X Q f.pos) (fun i s => (X s).p i) (fun i s => (Z s).p i)
    Q.p f.ep (fun r => (X r).x k) (fun r => (Z r).x k) (fun r => (X r).χ) (fun r => (Z r).χ)
    f.A.x f.A.r f.A.z f.A.acceleration f.A.diff δ ((X 0).x k) Q.χ f.ec
    ((X 0).cover S f.pos f.cover) (geometricMotion S vp f) y f.accel f.transverse hd du
    ⟨f.lower.1,f.lower.2,(le_abs_self _).trans f.line.dd⟩ p low (fun _ => rfl)
    f.prob f.norm f.along.dp f.probD f.probB a f.along.dc f.cutD f.cut.1 f.cut.2 f.cutA.1
    f.cutA.2 f.cutB.1 f.cutB.2.1 f.cutB.2.2

end SpatialBarrier.Frame.Profile

end

/-! ### GeometryPositive -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {k : Fin n} {L D H M V : ℝ}

theorem geometryPositive (g : ValidPrice G L D H M) (I : Finset (Fin n)) (k : Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (V T : ℝ) :
    ∃ ε > (0:ℝ), ∀ (X Z : ℝ → Profile n ι) (Q : Profile n ι),
      Geometry S k V T X Z Q → (X 0).total < ε →
      0 < (X 0).total ∧ 2*(X 0).total < 1 ∧ 1 < -log (X 0).total ∧ 0 < (X 0).mean S G I := by
  have j := eventually_all.mpr fun i => ScaleData.eventuallyThreshold (S i) g I
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,ep,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (j.and (b.and (logDominates (fun _ => (2:ℝ)) continuousAt_const)))
  refine ⟨ε,ep,?_⟩
  intro X Z Q f small
  have p : 0 < (X 0).total := (f.pos.xp k).trans_le
    (Finset.single_le_sum (fun i _ => (f.pos.xp i).le) (Finset.mem_univ k))
  obtain ⟨l,u,z⟩ := m (show (X 0).total ∈ Ioo 0 ε from ⟨p,small⟩)
  have t : 0 < -log (X 0).total := by linarith
  refine ⟨p,by linarith,by linarith,?_⟩
  have lower i : (X 0).total*(-log (X 0).total)/2 ≤ (X 0).amount S G I i := by
    let A := (X 0).atPoint S f.pos i
    have h := ((X 0).cover S f.pos f.cover i).threshold g.lp g.dp hp (l i)
    have y : GoodSlice (A.selectedStep G I (X 0).total k) (X 0).total ((X 0).x k) (A.curveMax D) :=
      h.good g (kp i) _ f.pos.xp rfl _ A.bp k
    have a := y.1.1.1
    rw [A.stepZero] at a
    exact a
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (lower i) (f.prob i)
  rw [← Finset.sum_mul,f.norm,one_mul] at a
  exact lt_of_lt_of_le (by positivity) a

end SpatialBarrier.Frame.Profile

end

/-! ### GeometryRectangle -/

section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M V : ℝ}

def AtRectangle (k : Fin n) (V T ε : ℝ) (X Z : ℝ → ℝ → Profile n ι) (r q : ℝ) :=
  (X r q).total < ε ∧ Tangent k ((V+1)*V) (fun h => X r (q+h)) (Z r q) ∧
    ∃ Q, Nonempty (Geometry S k V T (fun h => X (r+h) q) (fun h => Z (r+h) q) Q)

private theorem slideCont {f : ℝ → ℝ} {x : ℝ} (c : ContinuousAt (fun h => f (x+h)) 0) :
    ContinuousAt f x := by
  have e : ContinuousAt (fun h => f (x+h)) (x-x) := by simpa using! c
  have j := e.comp (f := fun y => y-x) (continuousAt_id.sub continuousAt_const)
  simpa [Function.comp_def] using! j

theorem geometryRectangle (g : ValidPrice G L D H M) (I : Finset (Fin n)) (k : Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε > (0:ℝ), ∀ (X Z : ℝ → ℝ → Profile n ι) (s t δ : ℝ),
      0 ≤ s → 0 ≤ t → 0 < δ → δ ≤ 1 →
      (∀ r ∈ Icc 0 s, ∀ q ∈ Icc 0 t, AtRectangle S k V T ε X Z r q) →
      -(K*(1+|log δ|))*s*t ≤
        ((X s t).kernel S G I δ-(X 0 t).kernel S G I δ)-
        ((X s 0).kernel S G I δ-(X 0 0).kernel S G I δ) := by
  obtain ⟨K,kn,a,ap,f⟩ := geometryFloor S g I k hp kp vp T
  obtain ⟨b,bp,p⟩ := geometryPositive S g I k hp kp V T
  refine ⟨K,kn,min a b,lt_min ap bp,?_⟩
  intro X Z s t δ hs ht hd du h
  have v : 0 < V := by linarith
  let F := fun r q => (X r q).kernel S G I δ
  let A := fun q r => (X r q).partialKernel S G I δ k (Z r q)
  have data (r) (hr : r ∈ Icc 0 s) (q) (hq : q ∈ Icc 0 t) :
      HasDerivAt (F r) (A q r) q ∧ ContinuousAt (A q) r ∧
      RightFloor (A q) r (-(K*(1+|log δ|))) := by
    obtain ⟨sm,ds,Q,⟨m⟩⟩ := h r hr q hq
    let U := fun w => X (r+w) q
    let W := fun w => Z (r+w) q
    have c : U 0 = X r q := by simp [U]
    obtain ⟨tp,tu,l,mp⟩ := p U W Q m (by rw [c]; exact (lt_min_iff.mp sm).2)
    have cp := partialContinuous S g m.along m.pos (by positivity) tp tu l hd mp m.accel.continuousAt
      (fun i => (m.probD i).continuousAt) m.cutD.continuousAt
      (fun i => (m.other i).mono fun _ he => funext fun j =>
        (he j).trans ((m.other i).self_of_nhds j).symm) m.arc
    have lo := f U W Q m (by rw [c]; exact (lt_min_iff.mp sm).1) δ hd du
    refine ⟨?_,slideCont cp,?_⟩
    · have xp := m.pos
      simp only [U,add_zero] at xp tp tu l mp
      have d : HasDerivAt (fun w => F r (q+w)) (A q r) 0 :=
        by simpa only [F,A,add_zero] using! kernelDerivative (I := I) S g ds (by simpa using! xp) (by positivity) (by simpa using! tp) (by simpa using! tu) (by simpa using! l.le) hd (by simpa using! mp)
      rw [← d.deriv]
      exact unshift d.differentiableAt
    · intro y hy
      simpa only [U,W,A,zero_add,add_zero] using! lo y hy
  exact floorRectangle F A hs ht (fun q hq r hr => (data r hr q hq).1)
    (fun q hq r hr => (data r hr q hq).2.1.continuousWithinAt)
    (fun q hq r hr => (data r (Ico_subset_Icc_self hr) q hq).2.2)

end SpatialBarrier.Frame.Profile

end

/-! ### GeometryHessian -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M V : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [MeasurableSpace Y]

def Chart (k : Fin n) (V T ε ρ : ℝ) (X : ℝ → ℝ → Profile n ι) :=
  (∀ r ∈ Icc 0 ρ, ∀ q ∈ Icc 0 ρ, (X r q).χ = 0) ∨
  ∃ Z, ∀ r ∈ Icc 0 ρ, ∀ q ∈ Icc 0 ρ, AtRectangle S k V T ε X Z r q

theorem geometryHessian (g : ValidPrice G L D H M) (I : Finset (Fin n)) (k : Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε > (0:ℝ), ∀ (ν : Measure Y) [IsProbabilityMeasure ν]
      (P : E → Y → Profile n ι) (f : E → ℝ) (x v w : E) (δ ρ : ℝ),
      0 < δ → δ ≤ 1 → 0 < ρ →
      (∀ z, Integrable (fun y => (P z y).kernel S G I δ) ν) →
      (∀ z, f z = ∫ y, (P z y).kernel S G I δ ∂ν) →
      Differentiable ℝ f → DifferentiableAt ℝ (fderiv ℝ f) x →
      (∀ᵐ y ∂ν, Chart S k V T ε ρ (fun r q => P (x+r • v+q • w) y)) →
      -(K*(1+|log δ|)) ≤ fderiv ℝ (fderiv ℝ f) x v w := by
  obtain ⟨K,kn,ε,ep,h⟩ := geometryRectangle S g I k hp kp vp T
  refine ⟨K,kn,ε,ep,?_⟩
  intro ν _ P f x v w δ ρ hd du pr hi rep df d2 a
  refine averagedRectangle ν (fun z y => (P z y).kernel S G I δ) hi f rep x v w _ df d2 ?_
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc 0 ρ := by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds pr).filter_mono nhdsWithin_le_nhds] with t ht hu
    exact ⟨(show 0 < t from ht).le,(show t < ρ from hu).le⟩
  filter_upwards [b] with s hs
  filter_upwards [b] with t ht
  filter_upwards [a] with y hy
  let X := fun (r q : ℝ) => P (x+r • v+q • w) y
  have j : -(K*(1+|log δ|))*s*t ≤
      ((X s t).kernel S G I δ-(X 0 t).kernel S G I δ)-
      ((X s 0).kernel S G I δ-(X 0 0).kernel S G I δ) := by
    rcases hy with z|⟨Z,l⟩
    · have o := left_mem_Icc.mpr pr.le
      have m (r) (hr : r ∈ Icc 0 ρ) (q) (hq : q ∈ Icc 0 ρ) : (X r q).kernel S G I δ = 0 := by
        unfold kernel X
        rw [z r hr q hq,zero_mul]
      rw [m s hs t ht,m 0 o t ht,m s hs 0 o,m 0 o 0 o,sub_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hs.1) ht.1
    exact h X Z s t δ hs.1 ht.1 hd du fun r hr q hq =>
      l r ⟨hr.1,hr.2.trans hs.2⟩ q ⟨hq.1,hq.2.trans ht.2⟩
  simpa only [X,zero_smul,add_zero] using! j

end SpatialBarrier.Frame.Profile

end

/-! ### SliceTwice -/

section

open MeasureTheory Set Filter
open scoped ContDiff
namespace SpatialBarrier

set_option backward.isDefEq.respectTransparency false

variable {Y S ι : Type*} [MeasurableSpace Y] [Fintype S] [Fintype ι] [DecidableEq ι]

theorem SmoothMixture.twice {ν : Measure Y} {F : Y → (S → ℝ) → ℝ} (h : SmoothMixture ν F) :
    Differentiable ℝ (fun z => ∫ y, F y z ∂ν) ∧
    Differentiable ℝ (fderiv ℝ (fun z => ∫ y, F y z ∂ν)) := by
  obtain ⟨H, hi, hh⟩ := h.bound
  have d1 (z) : HasFDerivAt (fun x => ∫ y, F y x ∂ν) (∫ y, fderiv ℝ (F y) z ∂ν) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => F y x) (F' := fun x y => fderiv ℝ (F y) x)
      (s := univ) univ_mem (Eventually.of_forall fun x => (h.int x).aestronglyMeasurable)
      (h.int z) (h.first z).aestronglyMeasurable
      (hh.mono fun y hy x _ => (hy x).1) hi ?_
    exact Eventually.of_forall fun y x _ =>
      ((h.smooth y).differentiable (by norm_num) x).hasFDerivAt
  have d2 (u) : HasFDerivAt (fun x => ∫ y, fderiv ℝ (F y) x ∂ν)
      (∫ y, fderiv ℝ (fderiv ℝ (F y)) u ∂ν) u := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => fderiv ℝ (F y) x)
      (F' := fun x y => fderiv ℝ (fderiv ℝ (F y)) x)
      (s := univ) univ_mem (Eventually.of_forall fun x => (h.first x).aestronglyMeasurable)
      (h.first u) (h.second u).aestronglyMeasurable
      (hh.mono fun y hy x _ => (hy x).2) hi ?_
    exact Eventually.of_forall fun y x _ =>
      (((h.smooth y).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  refine ⟨fun z => (d1 z).differentiableAt,?_⟩
  rw [show fderiv ℝ (fun z => ∫ y, F y z ∂ν) =
      fun z => ∫ y, fderiv ℝ (F y) z ∂ν from funext fun z => (d1 z).fderiv]
  exact fun z => (d2 z).differentiableAt

theorem sliceTwice (ψ : ι → (S → ℝ) → ℝ) (sm : ∀ i, ContDiff ℝ 2 (ψ i))
    (sp : ∀ i, HasCompactSupport (ψ i)) (np : ∀ i x, 0 ≤ ψ i x)
    (W : (ι → S → ℝ) → ℝ) (cw : Continuous W) (kw : HasCompactSupport W)
    (z : ι → S → ℝ) (i : ι) :
    Differentiable ℝ (slice (slotConvolution ψ W) z i) ∧
    Differentiable ℝ (fderiv ℝ (slice (slotConvolution ψ W) z i)) := by
  have : Measure.IsNegInvariant (volume : Measure (ι → S → ℝ)) := slotNeg
  let c := fun (y : ι → S → ℝ) (j : ι) => -(y j)
  have cc (j) : Continuous (fun y => c y j) := (continuous_apply j).neg
  have eq : slotConvolution ψ W = mixtureKernel volume W (fun y j x => ψ j (x+c y j)) := by
    funext x
    let f := fun y => W y*productDensity ψ (x-y)
    have j := integral_sub_left_eq_self f volume x
    unfold f at j
    simp only [sub_sub_cancel] at j
    rw [slotConvolution,displacementIntegral ψ np (fun i => (sm i).continuous),j]
    simp only [mixtureKernel,c,productDensity,Pi.sub_apply,sub_eq_add_neg]
  rw [eq,mixtureSlice]
  exact (frozenTranslations volume W c ψ cw kw cc sm sp z i).twice

end SpatialBarrier

end

/-! ### SlotHessian -/

section

open Real MeasureTheory Filter
open scoped ContDiff
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M V : ℝ}
    {A U : Type*} [Fintype A] [DecidableEq A] [Fintype U]

theorem slotHessian (g : ValidPrice G L D H M) (I : Finset (Fin n)) (k : Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε > (0:ℝ), ∀ (ψ : A → (U → ℝ) → ℝ)
      (P : (A → U → ℝ) → Profile n ι) (x : A → U → ℝ) (i : A) (v w : U → ℝ)
      (δ ρ r : ℝ), 0 < δ → δ ≤ 1 → 0 < ρ → 0 ≤ r →
      (∀ j, ContDiff ℝ 2 (ψ j)) → (∀ j, HasCompactSupport (ψ j)) →
      (∀ j z, 0 ≤ ψ j z) → (∀ j, ∫ z, ψ j z = 1) →
      (∀ j z, r < ‖z‖ → ψ j z = 0) →
      Continuous (fun z => (P z).kernel S G I δ) →
      HasCompactSupport (fun z => (P z).kernel S G I δ) →
      (∀ y : A → U → ℝ, ‖y‖ ≤ r →
        Chart S k V T ε ρ (fun a b => P (Function.update x i (x i+a • v+b • w)-y))) →
      -(K*(1+|log δ|)) ≤ fderiv ℝ (fderiv ℝ
        (slice (slotConvolution ψ (fun z => (P z).kernel S G I δ)) x i)) (x i) v w := by
  obtain ⟨K,kn,ε,ep,h⟩ := geometryHessian (E := U → ℝ) (Y := A → U → ℝ) S g I k hp kp vp T
  refine ⟨K,kn,ε,ep,?_⟩
  intro ψ P x i v w δ ρ r hd du pr rp sm sp np mass small cw kw chart
  let W := fun z => (P z).kernel S G I δ
  have := displacementProb ψ np mass
  have d := sliceTwice ψ sm sp np W cw kw x i
  refine h (displacement ψ) (fun z y => P (Function.update x i z-y))
    (slice (slotConvolution ψ W) x i) (x i) v w δ ρ hd du pr ?_ (fun _ => rfl) d.1 (d.2 _) ?_
  · intro z
    obtain ⟨B,b⟩ := kw.exists_bound_of_continuous cw
    have c : Continuous (fun y => W (Function.update x i z-y)) :=
      cw.comp (continuous_const.sub continuous_id)
    exact (integrable_const B).mono' c.aestronglyMeasurable (Eventually.of_forall fun y => b _)
  exact (displacementSmall ψ rp (fun j => (sm j).continuous) small).mono chart

end SpatialBarrier.Frame.Profile

end

/-! ### EnergyMixed -/

section

open Real
namespace SpatialBarrier

theorem energyMixed {U : Type*} [Fintype U] (f : (U → ℝ) → ℝ)
    (x d : U → ℝ) (L : ℝ)
    (lower : ∀ v : U → ℝ, (∀ i, |v i| ≤ √(x i)) →
      -L ≤ fderiv ℝ (fderiv ℝ f) x v (fun i => d i*v i))
    (p ξ : U → ℝ) (b : ∀ i, |ξ i| ≤ 2*√(x i)*|p i|) :
    -(4*L)*(∑ i, (p i)^2) ≤ fderiv ℝ (fderiv ℝ f) x ξ (fun i => d i*ξ i) := by
  let t := 2*√(∑ i, (p i)^2)
  have tp : 0 ≤ t := by unfold t; positivity
  obtain ⟨v,e,h⟩ := Correction.divideDirection tp (Correction.energySize p b)
  have u : (fun i => d i*ξ i) = t • (fun i => d i*v i) := by
    ext i
    rw [e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  rw [u,e,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← sq,show t^2 = 4*(∑ i, (p i)^2) by unfold t; rw [mul_pow,sq_sqrt (by positivity)];ring]
  linarith only [mul_le_mul_of_nonneg_left (lower v h)
    (show 0 ≤ ∑ i, (p i)^2 by positivity)]

variable {U A N : Type*} [Fintype U] [Fintype A] [DecidableEq A] [Fintype N]

noncomputable def kernelReaction (f : (A → U → ℝ) → ℝ) (R : (U → ℝ) → U → ℝ) (x : A → U → ℝ) :=
  ∑ i, fderiv ℝ (slice f x i) (x i) (R (x i))

theorem kernelUpper (f : (A → U → ℝ) → ℝ) (R : (U → ℝ) → U → ℝ)
    (x : A → U → ℝ) (d : U → ℝ) (L : ℝ)
    (lower : ∀ i, ∀ v : U → ℝ, (∀ j, |v j| ≤ √(x i j)) →
      -L ≤ fderiv ℝ (fderiv ℝ (slice f x i)) (x i) v (fun j => d j*v j))
    (p : A → N → U → ℝ) :
    kernelRate f R d x (fun i => rootGradient (x i) (p i)) ≤
      kernelReaction f R x+4*L*(∑ i, ∑ k, ∑ j, (p i k j)^2) := by
  unfold kernelRate kernelReaction localVelocity
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have b (k : N) (j : U) : |rootGradient (x i) (p i) k j| ≤ 2*√(x i j)*|p i k j| := by
    unfold rootGradient
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*√(x i j))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    energyMixed _ _ _ L (lower i) (p i k) _ (b k)
  rw [← Finset.mul_sum] at h
  linarith only [h]

end SpatialBarrier

end

/-! ### ConvolutionLimit -/

section

open MeasureTheory Set Filter Topology
namespace SpatialBarrier

variable {A U : Type*} [Fintype A] [DecidableEq A] [Fintype U]
    (R : (U → ℝ) → U → ℝ) (W : (A → U → ℝ) → ℝ)

theorem sliceDirection (x : A → U → ℝ) (i : A) (h : DifferentiableAt ℝ W x)
    (v : U → ℝ) :
    fderiv ℝ (slice W x i) (x i) v = fderiv ℝ W x (Pi.single i v) := by
  have a := hasFDerivAt_update (𝕜 := ℝ) x (i := i) (x i)
  have b : HasFDerivAt W (fderiv ℝ W x) (Function.update x i (x i)) := by simpa using! h.hasFDerivAt
  have d := b.comp (x i) a
  have e : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (U → ℝ)))) v =
      (Pi.single i v : A → U → ℝ) := by
    funext j
    by_cases b : j = i
    · subst j; simp
    simp [b]
  unfold slice
  rw [show (fun q => W (Function.update x i q)) = W ∘ Function.update x i from rfl,
    d.fderiv,ContinuousLinearMap.comp_apply,e]

theorem reactionDirection (x : A → U → ℝ) (h : DifferentiableAt ℝ W x) :
    kernelReaction W R x = fderiv ℝ W x (R ∘ x) := by
  unfold kernelReaction
  simp_rw [sliceDirection W x _ h]
  rw [← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem convolutionLimit (ψ : ℕ → A → (U → ℝ) → ℝ)
    [∀ n, IsProbabilityMeasure (displacement (ψ n))]
    (sm : ContDiff ℝ 1 W) (kw : HasCompactSupport W)
    (small : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ y ∂displacement (ψ n), ‖y‖ < ε)
    (x : A → U → ℝ) :
    Tendsto (fun n => slotConvolution (ψ n) W x) atTop (𝓝 (W x)) ∧
    Tendsto (fun n => kernelReaction (slotConvolution (ψ n) W) R x)
      atTop (𝓝 (kernelReaction W R x)) := by
  refine ⟨smallAverage (fun n => displacement (ψ n)) small W sm.continuous kw x,?_⟩
  have j (n) := displacementDeriv (ψ n) W sm kw x
  have l := smallAverage (fun n => displacement (ψ n)) small (fderiv ℝ W)
    (sm.continuous_fderiv (by norm_num)) (kw.fderiv ℝ) x
  rw [reactionDirection R W x (sm.differentiable (by norm_num) x)]
  simp only [fun n => reactionDirection R _ x (j n).differentiableAt,fun n => (j n).fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℝ (R ∘ x)).continuous.tendsto _).comp l

end SpatialBarrier

end

/-! ### ConvolutionBound -/

section

open MeasureTheory Set Filter Metric
namespace SpatialBarrier

variable {A U : Type*} [Fintype A] [DecidableEq A] [Fintype U]
    (R : (U → ℝ) → U → ℝ) (W : (A → U → ℝ) → ℝ)

theorem convolutionBound (cr : Continuous R) (sm : ContDiff ℝ 1 W)
    (kw : HasCompactSupport W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ψ : A → (U → ℝ) → ℝ) [IsProbabilityMeasure (displacement ψ)],
      (∀ᵐ y ∂displacement ψ, ‖y‖ ≤ 1) →
      ∀ x, |kernelReaction (slotConvolution ψ W) R x| ≤ B := by
  let F := fderiv ℝ W
  have c : Continuous F := sm.continuous_fderiv (by norm_num)
  have k : IsCompact (tsupport F) := kw.fderiv ℝ
  let G := fun p : (A → U → ℝ) × (A → U → ℝ) => F p.1 (R ∘ (p.1+p.2))
  have cg : Continuous G := by
    apply (c.comp continuous_fst).clm_apply
    exact continuous_pi fun i => cr.comp ((continuous_apply i).comp (continuous_fst.add continuous_snd))
  obtain ⟨B,b⟩ := (k.prod (isCompact_closedBall (0 : A → U → ℝ) 1)).exists_bound_of_continuousOn
    (f := G) cg.continuousOn
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro ψ _ small x
  have j := displacementDeriv ψ W sm kw x
  obtain ⟨H,h⟩ := (kw.fderiv ℝ).exists_bound_of_continuous c
  have m : Integrable (fun y => F (x-y)) (displacement ψ) :=
    (integrable_const H).mono' (c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => h _)
  rw [reactionDirection R _ x j.differentiableAt,j.fderiv,ContinuousLinearMap.integral_apply m,
    ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := |B|) ?_) (by simp)
  filter_upwards [small] with y hy
  by_cases z : F (x-y) = 0
  · change ‖F (x-y) (R ∘ x)‖ ≤ _
    rw [z]
    simp
  have a := b (x-y,y) ⟨subset_tsupport F z,by simpa using! hy⟩
  simpa [G] using! a.trans (le_abs_self B)

end SpatialBarrier

end

/-! ### ReactionIntegral -/

section

open MeasureTheory Set Filter Topology
namespace SpatialBarrier

variable {A U : Type*} [Fintype A] [DecidableEq A] [Fintype U]
    (R : (U → ℝ) → U → ℝ) (W : (A → U → ℝ) → ℝ)

theorem convolvedContinuous (cr : Continuous R) (sm : ContDiff ℝ 1 W)
    (kw : HasCompactSupport W) (ψ : A → (U → ℝ) → ℝ) [IsProbabilityMeasure (displacement ψ)] :
    Continuous (kernelReaction (slotConvolution ψ W) R) := by
  let F := fderiv ℝ W
  have c : Continuous F := sm.continuous_fderiv (by norm_num)
  obtain ⟨B,b⟩ := (kw.fderiv ℝ).exists_bound_of_continuous c
  have d : Continuous (fun x => ∫ y, F (x-y) ∂displacement ψ) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      tendsto_integral_filter_of_dominated_convergence (F := fun z y => F (z-y))
        (f := fun y => F (x-y)) (fun _ => B) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun z => (c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => b _
    exact Eventually.of_forall fun y => (c.comp (continuous_id.sub continuous_const)).tendsto x
  have j (x) := displacementDeriv ψ W sm kw x
  have e : kernelReaction (slotConvolution ψ W) R =
      fun x => (∫ y, F (x-y) ∂displacement ψ) (R ∘ x) := by
    funext x
    rw [reactionDirection R _ x (j x).differentiableAt,(j x).fderiv]
  rw [e]
  exact d.clm_apply (continuous_pi fun i => cr.comp (continuous_apply i))

theorem reactionIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (x : Ω → A → U → ℝ) (mx : Measurable x)
    (cr : Continuous R) (sm : ContDiff ℝ 1 W) (kw : HasCompactSupport W)
    (ψ : ℕ → A → (U → ℝ) → ℝ) [∀ n, IsProbabilityMeasure (displacement (ψ n))]
    (unit : ∀ n, ∀ᵐ y ∂displacement (ψ n), ‖y‖ ≤ 1)
    (small : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ y ∂displacement (ψ n), ‖y‖ < ε) :
    Tendsto (fun n => ∫ z, kernelReaction (slotConvolution (ψ n) W) R (x z) ∂μ) atTop
      (𝓝 (∫ z, kernelReaction W R (x z) ∂μ)) := by
  obtain ⟨B,_,b⟩ := convolutionBound R W cr sm kw
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => ((convolvedContinuous R W cr sm kw (ψ n)).measurable.comp mx).aestronglyMeasurable)
    (integrable_const B) (fun n => Eventually.of_forall fun z => b (ψ n) (unit n) (x z))
    (Eventually.of_forall fun z => (convolutionLimit R W ψ sm kw small (x z)).2)

end SpatialBarrier

end

/-! ### RemoveRadius -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier

variable {X S K ι Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype S] [Fintype K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem endpointRadius (ν : Measure Y) [IsFiniteMeasure ν] (x : Y → ι → S → ℝ)
    (mx : Measurable x) (W : (ι → S → ℝ) → ℝ)
    (sm : ContDiff ℝ 1 W) (kw : HasCompactSupport W)
    (ψ : ℕ → ι → (S → ℝ) → ℝ) [∀ n, IsProbabilityMeasure (displacement (ψ n))]
    (small : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ y ∂displacement (ψ n), ‖y‖ < ε) :
    Tendsto (fun n => ∫ z, slotConvolution (ψ n) W (x z) ∂ν) atTop (𝓝 (∫ z, W (x z) ∂ν)) := by
  obtain ⟨B,b⟩ := kw.exists_bound_of_continuous sm.continuous
  have c (n) : Continuous (slotConvolution (ψ n) W) :=
    continuous_iff_continuousAt.mpr fun y => (displacementDeriv (ψ n) W sm kw y).continuousAt
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => ((c n).measurable.comp mx).aestronglyMeasurable) (integrable_const _) ?_
    (Eventually.of_forall fun z => smallAverage (fun n => displacement (ψ n)) small W sm.continuous kw (x z))
  intro n
  refine Eventually.of_forall fun z => ?_
  unfold slotConvolution
  exact (norm_integral_le_of_norm_le_const (C := B) (Eventually.of_forall fun _ => b _)).trans
    (by simp)

theorem removeRadius (m : Measure X) [IsFiniteMeasure m] (R : (S → ℝ) → S → ℝ)
    (hR : Continuous R) (d : S → ℝ) (z : X → ι → S → ℝ) (p : X → ι → K → S → ℝ)
    (mz : Measurable z) (mp : ∀ i, Measurable (fun x => p x i))
    (energy : ∀ i, Integrable (fun x => ‖p x i‖^2) m)
    (B : Set (ι → S → ℝ)) (cb : IsCompact B) (pb : volume B ≠ 0)
    (W : (ι → S → ℝ) → ℝ) (sw : ContDiff ℝ 1 W) (kw : HasCompactSupport W)
    (out : ∀ z, z ∉ B → W z = 0)
    (ψ : ℕ → ι → (S → ℝ) → ℝ) [∀ n, IsProbabilityMeasure (displacement (ψ n))]
    (sm : ∀ n i, ContDiff ℝ 2 (ψ n i)) (sp : ∀ n i, HasCompactSupport (ψ n i))
    (np : ∀ n i x, 0 ≤ ψ n i x)
    (unit : ∀ n, ∀ᵐ y ∂displacement (ψ n), ‖y‖ ≤ 1)
    (small : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ y ∂displacement (ψ n), ‖y‖ < ε)
    (ν : Measure Y) [IsFiniteMeasure ν] (a b : Y → ι → S → ℝ)
    (ma : Measurable a) (mb : Measurable b)
    (F : X → ℝ) (fi : Integrable F m)
    (law : ∀ n, let Φ := slotConvolution (ψ n) W
      (∫ x, kernelRate Φ R d (z x) (fun i => rootGradient (z x i) (p x i)) ∂m) =
        (∫ y, Φ (b y) ∂ν)-(∫ y, Φ (a y) ∂ν))
    (pay : ∀ n, ∀ᵐ x ∂m, let Φ := slotConvolution (ψ n) W
      kernelRate Φ R d (z x) (fun i => rootGradient (z x i) (p x i)) ≤
        kernelReaction Φ R (z x)+F x) :
    (∫ y, W (b y) ∂ν)-(∫ y, W (a y) ∂ν) ≤
      (∫ x, kernelReaction W R (z x) ∂m)+∫ x, F x ∂m := by
  have h := (endpointRadius ν b mb W sw kw ψ small).sub (endpointRadius ν a ma W sw kw ψ small)
  have t := (reactionIntegral R W m z mz hR sw kw ψ unit small).add_const (∫ x, F x ∂m)
  refine le_of_tendsto_of_tendsto h t (Eventually.of_forall fun n => ?_)
  have j := convolvedIntegrable m R hR d z p (fun i => (measurable_pi_apply i).comp mz)
    mp energy (ψ n) (sm n) (sp n) (np n) B cb pb W sw.continuous out
  obtain ⟨C,_,c⟩ := convolutionBound R W hR sw kw
  have q : Integrable (fun x => kernelReaction (slotConvolution (ψ n) W) R (z x)) m :=
    (integrable_const C).mono'
      ((convolvedContinuous R W hR sw kw (ψ n)).measurable.comp mz).aestronglyMeasurable
      (Eventually.of_forall fun x => c (ψ n) (unit n) (z x))
  have e := law n
  dsimp only at e ⊢
  rw [← e,← integral_add q fi]
  exact integral_mono_ae j (q.add fi) (pay n)

end SpatialBarrier

end

/-! ### SlotMollifier -/

section

open Real MeasureTheory Metric Filter Topology
open scoped ContDiff
namespace SpatialBarrier

theorem slotMollifier (U : Type*) [Fintype U] {r : ℝ} (rp : 0 < r) :
    ∃ ψ : (U → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ (∫ x, ψ x) = 1 ∧ (∀ x, r < ‖x‖ → ψ x = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  let f := b.normed volume
  let ψ := fun x : U → ℝ => ∏ i, f (x i)
  have n : ∫ x, f x = 1 := b.integral_normed
  have c : ContDiff ℝ ∞ f := b.contDiff_normed
  have a (x) (h : ψ x ≠ 0) : ‖x‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg rp.le).mpr
    intro i
    have j : f (x i) ≠ 0 := fun e => h (Finset.prod_eq_zero (Finset.mem_univ i) e)
    change x i ∈ Function.support (b.normed volume) at j
    rw [b.support_normed_eq,mem_ball,dist_zero_right] at j
    exact j.le
  refine ⟨ψ,?_,?_,fun x => Finset.prod_nonneg (fun i _ => b.nonneg_normed _),?_,
    fun x h => Classical.byContradiction fun u => h.not_ge (a x u)⟩
  · unfold ψ
    fun_prop
  · apply (isCompact_closedBall (0 : U → ℝ) r).of_isClosed_subset (isClosed_tsupport ψ)
    apply closure_minimal _ isClosed_closedBall
    intro x h
    rw [mem_closedBall,dist_zero_right]
    exact a x h
  · unfold ψ
    rw [integral_fintype_prod_volume_eq_prod]
    simp [n]

end SpatialBarrier

end

/-! ### RadiusTest -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier

variable {Ω S K ι : Type*} [MeasurableSpace Ω]
    [Fintype S] [Fintype K] [Fintype ι] [DecidableEq ι]

theorem radiusTest (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (u₀ : Ω → S → ℝ) (u : ℝ → Ω → S → ℝ) (p : ℝ → Ω → K → S → ℝ)
    (sol : RenormalizedAverages μ R d u₀ u (fun t x => rootGradient (u t x) (p t x)))
    (m0 : Measurable u₀) (mu : Measurable (Function.uncurry u))
    (mp : Measurable (Function.uncurry p))
    (energy : ∀ a b, 0 ≤ a → 0 ≤ b → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (uIoc a b)).prod μ))
    (r : ℝ) (pr : 0 < r)
    (B : Set (ι → S → ℝ)) (cb : IsCompact B) (pb : volume B ≠ 0) :
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b → ∀ W : (ι → S → ℝ) → ℝ,
      ContDiff ℝ 1 W → HasCompactSupport W → (∀ z, z ∉ B → W z = 0) →
      let ρ := Measure.pi (fun _ : ι => μ)
      let m := (volume.restrict (Ioc a b)).prod ρ
      let z := fun q : ℝ × (ι → Ω) => u q.1 ∘ q.2
      ∀ F : ℝ × (ι → Ω) → ℝ, Integrable F m →
      (∀ ψ : ι → (S → ℝ) → ℝ, (∀ i, ContDiff ℝ 2 (ψ i)) →
        (∀ i, HasCompactSupport (ψ i)) → (∀ i x, 0 ≤ ψ i x) →
        (∀ i, ∫ x, ψ i x = 1) → (∀ i x, r < ‖x‖ → ψ i x = 0) →
        ∀ᵐ q ∂m, kernelRate (slotConvolution ψ W) R d (z q)
          (fun i => rootGradient (z q i) (p q.1 (q.2 i))) ≤
          kernelReaction (slotConvolution ψ W) R (z q)+F q) →
      (∫ x, W (u b ∘ x) ∂ρ)-(∫ x, W (u a ∘ x) ∂ρ) ≤
        (∫ q, kernelReaction W R (z q) ∂m)+∫ q, F q ∂m := by
  let s := fun n : ℕ => min r (1 / ((n:ℝ)+1))
  have sp (n) : 0 < s n := lt_min pr (by positivity)
  choose f sm cp np mass supp using fun n => slotMollifier S (sp n)
  let ψ := fun n (_ : ι) => f n
  have : ∀ n, IsProbabilityMeasure (displacement (ψ n)) := fun n =>
    displacementProb _ (fun _ => np n) (fun _ => mass n)
  have bd (n) := displacementSmall (ψ n) (sp n).le (fun _ => (sm n).continuous) (fun _ => supp n)
  have unit (n) : ∀ᵐ y ∂displacement (ψ n), ‖y‖ ≤ 1 :=
    (bd n).mono fun _ h => h.trans ((min_le_right _ _).trans (by
      exact div_le_self zero_le_one (by simp)))
  have small (ε : ℝ) (ep : 0 < ε) :
      ∀ᶠ n in atTop, ∀ᵐ y ∂displacement (ψ n), ‖y‖ < ε := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ep)] with n hn
    exact (bd n).mono fun _ h => lt_of_le_of_lt (h.trans (min_le_right _ _)) hn
  choose T good law using fun n => convolvedTest μ R hR d u₀ u p sol m0 mu mp energy
    (ψ n) (fun _ => sm n) (fun _ => cp n) (fun _ => np n) B cb pb
  refine ⟨{t | ∀ n, t ∈ T n},ae_all_iff.mpr good,?_⟩
  intro a ha b hb a0 ab W sw kw out ρ m z F fi pay
  let v := fun q : ℝ × (ι → Ω) => p q.1 ∘ q.2
  have mz : Measurable z := Measurable.of_eval fun i => mu.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have mv (i) : Measurable (fun q => v q i) := mp.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have en (i) : Integrable (fun q => ‖v q i‖^2) m := by
    have e := energy a b a0 (a0.trans ab)
    rw [uIoc_of_le ab] at e
    exact (((MeasurePreserving.id (volume.restrict (Ioc a b))).prod
      (measurePreserving_eval (fun _ : ι => μ) i)).integrable_comp e.aestronglyMeasurable).mpr e
  have mt (t : ℝ) : Measurable (fun x : ι → Ω => u t ∘ x) :=
    Measurable.of_eval fun i => mu.comp (measurable_const.prodMk (measurable_pi_apply i))
  have c (n) (_ : ι) : ContDiff ℝ 2 (f n) := (sm n).of_le (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
  refine removeRadius m R hR d z v mz mv en B cb pb W sw kw out ψ c
    (fun n _ => cp n) (fun n _ => np n) unit small ρ _ _ (mt a) (mt b) F fi ?_ ?_
  · intro n
    have e := law n a (ha n) b (hb n) a0 (a0.trans ab) W sw.continuous out
    dsimp only at e ⊢
    rw [intervalIntegral.integral_of_le ab] at e
    exact (integral_prod _ (convolvedIntegrable m R hR d z v
      (fun i => (measurable_pi_apply i).comp mz) mv en (ψ n) (c n) (fun _ => cp n)
      (fun _ => np n) B cb pb W sw.continuous out)).trans e
  · exact fun n => pay (ψ n) (c n) (fun _ => cp n) (fun _ => np n) (fun _ => mass n)
      (fun _ x h => supp n x (lt_of_le_of_lt (min_le_left _ _) h))

end SpatialBarrier

end

/-! ### SampledFisher -/

section

open MeasureTheory Set Filter
namespace SpatialBarrier

variable {Ω S K : Type*} [MeasurableSpace Ω] [Fintype S] [Fintype K]

noncomputable def fisherSum (v : K → S → ℝ) : ℝ := ∑ l, ∑ j, (v l j)^2

theorem sampledFisher (ι : Type*) [Fintype ι] (τ : Measure ℝ) [SigmaFinite τ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ → Ω → K → S → ℝ)
    (mp : Measurable (Function.uncurry p))
    (en : Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2) (τ.prod μ)) (C : ℝ) :
    Integrable (fun q : ℝ × (ι → Ω) => C*(∑ i, fisherSum (p q.1 (q.2 i))))
      (τ.prod (Measure.pi (fun _ : ι => μ))) ∧
    (∫ q : ℝ × (ι → Ω), C*(∑ i, fisherSum (p q.1 (q.2 i))) ∂τ.prod (Measure.pi (fun _ : ι => μ))) =
      C*(Fintype.card ι : ℝ)*(∫ q, fisherSum (p q.1 q.2) ∂τ.prod μ) := by
  let m := τ.prod (Measure.pi (fun _ : ι => μ))
  let f := fun q : ℝ × Ω => fisherSum (p q.1 q.2)
  have h : Integrable f (τ.prod μ) := by
    unfold f fisherSum
    refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun j _ =>
      en.mono' ((((measurable_pi_apply j).comp ((measurable_pi_apply l).comp mp)).pow_const
        2).aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (p q.1 q.2 l) j).trans
      (norm_le_pi_norm (p q.1 q.2) l)) _
  let g := fun (i : ι) (q : ℝ × (ι → Ω)) => (q.1,q.2 i)
  have law (i) : MeasurePreserving (g i) m (τ.prod μ) :=
    (MeasurePreserving.id τ).prod (measurePreserving_eval (fun _ : ι => μ) i)
  have hi (i) : Integrable (fun q => f (g i q)) m :=
    ((law i).integrable_comp h.aestronglyMeasurable).mpr h
  have e (i) : (∫ q, f (g i q) ∂m) = ∫ q, f q ∂τ.prod μ := by
    have a : AEStronglyMeasurable f (m.map (g i)) := (law i).map_eq.symm ▸ h.aestronglyMeasurable
    exact (integral_map (law i).measurable.aemeasurable a).symm.trans (by rw [(law i).map_eq])
  change Integrable (fun q => C*(∑ i, f (g i q))) m ∧
    (∫ q, C*(∑ i, f (g i q)) ∂m) = C*(Fintype.card ι : ℝ)*(∫ q, f q ∂τ.prod μ)
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  simp [e,mul_assoc]

end SpatialBarrier

end

/-! ### EntryCompact -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

open Network

variable {S E K : Type*} [Fintype S] [Fintype E] [Fintype K] {q : S → ℝ}
    {N : Network S E} {F : Set (S → ℝ)} {g : (S → ℝ) → ℝ}

theorem compactField (hq : N.Balanced q) (c : IsCompact F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ F, (∀ i, 0 < x i) →
      ‖N.field x‖ ≤ C*√(N.dissipation x q) := by
  let m := fun x e => |monomial (x/q) (N.src e)| + |monomial (x/q) (N.dst e)|
  have cm : Continuous (fun x => ∑ e, m x e) := by
    have f (i) : Continuous (fun x : S → ℝ => (x/q) i) := by
      simp only [Pi.div_apply]
      exact (continuous_apply _).div_const _
    unfold m monomial
    fun_prop
  obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn cm.continuousOn
  let b := fun i => (∑ e, N.flux q e*(N.dst e i : ℝ)^2)*(4*|A|)
  refine ⟨∑ i, √(b i),Finset.sum_nonneg fun _ _ => sqrt_nonneg _,?_⟩
  intro x h xp
  have k (e) : m x e ≤ |A| :=
    (Finset.single_le_sum (fun j _ => show 0 ≤ m x j from
      add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ e)).trans
      (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (a x h))).trans (le_abs_self _))
  have t (i) := N.driftSquare hq xp i |A|
    (fun e => (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (k e)))
    (fun e => (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (k e)))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have w := sqrt_le_sqrt (t i)
  rw [sqrt_sq_eq_abs,← mul_assoc,sqrt_mul (by
    exact mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (N.fluxPos hq.1 e).le
      (sq_nonneg _)) (by positivity))] at w
  rw [Real.norm_eq_abs]
  exact w.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => √(b j)) (fun j _ => sqrt_nonneg _)
      (Finset.mem_univ i)) (sqrt_nonneg _))

theorem compactCurvature (d : S → ℝ) (c : IsCompact F)
    (sm : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ F, ∀ p : S → ℝ,
      |fderiv ℝ (fderiv ℝ g) x (fun i => 2*√(x i)*p i)
        (fun i => d i*(2*√(x i)*p i))| ≤ C*(∑ i, (p i)^2) := by
  obtain ⟨A,b⟩ := c.exists_bound_of_continuousOn (f := id) continuousOn_id
  let H := max 1 (√A)
  let L := max 1 ‖d‖
  have hp : 1 ≤ H := le_max_left _ _
  have lp : 1 ≤ L := le_max_left _ _
  have db (i) : |d i| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm d i).trans (le_max_right _ _)
  obtain ⟨M,mp,f⟩ := compactJet (f := g) c
    (fun _ _ => Eventually.of_forall fun _ => sm.contDiffAt) (L*H)
  refine ⟨4*M,by positivity,?_⟩
  intro y hy p
  have box (i) : √(y i) ≤ H := by
    have l := norm_le_pi_norm y i
    rw [Real.norm_eq_abs] at l
    exact (sqrt_le_sqrt (((le_abs_self _).trans l).trans (b y hy))).trans (le_max_right _ _)
  let ξ := fun i => 2*√(y i)*p i
  have e (i) : |ξ i| ≤ 2*√(y i)*|p i| := by
    unfold ξ
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*√(y i))]
  obtain ⟨v,w,eq,r,vb,wb,_,_⟩ := normalDirections hp lp box db (by positivity)
    (energySize p e)
  have k := f y hy v w vb wb
  change |fderiv ℝ (fderiv ℝ g) y ξ (fun i => d i * ξ i)| ≤ _
  rw [r,eq]
  have t := abs_le.mpr (rescaleMixed (t := 2*√(∑ i, (p i)^2)) k)
  rw [mul_pow,sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at t
  exact t.trans_eq (by ring)

end SpatialBarrier.Entry

end

/-! ### EntryScale -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S] {g : (S → ℝ) → ℝ} {H : ℝ}

noncomputable def dilate (H : ℝ) (g : (S → ℝ) → ℝ) (x : S → ℝ) :=
  H * g (H⁻¹ • x)

theorem dilateJet (hp : 0 < H) (sm : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    ContDiff ℝ ∞ (dilate H g) ∧ HasCompactSupport (dilate H g) ∧
    fderiv ℝ (dilate H g) = (fun x => fderiv ℝ g (H⁻¹ • x)) ∧
    ∀ x v r : S → ℝ, fderiv ℝ (fderiv ℝ (dilate H g)) x v r =
      fderiv ℝ (fderiv ℝ g) (H⁻¹ • x) (√(H⁻¹) • v) (√(H⁻¹) • r) := by
  have e (x : S → ℝ) : HasFDerivAt (fun y => H⁻¹ • y)
      (H⁻¹ • ContinuousLinearMap.id ℝ (S → ℝ)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul H⁻¹
  have a : fderiv ℝ (dilate H g) = (fun x => fderiv ℝ g (H⁻¹ • x)) := by
    funext x
    have d := (sm.differentiable (by decide) (H⁻¹ • x)).hasFDerivAt
    refine (((d.comp x (e x)).const_smul H).fderiv).trans ?_
    ext v
    simp [hp.ne']
  have k : HasCompactSupport (fun x => g (H⁻¹ • x)) :=
    kg.comp_homeomorph (Homeomorph.smulOfNeZero H⁻¹ (inv_ne_zero hp.ne'))
  refine ⟨by unfold dilate; fun_prop,HasCompactSupport.mul_left k,a,?_⟩
  intro x v r
  have s : ContDiff ℝ 1 (fderiv ℝ g) := sm.fderiv_right (by decide)
  have d := (s.differentiable (by decide) (H⁻¹ • x)).hasFDerivAt
  rw [a]
  have b : fderiv ℝ (fun y => fderiv ℝ g (H⁻¹ • y)) x =
      (fderiv ℝ (fderiv ℝ g) (H⁻¹ • x)).comp
        (H⁻¹ • ContinuousLinearMap.id ℝ (S → ℝ)) := (d.comp x (e x)).fderiv
  rw [b]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,← mul_assoc,
    Real.mul_self_sqrt (inv_nonneg.mpr hp.le)]

theorem dilateBound (sm : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) (d : S → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ x p : S → ℝ,
      |fderiv ℝ (fderiv ℝ (dilate H g)) x (fun i => 2*√(x i)*p i)
        (fun i => d i*(2*√(x i)*p i))| ≤ C*(∑ i, (p i)^2) := by
  obtain ⟨C,cp,h⟩ := compactCurvature d (show IsCompact (tsupport g) from kg) sm
  refine ⟨C,cp,?_⟩
  intro H hp x p
  rw [(dilateJet hp sm kg).2.2.2]
  by_cases b : H⁻¹ • x ∈ tsupport g
  · have e : √(H⁻¹) • (fun i => 2*√(x i)*p i) =
        fun i => 2*√((H⁻¹ • x) i)*p i := by
      ext i
      simp only [Pi.smul_apply,smul_eq_mul,sqrt_mul (inv_nonneg.mpr hp.le)]
      ring
    have a : √(H⁻¹) • (fun i => d i*(2*√(x i)*p i)) =
        fun i => d i*(2*√((H⁻¹ • x) i)*p i) := by
      ext i
      simp only [Pi.smul_apply,smul_eq_mul,sqrt_mul (inv_nonneg.mpr hp.le)]
      ring
    rw [e,a]
    exact h _ b p
  have z : H⁻¹ • x ∉ tsupport (fderiv ℝ g) := fun v => b (tsupport_fderiv_subset ℝ v)
  rw [fderiv_of_notMem_tsupport ℝ z]
  simp only [zero_apply,abs_zero]
  exact mul_nonneg cp (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end SpatialBarrier.Entry

end

/-! ### ResidualSquare -/

section

open Finset

namespace SpatialBarrier

variable {S : Type*}

/-- The residual budget works at zero concentrations as well. -/
theorem rootResidual (s : Finset S) (u a p : S → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, a i * (2 * Real.sqrt (u i) * p i)) ^ 2 ≤
      4 * (∑ i ∈ s, (a i)^2 * u i) * ∑ i ∈ s, (p i)^2 := by
  have eq : (∑ i ∈ s, (a i * (2 * Real.sqrt (u i)))^2) =
      4 * ∑ i ∈ s, (a i)^2 * u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (hu i hi)]
    ring
  rw [← eq]
  simpa only [mul_assoc] using!
    sum_mul_sq_le_sq_mul_sq s (fun i => a i * (2 * Real.sqrt (u i))) p

/-- Retain half the distinguished square. The other coordinates cost
only their concentration-weighted coefficient squares times root energy. -/
theorem retainDiagonal (s : Finset S) (u a p d : S → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i)
    (x D : ℝ) (hd : 0 < D) :
    (D^2 * x^2 - 4 * (D^2 * (∑ i ∈ s, (a i)^2 * u i) +
      ∑ i ∈ s, (a i * d i)^2 * u i) * ∑ i ∈ s, (p i)^2) / (2 * D) ≤
    (x + ∑ i ∈ s, a i * (2 * Real.sqrt (u i) * p i)) *
      (D * x + ∑ i ∈ s, (a i * d i) * (2 * Real.sqrt (u i) * p i)) := by
  let b := ∑ i ∈ s, a i * (2 * Real.sqrt (u i) * p i)
  let c := ∑ i ∈ s, (a i * d i) * (2 * Real.sqrt (u i) * p i)
  have h := mul_le_mul_of_nonneg_left (rootResidual s u a p hu) (sq_nonneg D)
  have k := rootResidual s u (fun i => a i * d i) p hu
  apply (div_le_iff₀ (by positivity : 0 < 2 * D)).mpr
  have hh := sq_nonneg (D * x + D * b + c)
  dsimp only [b, c] at hh
  linarith only [h, k, hh]

end SpatialBarrier

end

/-! ### EntryMass -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S] {w x : S → ℝ} {H : ℝ}

noncomputable def mass (w : S → ℝ) : (S → ℝ) →L[ℝ] ℝ :=
  ∑ i, w i • ContinuousLinearMap.proj i

theorem massEq (w x : S → ℝ) : mass w x = ∑ i, w i * x i := by
  simp [mass,sum_apply]

theorem massNonneg (wp : ∀ i, 0 < w i) (xp : ∀ i, 0 ≤ x i) :
    0 ≤ mass w x :=
  (Finset.sum_nonneg fun i _ => mul_nonneg (wp i).le (xp i)).trans_eq (massEq w x).symm

noncomputable def cost (w d : S → ℝ) := 8 * ∑ i, w i * (d i)^2

theorem costPos (wp : ∀ i, 0 < w i) (d : S → ℝ) :
    0 ≤ cost w d :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (wp i).le (sq_nonneg _))

theorem massGradient (wp : ∀ i, 0 < w i) (xp : ∀ i, 0 ≤ x i)
    (hp : 0 < H) (box : mass w x ≤ 2*H) (d p : S → ℝ) :
    (-(mass w (fun i => d i * (2 * √(x i) * p i)))/H)^2 ≤
        cost w d/H * ∑ i, p i ^ 2 := by
  let D := ∑ i, w i * (d i)^2
  have dn : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (wp i).le (sq_nonneg _)
  have b (i) : w i * (d i)^2 ≤ D :=
    Finset.single_le_sum (fun j _ => mul_nonneg (wp j).le (sq_nonneg _)) (Finset.mem_univ i)
  have c : (∑ i, (w i*d i)^2 * x i) ≤ D*(2*H) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left box dn)
    rw [massEq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (show (w i*d i)^2 * x i = (w i*(d i)^2)*(w i*x i) by ring).trans_le
      (mul_le_mul_of_nonneg_right (b i) (mul_nonneg (wp i).le (xp i)))
  have g := (rootResidual Finset.univ x (fun i => w i*d i) p (fun i _ => xp i)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 4))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [div_pow,neg_sq,massEq]
  simp only [← mul_assoc] at g ⊢
  refine (div_le_div_of_nonneg_right g (sq_nonneg H)).trans_eq ?_
  change _ = 8 * D / H * _
  field_simp
  ring

end SpatialBarrier.Entry

end

/-! ### EntryCutoff -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S] {w x : S → ℝ} {H : ℝ}

noncomputable def level (w : S → ℝ) (H : ℝ) (x : S → ℝ) := 2 + (-H⁻¹ • mass w) x

noncomputable def cutoff (w : S → ℝ) (H : ℝ) (x : S → ℝ) := smoothTransition (level w H x)

theorem levelEq (w x : S → ℝ) (H : ℝ) :
    level w H x = 2 - mass w x / H := by
  simp [level,div_eq_mul_inv,sub_eq_add_neg,mul_comm]

theorem cutoffSmooth (w x : S → ℝ) (H : ℝ) : SmoothNear (cutoff w H) x :=
  Eventually.of_forall fun _ => smoothTransition.contDiff.contDiffAt.comp _
    (by unfold level; fun_prop : ContDiffAt ℝ ∞ (level w H) _)

theorem cutoffRange (w x : S → ℝ) (H : ℝ) :
    0 ≤ cutoff w H x ∧ cutoff w H x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem cutoffOne (h : 0 < H) (a : mass w x ≤ H) : cutoff w H x = 1 := by
  apply smoothTransition.one_of_one_le
  rw [levelEq]
  linarith only [(div_le_one h).mpr a]

theorem cutoffZero (h : 0 < H) (a : 2*H ≤ mass w x) : cutoff w H x = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [levelEq]
  exact sub_nonpos.mpr ((le_div_iff₀ h).mpr a)

theorem cutoffJet (w x : S → ℝ) (H : ℝ) (v r : S → ℝ) :
    fderiv ℝ (cutoff w H) x v = deriv smoothTransition (level w H x) * (-(mass w v)/H) ∧
    fderiv ℝ (fderiv ℝ (cutoff w H)) x v r =
      deriv (deriv smoothTransition) (level w H x) * (-(mass w v)/H) * (-(mass w r)/H) := by
  have e : fderiv ℝ (level w H) = fun _ => -H⁻¹ • mass w := by
    funext y
    exact ((-H⁻¹ • mass w).hasFDerivAt.const_add 2).fderiv
  have a : SmoothNear (level w H) x := Eventually.of_forall fun _ => by unfold level; fun_prop
  have b : SmoothNear smoothTransition (level w H x) :=
    Eventually.of_forall fun _ => smoothTransition.contDiff.contDiffAt
  unfold cutoff
  rw [scalarSlope a.self_of_nhds b.self_of_nhds,scalarMixed a b,e]
  simp [div_eq_mul_inv,mul_comm]

theorem cutoffBound :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0:ℝ) 2, |deriv smoothTransition t| ≤ L ∧
      |deriv (deriv smoothTransition) t| ≤ L := by
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have d : ContDiff ℝ 1 (deriv smoothTransition) := (c.of_le (by decide)).deriv'
  obtain ⟨A,a⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    d.continuous.continuousOn
  obtain ⟨B,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (d.continuous_deriv (by decide)).continuousOn
  refine ⟨max |A| |B|, (abs_nonneg _).trans (le_max_left _ _),fun t h => ?_⟩
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (deriv (deriv smoothTransition) t)]
  exact ⟨((a _ h).trans (le_abs_self A)).trans (le_max_left _ _),
    ((b _ h).trans (le_abs_self B)).trans (le_max_right _ _)⟩

end SpatialBarrier.Entry

end

/-! ### EntryFrac -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

noncomputable def frac (δ t : ℝ) := δ*t⁻¹

theorem fracJet {δ t : ℝ} (p : 0 < t) :
    SmoothNear (frac δ) t ∧ deriv (frac δ) t = δ*(-(t^2)⁻¹) ∧
    deriv (deriv (frac δ)) t = 2*δ/t^3 := by
  have e : deriv (frac δ) =ᶠ[𝓝 t] fun s => δ*(-(s^2)⁻¹) := by
    filter_upwards [lt_mem_nhds p] with s h
    exact ((hasDerivAt_inv h.ne').const_mul δ).deriv
  refine ⟨?_,e.eq_of_nhds,?_⟩
  · filter_upwards [lt_mem_nhds p] with s h
    exact contDiffAt_const.mul (contDiffAt_id.inv h.ne')
  rw [e.deriv_eq]
  have j := (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 p.ne')).neg.const_mul δ).deriv
  refine j.trans ?_
  norm_num
  field_simp

theorem fracSquare {δ a d : ℝ} (da : 0 < a) (dp : 0 < d) (z A B h b : ℝ) :
    -((h*z + B*A + (A*B + z*h)) * frac δ a +
      (B*z + z*B) * (δ*(-(a^2)⁻¹)*b) +
      ((A*z + z*A) * (δ*(-(a^2)⁻¹)*(d*b)) +
      z*z*(2*δ/a^3*b*(d*b)))) =
    frac δ a * (((d*A-B)^2 - (2*d*(z*b/a)-(d*A+B))^2)/(2*d) - 2*z*h) := by
  unfold frac
  field_simp
  ring

theorem fracLower {δ a d : ℝ} (da : 0 < a) (dp : 0 < d) (δp : 0 < δ)
    (small : δ ≤ a) (z A B h b : ℝ) :
    frac δ a * (((d*A-B)^2 - (2*d*(z*b/a)-(d*A+B))^2)/(2*d) - 2*z*h)
      ≤ d*A^2 + B^2/d + 2*|z*h| := by
  have hp : 0 ≤ frac δ a := mul_nonneg δp.le (inv_pos.mpr da).le
  have hu : frac δ a ≤ 1 := by
    unfold frac
    rw [← div_eq_mul_inv]
    exact (div_le_one da).mpr small
  refine (mul_le_mul_of_nonneg_left ?_ hp).trans
    (mul_le_of_le_one_left (by positivity) hu)
  have b' : ((d*A-B)^2 - (2*d*(z*b/a)-(d*A+B))^2)/(2*d) ≤ d*A^2 + B^2/d := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith only [sq_nonneg (2*d*(z*b/a)-(d*A+B)),sq_nonneg (d*A+B)]
  linarith only [b',neg_le_abs (z*h)]

end SpatialBarrier.Entry

end

/-! ### EntryJet -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S]
    {x : S → ℝ} {δ : ℝ} {i : S} {χ : (S → ℝ) → ℝ}

noncomputable def shift (i : S) (δ : ℝ) (x : S → ℝ) := δ + x i

noncomputable def test (χ : (S → ℝ) → ℝ) (i : S) (δ : ℝ) (x : S → ℝ) :=
  χ x*χ x*frac δ (shift i δ x)

theorem shiftJet (i : S) (δ : ℝ) : fderiv ℝ (shift i δ) =
    fun _ => (ContinuousLinearMap.proj i : (S → ℝ) →L[ℝ] ℝ) := by
  funext x
  exact ((ContinuousLinearMap.proj i : (S → ℝ) →L[ℝ] ℝ).hasFDerivAt.const_add δ).fderiv

theorem testParts (c : SmoothNear χ x) (p : 0 < shift i δ x) :
    SmoothNear (fun y => χ y*χ y) x ∧ SmoothNear (shift i δ) x ∧
    SmoothNear (fun y => frac δ (shift i δ y)) x := by
  have s : ContDiff ℝ ∞ (shift i δ) := by unfold shift; fun_prop
  refine ⟨c.mono (fun _ t => t.mul t),Eventually.of_forall fun _ => s.contDiffAt,?_⟩
  filter_upwards [s.continuous.continuousAt.eventually (lt_mem_nhds p)] with y h
  exact (fracJet (δ := δ) h).1.self_of_nhds.comp y s.contDiffAt

theorem testSlope (c : SmoothNear χ x) (p : 0 < shift i δ x) (v : S → ℝ)
    (zero : fderiv ℝ χ x v = 0) :
    fderiv ℝ (test χ i δ) x v = χ x*χ x*(δ*(-((shift i δ x)^2)⁻¹)*v i) := by
  obtain ⟨a,b,g⟩ := testParts c p
  obtain ⟨q,r,_⟩ := fracJet (δ := δ) p
  unfold test
  rw [productSlope a.self_of_nhds g.self_of_nhds,productSlope c.self_of_nhds c.self_of_nhds,
    zero,zero_mul,mul_zero,add_zero,zero_mul,zero_add,scalarSlope b.self_of_nhds
      q.self_of_nhds,r,shiftJet]
  rfl

theorem testMixed (c : SmoothNear χ x) (δp : 0 < δ) (xp : 0 ≤ x i)
    (v w : S → ℝ) {d : ℝ} (dp : 0 < d) (dw : w i = d*v i) :
    -fderiv ℝ (fderiv ℝ (test χ i δ)) x v w ≤
      d*(fderiv ℝ χ x v)^2 + (fderiv ℝ χ x w)^2/d +
      2*|χ x*fderiv ℝ (fderiv ℝ χ) x v w| := by
  have s : δ ≤ shift i δ x := le_add_of_nonneg_right xp
  have p := δp.trans_le s
  obtain ⟨a,b,g⟩ := testParts c p
  obtain ⟨q,r,t⟩ := fracJet (δ := δ) p
  unfold test
  rw [productMixed a g,productMixed c c,productSlope c.self_of_nhds c.self_of_nhds,
    productSlope c.self_of_nhds c.self_of_nhds,scalarSlope b.self_of_nhds q.self_of_nhds,
    scalarSlope b.self_of_nhds q.self_of_nhds,scalarMixed b q,r,t,shiftJet]
  simp only [ContinuousLinearMap.proj_apply,fderiv_const_apply,zero_apply,
    mul_zero,add_zero,dw]
  rw [fracSquare p dp]
  exact fracLower p dp δp s _ _ _ _ _


end SpatialBarrier.Entry

end

/-! ### EntryExtension -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S] {w x : S → ℝ} {H δ : ℝ}

theorem massMember (wp : ∀ i, 0 < w i) (xp : ∀ i, 0 ≤ x i) (j : S) :
    w j*x j ≤ mass w x := by
  rw [massEq]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (wp k).le (xp k)) (Finset.mem_univ j)

theorem testOff (hp : 0 < H) (a : 2*H < mass w x) (i : S) (δ : ℝ) :
    test (cutoff w H) i δ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(mass w).continuous.continuousAt.eventually (lt_mem_nhds a)] with y h
  simp [test,cutoffZero hp (le_of_lt h)]

theorem extension (wp : ∀ i, 0 < w i) (hp : 0 < H) (δp : 0 < δ) (i : S) :
    ∃ g : (S → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x : S → ℝ, (∀ j, 0 ≤ x j) → g =ᶠ[𝓝 x] test (cutoff w H) i δ := by
  let a := fun (x : S → ℝ) j => (4*x j+2*δ)/δ
  let b := fun (x : S → ℝ) j => 2+2*H - w j*x j
  have c (j) : ContDiff ℝ ∞ (fun x => a x j) := by unfold a; fun_prop
  have d (j) : ContDiff ℝ ∞ (fun x => b x j) := by unfold b; fun_prop
  let f := fun x => ∏ j, smoothTransition (a x j)*smoothTransition (b x j)
  have cf : ContDiff ℝ ∞ f := contDiff_prod
    (f := fun j x => smoothTransition (a x j)*smoothTransition (b x j))
    fun j _ => (smoothTransition.contDiff.comp (c j)).mul (smoothTransition.contDiff.comp (d j))
  let V := test (cutoff w H) i δ
  let g := fun x => f x*V x
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases h : 0 < shift i δ x
    · obtain ⟨q,_,r⟩ := testParts (cutoffSmooth w x H) h
      exact cf.contDiffAt.mul (q.self_of_nhds.mul r.self_of_nhds)
    have t : a x i < 0 := by
      apply div_neg_of_neg_of_pos _ δp
      unfold shift at h
      linarith
    have e : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(c i).continuous.continuousAt.eventually (gt_mem_nhds t)] with y hy
      have z : f y = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [smoothTransition.zero_of_nonpos (le_of_lt hy),zero_mul])
      simp [g,z]
    exact contDiffAt_const.congr_of_eventuallyEq e
  · refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := fun _ : S => -δ) (b := fun j => (2+2*H)/w j))
      (isClosed_tsupport g) (closure_minimal ?_ isClosed_Icc)
    intro x hx
    have nz (j : S) : smoothTransition (a x j)*smoothTransition (b x j) ≠ 0 := by
      intro z
      have t : f x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) z
      exact hx (by simp [g,t])
    constructor
    · intro j
      change -δ ≤ x j
      by_contra! h
      have t : a x j ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) δp.le
      exact nz j (by rw [smoothTransition.zero_of_nonpos t,zero_mul])
    · intro j
      apply (le_div_iff₀ (wp j)).mpr
      by_contra! h
      have t : b x j ≤ 0 := by unfold b; linarith
      exact nz j (by rw [smoothTransition.zero_of_nonpos t,mul_zero])
  intro x xp
  rcases le_or_gt (mass w x) (2*H) with q|q
  · have e : ∀ᶠ y in 𝓝 x, ∀ j, 1 < a y j ∧ 1 < b y j := by
      refine eventually_all.mpr fun j => Filter.Eventually.and
        ((c j).continuous.continuousAt.eventually (lt_mem_nhds ?_))
        ((d j).continuous.continuousAt.eventually (lt_mem_nhds ?_))
      · exact (lt_div_iff₀ δp).mpr (by linarith [xp j])
      · unfold b
        linarith [(massMember wp xp j).trans q]
    filter_upwards [e] with y hy
    have z : f y = 1 := Finset.prod_eq_one fun j _ => by
      rw [smoothTransition.one_of_one_le (hy j).1.le,smoothTransition.one_of_one_le (hy j).2.le,
        one_mul]
    exact (congrArg (fun t => t * V y) z).trans (one_mul _)
  filter_upwards [testOff hp q i δ] with y hy
  change V y = 0 at hy
  change f y * V y = V y
  rw [hy,mul_zero]

end SpatialBarrier.Entry

end

/-! ### EntryInvariant -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {v w : S → ℝ}
    {N : Network S E} {g : (S → ℝ) → ℝ}

def InvariantCut (w v : S → ℝ) (g : (S → ℝ) → ℝ) : Prop :=
  ∀ x : S → ℝ, (∀ j, 0 ≤ x j) → g =ᶠ[𝓝 x]
    fun y => mass v y * (cutoff w 1 y * cutoff w 1 y)

theorem buildCut (wp : ∀ i, 0 < w i) (v : S → ℝ) :
    ∃ g : (S → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ InvariantCut w v g := by
  rcases isEmpty_or_nonempty S with a|b
  · refine ⟨fun _ => 0,contDiff_const,Set.Subsingleton.isCompact
      (fun _ _ _ _ => Subsingleton.elim _ _),fun _ _ => ?_⟩
    exact Eventually.of_forall fun _ => by simp [massEq]
  obtain ⟨i⟩ := b
  obtain ⟨f,s,k,e⟩ := extension wp one_pos one_pos i
  let A := fun y => mass v y * shift i 1 y
  have sm : ContDiff ℝ ∞ A := by unfold A shift; fun_prop
  refine ⟨fun y => A y * f y,sm.mul s,HasCompactSupport.mul_left k,?_⟩
  intro x xp
  have p : 0 < shift i 1 x := add_pos_of_pos_of_nonneg one_pos (xp i)
  have c : Continuous (shift i 1) := by unfold shift; fun_prop
  filter_upwards [e x xp,c.continuousAt.eventually (lt_mem_nhds p)] with y h t
  have t' : shift i 1 y ≠ 0 := ne_of_gt t
  rw [h,test,frac,one_mul]
  unfold A
  field_simp

theorem invariantCutJet (sg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g)
    (h : InvariantCut w v g) (hw : N.Invariant w) (hv : N.Invariant v)
    {x : S → ℝ} (xp : ∀ j, 0 ≤ x j) {H : ℝ} (hp : 0 < H) :
    |dilate H g x| ≤ |mass v x| ∧ fderiv ℝ (dilate H g) x (N.field x) = 0 ∧
    (mass w x < H → dilate H g =ᶠ[𝓝 x] mass v) := by
  have a : Continuous (fun y : S → ℝ => H⁻¹ • y) := by fun_prop
  let z := H⁻¹ • x
  have t := h z (fun j => mul_nonneg (inv_pos.mpr hp).le (xp j))
  have eq : dilate H g =ᶠ[𝓝 x] fun y =>
      mass v y * (cutoff w 1 (H⁻¹ • y) * cutoff w 1 (H⁻¹ • y)) := by
    filter_upwards [a.continuousAt.eventually t] with y e
    rw [dilate,e,map_smul,smul_eq_mul,← mul_assoc H,mul_inv_cancel_left₀ hp.ne']
  refine ⟨?_,?_,?_⟩
  · have u := cutoffRange w z 1
    rw [eq.self_of_nhds,abs_mul,abs_of_nonneg (mul_nonneg u.1 u.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul u.2 u.2 u.1 zero_le_one).trans_eq
      (one_mul _))
  · have c := (cutoffSmooth w z 1).self_of_nhds
    have e : fderiv ℝ (cutoff w 1) z (N.field x) = 0 := by
      rw [(cutoffJet w z 1 (N.field x) 0).1,massEq,N.invariantField w hw]
      simp
    rw [(dilateJet hp sg kg).2.2.1]
    change fderiv ℝ g z _ = 0
    rw [t.fderiv_eq,productSlope (mass v).contDiff.contDiffAt (c.mul c),productSlope c c,
      e,(mass v).hasFDerivAt.fderiv,massEq v (N.field x),N.invariantField v hv]
    ring
  intro b
  have l : mass w z < 1 := by
    unfold z
    rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ hp,mul_one]
    exact b
  filter_upwards [eq,((mass w).continuous.comp a).continuousAt.eventually (gt_mem_nhds l)]
    with y r d
  rw [r,cutoffOne one_pos (le_of_lt d),one_mul,mul_one]

end SpatialBarrier.Entry

end

/-! ### EntryDiffusion -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

theorem absorb {A B d L z m n a b F : ℝ}
    (dp : 0 < d) (lp : 0 ≤ L) (zp : |z| ≤ 1)
    (ma : |m| ≤ L) (na : |n| ≤ L)
    (p : a^2 ≤ A * F) (q : b^2 ≤ B*F) :
    d*(m*a)^2 + (m*b)^2/d + 2*|z*(n*a*b)| ≤
      (d*L^2*A + L^2*B/d + L*(A+B))*F := by
  have l : m^2 ≤ L^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ma _
  have i : (m*a)^2 ≤ L^2*(A*F) := by
    rw [mul_pow]
    exact mul_le_mul l p (sq_nonneg _) (sq_nonneg _)
  have j : (m*b)^2 ≤ L^2*(B*F) := by
    rw [mul_pow]
    exact mul_le_mul l q (sq_nonneg _) (sq_nonneg _)
  have k : 2*|z*(n*a*b)| ≤ L*((A+B)*F) := by
    rw [mul_assoc n,← mul_assoc z,abs_mul,abs_mul z]
    have f : |z| * |n| ≤ L := (mul_le_mul zp na (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [mul_left_comm]
    refine mul_le_mul f ?_ (by positivity) lp
    rw [abs_mul]
    nlinarith only [p,q,sq_abs a,sq_abs b,sq_nonneg (|a|-|b|)]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left i dp.le)
    (div_le_div_of_nonneg_right j dp.le)) k).trans_eq (by ring)

variable {S : Type*} [Fintype S] {w x : S → ℝ} {H δ L : ℝ}

noncomputable def budget (w d : S → ℝ) (i : S) (L : ℝ) :=
  d i*L^2*cost w 1 + L^2*cost w d/d i + L*(cost w 1 + cost w d)

theorem curvature (wp : ∀ j, 0 < w j) (xp : ∀ j, 0 ≤ x j) (hp : 0 < H)
    (δp : 0 < δ) (i : S) (d p : S → ℝ) (dp : 0 < d i)
    (lp : 0 ≤ L) (bound : ∀ t ∈ Set.Icc (0:ℝ) 2,
      |deriv smoothTransition t| ≤ L ∧ |deriv (deriv smoothTransition) t| ≤ L) :
    -fderiv ℝ (fderiv ℝ (test (cutoff w H) i δ)) x
      (fun j => 2 * √(x j) * p j) (fun j => d j * (2 * √(x j) * p j)) ≤
      budget w d i L/H * ∑ j, p j ^ 2 := by
  let v := fun j => 2 * √(x j) * p j
  let r := fun j => d j * v j
  rcases le_or_gt (mass w x) (2*H) with box|off
  · have e : level w H x ∈ Set.Icc (0:ℝ) 2 := by
      rw [levelEq]
      exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr box),
        sub_le_self _ (div_nonneg (massNonneg wp xp) hp.le)⟩
    have a : (-(mass w v)/H)^2 ≤ cost w 1/H * ∑ j, p j^2 := by
      simpa only [Pi.one_apply,one_mul] using! massGradient wp xp hp box 1 p
    have z := cutoffRange w x H
    refine (testMixed (cutoffSmooth w x H) δp (xp i) v r dp rfl).trans ?_
    rw [(cutoffJet w x H v r).1,(cutoffJet w x H r v).1,(cutoffJet w x H v r).2]
    refine (absorb dp lp ((abs_of_nonneg z.1).trans_le z.2) (bound _ e).1
      (bound _ e).2 a (massGradient wp xp hp box d p)).trans_eq ?_
    unfold budget
    ring
  rw [(testOff hp off i δ).fderiv.fderiv_eq]
  simp
  have a := costPos wp 1
  have b := costPos wp d
  unfold budget
  positivity

end SpatialBarrier.Entry

end

/-! ### EntryLoss -/

section

open Real Filter Topology
namespace SpatialBarrier.Entry
open Network

variable {S E : Type*} [Fintype S] [Fintype E] (N : Network S E)

theorem ownLoss (i : S) (B : S → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : S → ℝ, (∀ j, 0 ≤ x j) → x ≤ B →
      -(N.field x i) ≤ C * x i := by
  classical
  let a := fun e j => N.src e j - (Pi.single i (1:ℕ) : S → ℕ) j
  let f := fun x => ∑ e, N.k e * monomial x (a e) * (N.src e i : ℝ)
  have h : Continuous f := by unfold f monomial; fun_prop
  obtain ⟨C,b⟩ := (isCompact_Icc (a := (0 : S → ℝ)) (b := B)).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro x xp xu
  have t := (le_abs_self (f x)).trans ((Real.norm_eq_abs _).symm.trans_le
    ((b x ⟨xp,xu⟩).trans (le_abs_self _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t (xp i))
  unfold f field
  rw [Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have p : 0 ≤ N.flux x e := mul_nonneg (N.positive e).le
    (Finset.prod_nonneg fun j _ => pow_nonneg (xp j) _)
  have w : -(N.flux x e * ((N.dst e i : ℝ) - (N.src e i : ℝ))) ≤
      N.flux x e * (N.src e i : ℝ) := by
    linarith only [mul_nonneg p (Nat.cast_nonneg (α := ℝ) (N.dst e i))]
  refine w.trans_eq ?_
  rcases Nat.eq_zero_or_pos (N.src e i) with z|z
  · simp [z]
  have eq : N.src e = a e + Pi.single i 1 := by
    ext j
    by_cases b : j = i
    · subst j
      simp [a,Nat.sub_add_cancel z]
    simp [a,Pi.single_apply,b]
  have y : monomial x (N.src e) = monomial x (a e) * x i := by
    rw [eq]
    simp only [monomial,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
    simp [Pi.single_apply,apply_ite]
  unfold flux
  rw [y]
  ring

end SpatialBarrier.Entry

end

/-! ### EntryReaction -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

noncomputable def charge (δ b : ℝ) := δ*b/(δ+b)^2

theorem chargeRange {δ b : ℝ} (dp : 0 < δ) (p : 0 ≤ b) :
    0 ≤ charge δ b ∧ charge δ b ≤ 1 := by
  unfold charge
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (by nlinarith [mul_nonneg dp.le p])⟩

variable {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {w x : S → ℝ} {H δ : ℝ}

theorem reaction (wp : ∀ i, 0 < w i) (inv : N.Invariant w)
    (i : S) (hp : 0 < H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ x : S → ℝ, (∀ j, 0 ≤ x j) →
      fderiv ℝ (test (cutoff w H) i δ) x (N.field x) ≤ C * charge δ (x i) := by
  obtain ⟨C,cp,h⟩ := ownLoss N i (fun j => 2*H/w j)
  refine ⟨C,cp,?_⟩
  intro δ δp x xp
  rcases le_or_gt (mass w x) (2*H) with q|q
  · have t := h x xp (fun j => (le_div_iff₀ (wp j)).mpr
      ((mul_comm _ _).trans_le ((massMember wp xp j).trans q)))
    have z : fderiv ℝ (cutoff w H) x (N.field x) = 0 := by
      rw [(cutoffJet w x H (N.field x) 0).1,massEq,N.invariantField w inv]
      simp
    have a : 0 < shift i δ x := add_pos_of_pos_of_nonneg δp (xp i)
    have dp : 0 ≤ δ * ((shift i δ x)^2)⁻¹ := by positivity
    have s := cutoffRange w x H
    have b : cutoff w H x * cutoff w H x ≤ 1 :=
      (mul_le_mul s.2 s.2 s.1 zero_le_one).trans_eq (one_mul _)
    rw [testSlope (cutoffSmooth w x H) a _ z,mul_neg,neg_mul,← mul_neg]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t dp)
      (mul_nonneg s.1 s.1)).trans ?_
    refine (mul_le_of_le_one_left (mul_nonneg dp (mul_nonneg cp (xp i))) b).trans_eq ?_
    unfold charge shift
    rw [div_eq_mul_inv]
    ring
  rw [(testOff hp q i δ).fderiv_eq,fderiv_const_apply,zero_apply]
  exact mul_nonneg cp (chargeRange δp (xp i)).1

end SpatialBarrier.Entry

end

/-! ### VelocityIntegrable -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier

variable {X S K : Type*} [MeasurableSpace X] [Fintype S] [Fintype K]

theorem velocityIntegrable (m : Measure X) [IsFiniteMeasure m]
    (R : (S → ℝ) → S → ℝ) (hR : Continuous R) (d : S → ℝ)
    (u : X → S → ℝ) (p : X → K → S → ℝ) (mu : Measurable u) (mp : Measurable p)
    (en : Integrable (fun x => ‖p x‖^2) m)
    (g : (S → ℝ) → ℝ) (sm : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) :
    Integrable (fun x => localVelocity R d g (u x) (rootGradient (u x) (p x))) m ∧
    Integrable (fun x => fderiv ℝ g (u x) (R (u x))) m ∧
    Integrable (fun x => fisherSum (p x)) m := by
  have h : ContDiff ℝ 2 g := sm.of_le (WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top))
  obtain ⟨C,_,b⟩ := translatedFisher (K := K) R hR d g h kg {0} (isCompact_singleton)
  have j (v : X → K → S → ℝ) (mv : Measurable v) (hv : Integrable (fun x => ‖v x‖^2) m) :
      Integrable (fun x => localVelocity R d g (u x) (rootGradient (u x) (v x))) m := by
    have q := (continuousRootVelocity (K := K) R hR d g h).measurable.comp
      ((measurable_const (a := (0 : S → ℝ))).prodMk (mu.prodMk mv))
    refine (((integrable_const (1:ℝ)).add hv).const_mul C).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · simpa [Function.comp_def] using! q.aestronglyMeasurable (μ := m)
    · simpa [Real.norm_eq_abs] using! b 0 (by simp) (u x) (v x)
  refine ⟨j p mp en,?_,?_⟩
  · have z : ∀ x, rootGradient (u x) (0 : K → S → ℝ) = 0 := by
      intro x
      ext
      simp [rootGradient]
    simpa [localVelocity,z] using! j (fun _ => 0) measurable_const (by simp)
  · unfold fisherSum
    refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ =>
      en.mono' ((((measurable_pi_apply i).comp ((measurable_pi_apply l).comp mp)).pow_const
        2).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (p x l) i).trans
      (norm_le_pi_norm (p x) l)) _

end SpatialBarrier

end

/-! ### EntryWeak -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {w d : S → ℝ} {H δ L : ℝ} {i : S}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}

theorem productNonneg (mu : Measurable (Function.uncurry u))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ j, 0 ≤ u t x j) (t : ℝ) :
    ∀ᵐ q ∂(volume.restrict (Ioc 0 t)).prod μ, ∀ j, 0 ≤ u q.1 q.2 j := by
  have a : MeasurableSet {z : ℝ × Ω | ∀ j, 0 ≤ u z.1 z.2 j} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const ((measurable_pi_apply j).comp mu)
  apply (Measure.ae_prod_iff_ae_ae a).mpr
  filter_upwards [ae_restrict_of_ae nn,ae_restrict_mem measurableSet_Ioc] with r h m
  exact h m.1.le

theorem initialTest (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (mu : Measurable (Function.uncurry u)) (mp : Measurable (Function.uncurry p))
    (energy : ∀ t, 0 ≤ t → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (Ioc 0 t)).prod μ))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ j, 0 ≤ u t x j)
    (pos : ∀ᵐ x ∂μ, ∀ j, 0 < u₀ x j)
    (wp : ∀ j, 0 < w j) (hp : 0 < H) (δp : 0 < δ)
    (dp : 0 < d i) (lp : 0 ≤ L)
    (bound : ∀ t ∈ Set.Icc (0:ℝ) 2,
      |deriv smoothTransition t| ≤ L ∧ |deriv (deriv smoothTransition) t| ≤ L)
    {C : ℝ} (pay : ∀ x : S → ℝ, (∀ j, 0 ≤ x j) →
      fderiv ℝ (test (cutoff w H) i δ) x (N.field x) ≤ C * charge δ (x i)) :
    ∀ᵐ t, 0 ≤ t →
      (∫ x, test (cutoff w H) i δ (u t x) ∂μ) ≤
        (∫ x, test (cutoff w H) i δ (u₀ x) ∂μ) +
        C * (∫ q, charge δ (u q.1 q.2 i) ∂(volume.restrict (Ioc 0 t)).prod μ) +
        budget w d i L * (∫ q, fisherSum (p q.1 q.2) ∂(volume.restrict (Ioc 0 t)).prod μ) / H := by
  obtain ⟨g,sm,kg,eq⟩ := extension wp hp δp i
  filter_upwards [sol.identity g sm kg,nn] with t h n tp
  let m := (volume.restrict (Ioc 0 t)).prod μ
  let V := fun q : ℝ × Ω => localVelocity N.field d g (u q.1 q.2)
    (rootGradient (u q.1 q.2) (p q.1 q.2))
  let r := fun q : ℝ × Ω => charge δ (u q.1 q.2 i)
  let f := fun q : ℝ × Ω => fisherSum (p q.1 q.2)
  have hq := productNonneg mu nn t
  obtain ⟨iv,_,ifish⟩ := velocityIntegrable m N.field N.continuousField d
    (Function.uncurry u) (Function.uncurry p) mu mp (energy t tp) g sm kg
  have ir : Integrable r m := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have z : Measurable (fun q : ℝ × Ω => u q.1 q.2 i) := (measurable_pi_apply i).comp mu
      unfold r charge
      fun_prop
    filter_upwards [hq] with q a
    have l := chargeRange δp (a i)
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg l.1).trans_le l.2)
  have ivy : Integrable V m := iv
  have ify : Integrable f m := ifish
  have hV : (∫ q, V q ∂m) ≤ C*(∫ q, r q ∂m) + budget w d i L/H*(∫ q, f q ∂m) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (ir.const_mul C) (ify.const_mul _)]
    refine integral_mono_ae ivy ((ir.const_mul C).add (ify.const_mul _)) ?_
    filter_upwards [hq] with q a
    have e := eq (u q.1 q.2) a
    unfold V localVelocity r f fisherSum
    rw [e.fderiv_eq,e.fderiv.fderiv_eq,sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine add_le_add (pay _ a) (Finset.sum_le_sum fun k _ => ?_)
    exact curvature wp a hp δp i d (p q.1 q.2 k) dp lp bound
  have g₀ := integral_congr_ae (pos.mono fun x h => (eq _ fun j => (h j).le).self_of_nhds)
  have gt := integral_congr_ae ((n tp).mono fun x a => (eq _ a).self_of_nhds)
  have tr := h tp
  rw [intervalIntegral.integral_of_le tp,← integral_prod V ivy,gt,g₀] at tr
  rw [tr,add_assoc, mul_div_right_comm (budget w d i L) _ H]
  exact add_le_add le_rfl hV

end SpatialBarrier.Entry

end

/-! ### EntryLimits -/

section

open MeasureTheory
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

noncomputable def height (n : ℕ) : ℝ := n+1
noncomputable def radius (n : ℕ) := 1/height n
noncomputable def zeroSet (b : ℝ) := if b = 0 then (1:ℝ) else 0

theorem heightPos (n : ℕ) : 0 < height n := by unfold height; positivity

theorem radiusPos (n : ℕ) : 0 < radius n := one_div_pos.mpr (heightPos n)

theorem heightTop : Tendsto height atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

theorem radiusZero : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem chargeZero (b : ℝ) : Tendsto (fun n => charge (radius n) b) atTop (𝓝 0) := by
  by_cases h : b = 0
  · simp [h,charge]
  simpa [charge] using! (radiusZero.mul_const b).div
    ((radiusZero.add_const b).pow 2) (by simp [h])

theorem fracZero (b : ℝ) : Tendsto (fun n => frac (radius n) (radius n+b))
    atTop (𝓝 (zeroSet b)) := by
  by_cases h : b = 0
  · simp [h,frac,zeroSet,mul_inv_cancel₀ (radiusPos _).ne']
  simpa [frac,zeroSet,h] using! radiusZero.mul
    ((radiusZero.add_const b).inv₀ (by simp [h]))

variable {X S : Type*} [MeasurableSpace X] [Fintype S]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → S → ℝ}

omit [Fintype S] in
theorem chargeIntegral (m : Measurable u) (p : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u x j) (i : S) :
    Tendsto (fun n => ∫ x, charge (radius n) (u x i) ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ x, charge (radius n) (u x i) ∂μ)
      atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ?_) (integrable_const _) (fun n => ?_) (Eventually.of_forall fun x =>
        chargeZero (u x i))
    · apply Measurable.aestronglyMeasurable
      unfold charge
      fun_prop
    filter_upwards [p] with x xp
    have q := chargeRange (radiusPos n) (xp i)
    rw [Real.norm_eq_abs,abs_of_nonneg q.1]
    exact q.2
  simpa using! h

theorem testIntegral (m : Measurable u) (p : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u x j) (i : S)
    (w : S → ℝ) (H : ℝ) :
    Tendsto (fun n => ∫ x, test (cutoff w H) i (radius n) (u x) ∂μ) atTop
      (𝓝 (∫ x, cutoff w H (u x)*cutoff w H (u x)*zeroSet (u x i) ∂μ)) := by
  have c : Continuous (cutoff w H) := continuous_iff_continuousAt.mpr
    fun y => (cutoffSmooth w y H).diff.continuousAt
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ?_) (integrable_const _) (fun n => ?_)
    (Eventually.of_forall fun x => (fracZero (u x i)).const_mul _)
  · apply Measurable.aestronglyMeasurable
    unfold test frac shift
    fun_prop
  filter_upwards [p] with x xp
  have a := cutoffRange w (u x) H
  have r : 0 < shift i (radius n) (u x) :=
    add_pos_of_pos_of_nonneg (radiusPos n) (xp i)
  have b : frac (radius n) (shift i (radius n) (u x)) ≤ 1 := by
    rw [frac,← div_eq_mul_inv]
    exact (div_le_one r).mpr (le_add_of_nonneg_right (xp i))
  have z : 0 ≤ frac (radius n) (shift i (radius n) (u x)) := mul_nonneg (radiusPos n).le (inv_pos.mpr r).le
  unfold test
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg a.1 a.1) z)]
  exact (mul_le_mul (mul_le_mul a.2 a.2 a.1 zero_le_one) b z
    (by norm_num)).trans_eq (by norm_num)

end SpatialBarrier.Entry

end

/-! ### CutoffTransfer -/

section

open MeasureTheory Filter

namespace SpatialBarrier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Bounded moments and conservation transfer to the uncut coordinate.
U is total conserved density, V its cutoff, u one weighted species,
v its cutoff with the same multiplier. No square integrability of u. -/
theorem cutoffTransfer (u v U V : ℕ → Ω → ℝ) (q M : ℝ)
    (hu : ∀ n, Integrable (u n) μ) (hv : ∀ n, Integrable (v n) μ)
    (hs : ∀ n, Integrable (fun x => v n x ^ 2) μ)
    (hU : ∀ n, Integrable (U n) μ) (hV : ∀ n, Integrable (V n) μ)
    (gap : ∀ n, ∀ᵐ x ∂μ, |u n x - v n x| ≤ U n x - V n x)
    (mass : ∀ n, (∫ x, U n x ∂μ) = M)
    (total : Tendsto (fun n => ∫ x, V n x ∂μ) atTop (nhds M))
    (first : Tendsto (fun n => ∫ x, v n x ∂μ) atTop (nhds q))
    (second : Tendsto (fun n => ∫ x, v n x ^ 2 ∂μ) atTop (nhds (q ^ 2))) :
    Tendsto (fun n => ∫ x, |u n x - q| ∂μ) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro e he
  have limit : Tendsto (fun n => e * (M - (∫ x, V n x ∂μ)) +
      ((∫ x, v n x ^ 2 ∂μ) - 2*q*(∫ x, v n x ∂μ)) + (q^2 + e^2/4)) atTop
      (nhds (e * (M-M) + (q^2 - 2*q*q) + (q^2 + e^2/4))) :=
    (((total.const_sub M).const_mul e).add
      (second.sub (first.const_mul (2*q)))).add_const _
  have small : e * (M-M) + (q^2 - 2*q*q) + (q^2 + e^2/4) < e * e := by
    nlinarith [mul_pos he he]
  refine (limit.eventually (gt_mem_nhds small)).mono ?_
  intro n hn
  have hd : Integrable (fun x => e * (U n x - V n x)) μ := ((hU n).sub (hV n)).const_mul e
  have hp : Integrable (fun x => v n x ^ 2 - 2*q*v n x) μ := (hs n).sub ((hv n).const_mul (2*q))
  have hdp : Integrable (fun x => e * (U n x - V n x) + (v n x ^ 2 - 2*q*v n x)) μ :=
    hd.add hp
  have hc : Integrable (fun _ : Ω => q^2 + e^2/4) μ := integrable_const _
  have hineq : (∫ x, e * |u n x - q| ∂μ) ≤
      ∫ x, e * (U n x - V n x) + (v n x ^ 2 - 2*q*v n x) + (q^2 + e^2/4) ∂μ := by
    refine integral_mono_ae (((hu n).sub (integrable_const q)).abs.const_mul e)
      ((hd.add hp).add hc) ?_
    filter_upwards [gap n] with x hx
    have ht := (abs_sub_le (u n x) (v n x) q).trans (add_le_add hx le_rfl)
    have hsq := sq_nonneg (|v n x - q| - e/2)
    rw [sub_sq, sq_abs] at hsq
    nlinarith only [hsq, mul_le_mul_of_nonneg_left ht he.le]
  rw [integral_const_mul, integral_add hdp hc, integral_add hd hp,
    integral_const_mul, integral_sub (hU n) (hV n), mass n,
    integral_sub (hs n) ((hv n).const_mul (2*q)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hineq
  exact lt_of_mul_lt_mul_left (hineq.trans_lt hn) he.le

end SpatialBarrier

end

/-! ### CutoffMoments -/

section

open MeasureTheory Filter

namespace SpatialBarrier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cutoffMoments (b U v : ℕ → Ω → ℝ) (z M H : ℝ)
    (hz : 0 ≤ z) (zm : z ≤ M) (mh : 2*M ≤ H)
    (hb : ∀ n, Integrable (b n) μ) (hu : ∀ n, Integrable (U n) μ)
    (hv : ∀ n, Integrable (v n) μ) (hs : ∀ n, Integrable (fun x => v n x ^ 2) μ)
    (cut : ∀ n, ∀ᵐ x ∂μ, 0 ≤ v n x ∧ v n x ≤ b n x ∧ b n x ≤ U n x ∧
      v n x ≤ 2*H ∧ (U n x ≤ H → v n x = b n x))
    (near : Tendsto (fun n => ∫ x, |b n x-z| ∂μ) atTop (nhds 0))
    (total : Tendsto (fun n => ∫ x, |U n x-M| ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, v n x ∂μ) atTop (nhds z) ∧
    Tendsto (fun n => ∫ x, v n x^2 ∂μ) atTop (nhds (z^2)) := by
  let f := fun n x => |b n x-z| + 2*|U n x-M|
  have fi (n : ℕ) : Integrable (f n) μ :=
    ((hb n).sub (integrable_const z)).abs.add (((hu n).sub (integrable_const M)).abs.const_mul 2)
  have ft : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (nhds 0) := by
    have e (n : ℕ) : (∫ x, f n x ∂μ) =
        (∫ x, |b n x-z| ∂μ) + 2*(∫ x, |U n x-M| ∂μ) := by
      unfold f
      have l : Integrable (fun x => |b n x-z|) μ := ((hb n).sub (integrable_const z)).abs
      have r : Integrable (fun x => |U n x-M|) μ := ((hu n).sub (integrable_const M)).abs
      rw [integral_add l (r.const_mul 2), integral_const_mul]
    simp_rw [e]
    simpa using! near.add (total.const_mul 2)
  have bound (n : ℕ) : ∀ᵐ x ∂μ, |v n x-z| ≤ f n x ∧ |v n x^2-z^2| ≤ 3*H*f n x := by
    filter_upwards [cut n] with x hx
    obtain ⟨p,q,r,s,t⟩ := hx
    have diff : |b n x-v n x| ≤ 2*|U n x-M| := by
      rw [abs_of_nonneg (sub_nonneg.mpr q)]
      rcases le_total (U n x) H with l|l
      · rw [t l]
        linarith [abs_nonneg (U n x-M)]
      · linarith [le_abs_self (U n x-M)]
    have eq : |v n x-z| ≤ f n x := by
      rw [abs_sub_comm] at diff
      exact (abs_sub_le (v n x) (b n x) z).trans (by unfold f; linarith)
    refine ⟨eq,?_⟩
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg p hz)]
    exact mul_le_mul (by linarith) eq (abs_nonneg _) (by linarith)
  have aux (g : ℕ → Ω → ℝ) (a c : ℝ) (gi : ∀ n, Integrable (g n) μ)
      (le : ∀ n, ∀ᵐ x ∂μ, |g n x-a| ≤ c*f n x) :
      Tendsto (fun n => ∫ x, g n x ∂μ) atTop (nhds a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ct : Tendsto (fun n => c*(∫ x, f n x ∂μ)) atTop (nhds 0) := by
      simpa using! ft.const_mul c
    apply squeeze_zero (fun _ => dist_nonneg) _ ct
    intro n
    have l := integral_mono_ae ((gi n).sub (integrable_const a)).abs ((fi n).const_mul c) (le n)
    rw [integral_const_mul] at l
    have h := (abs_integral_le_integral_abs (μ := μ) (f := fun x => g n x-a)).trans l
    rw [integral_sub (gi n) (integrable_const a), integral_const, probReal_univ, one_smul] at h
    rw [Real.dist_eq]
    exact h
  exact ⟨aux v z 1 hv (fun n => (bound n).mono fun _ h => by simpa using! h.1),
    aux (fun n x => v n x^2) (z^2) (3*H) hs (fun n => (bound n).mono fun _ h => h.2)⟩

end SpatialBarrier

end

/-! ### DensityLimit -/

section

open MeasureTheory Filter

namespace SpatialBarrier

variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def density (w u : S → ℝ) := ∑ i, w i * u i

theorem densityLimit (w : S → ℝ) (p : ∀ i, 0 < w i) (u : ℕ → Ω → S → ℝ) (z : S → ℝ)
    (hi : ∀ n i, Integrable (fun x => u n x i) μ)
    (l : ∀ i, Tendsto (fun n => ∫ x, |u n x i - z i| ∂μ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ x, |density w (u n x) - density w z| ∂μ) atTop (nhds 0) := by
  let f := fun i n x => w i * |u n x i - z i|
  have hf (n : ℕ) (i : S) (_ : i ∈ Finset.univ) : Integrable (f i n) μ :=
    ((hi n i).sub (integrable_const (z i))).abs.const_mul (w i)
  have lt (i : S) : Tendsto (fun n => ∫ x, f i n x ∂μ) atTop (nhds 0) := by
    simp only [f,integral_const_mul]
    simpa only [mul_zero] using! (l i).const_mul (w i)
  have t : Tendsto (fun n => ∫ x, ∑ i, f i n x ∂μ) atTop (nhds 0) := by
    simp only [integral_finsetSum _ (hf _)]
    simpa only [Finset.sum_const_zero] using! tendsto_finsetSum Finset.univ (fun i _ => lt i)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) _ t
  intro n
  have d : Integrable (fun x => density w (u n x)) μ :=
    integrable_finsetSum _ (fun i _ => (hi n i).const_mul (w i))
  apply integral_mono (show Integrable (fun x => |density w (u n x)-density w z|) μ from
    (d.sub (integrable_const _)).abs) (integrable_finsetSum _ (hf n))
  intro x
  dsimp only [density]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by simp [f, ← mul_sub, abs_mul, abs_of_pos (p i)]

omit [IsProbabilityMeasure μ] in
theorem densityIntegral (w : S → ℝ) (u : Ω → S → ℝ)
    (hi : ∀ i, Integrable (fun x => u x i) μ) :
    Integrable (fun x => density w (u x)) μ ∧
      (∫ x, density w (u x) ∂μ) = density w (fun i => ∫ x, u x i ∂μ) := by
  have h (i : S) (_ : i ∈ Finset.univ) : Integrable (fun x => w i * u x i) μ :=
    (hi i).const_mul _
  refine ⟨integrable_finsetSum _ h,?_⟩
  unfold density
  rw [integral_finsetSum _ h]
  simp only [integral_const_mul]

theorem Network.sameDensity {I : Type*} (N : Network S I)
    {w u q : S → ℝ} (hw : N.Invariant w) (c : N.SameClass u q) :
    density w u = density w q := by
  have h := c w hw
  simp_rw [mul_sub, Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

omit [IsProbabilityMeasure μ] in
theorem weightedLimit (w z : ℝ) (p : 0 < w) (u : ℕ → Ω → ℝ) :
    Tendsto (fun n => ∫ x, |w*u n x-w*z| ∂μ) atTop (nhds 0) ↔
    Tendsto (fun n => ∫ x, |u n x-z| ∂μ) atTop (nhds 0) := by
  simp only [← mul_sub, abs_mul, abs_of_pos p, integral_const_mul]
  constructor
  · intro t
    simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ p.ne', one_mul] using! t.const_mul w⁻¹
  · intro t
    simpa only [mul_zero] using! t.const_mul w

end SpatialBarrier

end

/-! ### EntryInvariantLimit -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K X : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace X]
    {N : Network S E} {d w v : S → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    {g : (S → ℝ) → ℝ} {u : X → S → ℝ} {p : X → K → S → ℝ}

omit [IsFiniteMeasure μ] in
theorem limitValue (sg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g)
    (h : InvariantCut w v g) (hw : N.Invariant w) (hv : N.Invariant v)
    (pu : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u x j) (mu : Measurable u)
    (iu : ∀ j, Integrable (fun x => u x j) μ) :
    Tendsto (fun n => ∫ x, dilate (height n) g (u x) ∂μ) atTop
      (𝓝 (density v (fun i => ∫ x, u x i ∂μ))) := by
  obtain ⟨iv,t⟩ := densityIntegral v u iu
  rw [← t]
  refine tendsto_integral_of_dominated_convergence (fun x => |density v (u x)|)
    (fun n => ((dilateJet (heightPos n) sg kg).1.continuous.measurable.comp
      mu).aestronglyMeasurable) iv.abs ?_ ?_
  · intro n
    filter_upwards [pu] with x a
    rw [Real.norm_eq_abs,density,← massEq]
    exact (invariantCutJet sg kg h hw hv a (heightPos n)).1
  filter_upwards [pu] with x a
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [heightTop.eventually (eventually_gt_atTop (mass w (u x)))] with n b
  rw [density,← massEq]
  exact ((invariantCutJet sg kg h hw hv a (heightPos n)).2.2 b).self_of_nhds.symm

theorem limitRate (sg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g)
    (h : InvariantCut w v g) (hw : N.Invariant w) (hv : N.Invariant v)
    (pu : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u x j) (mu : Measurable u) (mp : Measurable p)
    (en : Integrable (fun x => ‖p x‖^2) μ) (d : S → ℝ) :
    Tendsto (fun n => ∫ x, localVelocity N.field d (dilate (height n) g)
      (u x) (rootGradient (u x) (p x)) ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,_,b⟩ := dilateBound sg kg d
  have t (n) := dilateJet (heightPos n) sg kg
  have a (n) := velocityIntegrable μ N.field N.continuousField d u p mu mp en
    _ (t n).1 (t n).2.1
  let V := fun n x => localVelocity N.field d (dilate (height n) g)
    (u x) (rootGradient (u x) (p x))
  have z : Tendsto (fun n => ∫ x, V n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C*fisherSum (p x))
      (fun n => (a n).1.aestronglyMeasurable) ((a 0).2.2.const_mul C) ?_ ?_
    · intro n
      filter_upwards [pu] with x l
      unfold V localVelocity fisherSum
      rw [Real.norm_eq_abs,(invariantCutJet sg kg h hw hv l (heightPos n)).2.1,
        zero_sub,abs_neg,Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => b _ (heightPos n) _ (p x i))
    filter_upwards [pu] with x l
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [heightTop.eventually (eventually_gt_atTop (mass w (u x)))] with n q
    obtain ⟨_,r,m⟩ := invariantCutJet sg kg h hw hv l (heightPos n)
    have e : fderiv ℝ (mass v) = fun _ => mass v := funext fun _ => (mass v).hasFDerivAt.fderiv
    unfold V localVelocity
    rw [r,(m q).fderiv.fderiv_eq,e]
    simp
  simpa only [integral_zero] using! z

end SpatialBarrier.Entry

end

/-! ### EntryClass -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d w v : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}

theorem invariant (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (mu : Measurable (Function.uncurry u)) (mp : Measurable (Function.uncurry p))
    (energy : ∀ t, 0 ≤ t → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (Ioc 0 t)).prod μ))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ j, 0 ≤ u t x j)
    (m₀ : Measurable u₀) (pos : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u₀ x j)
    (i₀ : ∀ j, Integrable (fun x => u₀ x j) μ) (cons : N.Conservative)
    (hv : N.Invariant v) :
    ∀ᵐ t, 0 ≤ t → (∀ j, Integrable (fun x => u t x j) μ) →
      density v (fun i => ∫ x, u t x i ∂μ) = density v (fun i => ∫ x, u₀ x i ∂μ) := by
  obtain ⟨w,wp,hw⟩ := cons
  obtain ⟨g,s,k,h⟩ := buildCut wp v
  have d₁ (n) := dilateJet (heightPos n) s k
  have tr (n) := sol.identity _ (d₁ n).1 (d₁ n).2.1
  filter_upwards [nn,ae_all_iff.mpr tr] with t a b tp it
  have mt : Measurable (u t) := mu.comp (measurable_const.prodMk measurable_id)
  have r := limitRate s k h hw hv (productNonneg mu nn t) mu mp (energy t tp) d
  have z := (limitValue s k h hw hv pos m₀ i₀).add r
  rw [add_zero] at z
  refine tendsto_nhds_unique (limitValue s k h hw hv (a tp) mt it) (z.congr' ?_)
  refine Eventually.of_forall fun n => ?_
  have e := b n tp
  have iv := (velocityIntegrable _ N.field N.continuousField d _ _ mu mp
    (energy t tp) _ (d₁ n).1 (d₁ n).2.1).1
  rw [intervalIntegral.integral_of_le tp] at e
  exact (congrArg (fun y => (∫ x, dilate (height n) g (u₀ x) ∂μ) + y)
    (integral_prod _ iv)).trans e.symm

theorem sameClass (sol : RenormalizedAverages μ N.field d u₀ u
      (fun t x => rootGradient (u t x) (p t x)))
    (mu : Measurable (Function.uncurry u)) (mp : Measurable (Function.uncurry p))
    (energy : ∀ t, 0 ≤ t → Integrable (fun q : ℝ × Ω => ‖p q.1 q.2‖^2)
      ((volume.restrict (Ioc 0 t)).prod μ))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ j, 0 ≤ u t x j)
    (m₀ : Measurable u₀) (pos : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u₀ x j)
    (i₀ : ∀ j, Integrable (fun x => u₀ x j) μ) (cons : N.Conservative)
    (cq : N.SameClass q (fun i => ∫ x, u₀ x i ∂μ)) :
    ∀ᵐ t, 0 ≤ t → (∀ j, Integrable (fun x => u t x j) μ) →
      N.SameClass (fun i => ∫ x, u t x i ∂μ) q := by
  let V := {v : S → ℝ // N.Invariant v}
  obtain ⟨J,b,h⟩ := TopologicalSpace.exists_countable_dense V
  have : Countable J := b.to_subtype
  have f (i : J) := invariant sol mu mp energy nn m₀ pos i₀ cons i.val.property
  filter_upwards [ae_all_iff.mpr f] with t a tp it
  let F := fun v : V => ∑ j, v.val j*((∫ x, u t x j ∂μ) - q j)
  have c : Continuous F := continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).mul continuous_const
  have z : J ⊆ {v | F v = 0} := by
    intro v e
    have l := a ⟨v,e⟩ tp it
    have g := cq v.val v.property
    change F v = 0
    simp only [F,mul_sub,Finset.sum_sub_distrib] at g ⊢
    unfold density at l
    linarith only [l,g]
  intro v e
  exact closure_minimal z (isClosed_eq c continuous_const) (h ⟨v,e⟩)

end SpatialBarrier.Entry

end

/-! ### EntryFatou -/

section

open MeasureTheory Set
open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem positiveFatou {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {I : ℝ}
    (fi : ∀ n, Integrable (f n) μ) (fp : ∀ n, 0 ≤ᵐ[μ] f n)
    (gl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (gm : Measurable g) (gp : 0 ≤ᵐ[μ] g)
    (h : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 I)) :
    Integrable g μ := by
  refine ⟨gm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal gp).mpr ?_⟩
  have q := lintegral_liminf_le' (μ := μ) (u := atTop) (f := fun n x => ENNReal.ofReal (f n x))
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (fi n).aemeasurable)
  have t : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop (𝓝 (ENNReal.ofReal I)) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr' ?_
    exact Eventually.of_forall fun n => ofReal_integral_eq_lintegral_ofReal (fi n) (fp n)
  rw [t.liminf_eq] at q
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (q.trans_lt ENNReal.ofReal_lt_top)
  filter_upwards [gl] with x a
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp a).liminf_eq.symm

variable {S E : Type*} [Fintype S] [Fintype E] [IsProbabilityMeasure μ]
    {N : Network S E} {w : S → ℝ} {u : Ω → S → ℝ} {g : (S → ℝ) → ℝ}

theorem finiteMass (sg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g)
    (cut : InvariantCut w w g) (hw : N.Invariant w) (wp : ∀ i, 0 < w i)
    (mu : Measurable u) (pu : ∀ᵐ x ∂μ, ∀ j, 0 ≤ u x j) {I : ℝ}
    (l : Tendsto (fun n => ∫ x, dilate (height n) g (u x) ∂μ) atTop (𝓝 I)) :
    ∀ j, Integrable (fun x => u x j) μ := by
  have p : 0 ≤ᵐ[μ] (fun x => mass w (u x)) := pu.mono fun _ a => massNonneg wp a
  have a : Integrable (fun x => mass w (u x)) μ := by
    refine positiveFatou ?_ ?_ ?_ ((mass w).continuous.measurable.comp mu) p l
    · intro n
      obtain ⟨s,k,_⟩ := dilateJet (heightPos n) sg kg
      obtain ⟨C,b⟩ := k.exists_bound_of_continuous s.continuous
      exact (integrable_const C).mono' (s.continuous.measurable.comp mu).aestronglyMeasurable
        (Eventually.of_forall fun _ => b _)
    · intro n
      filter_upwards [pu] with x e
      let y := (height n)⁻¹ • u x
      have yp (j) : 0 ≤ y j := mul_nonneg (inv_pos.mpr (heightPos n)).le (e j)
      change 0 ≤ height n * g y
      rw [(cut y yp).self_of_nhds]
      exact mul_nonneg (heightPos n).le (mul_nonneg (massNonneg wp yp) (mul_self_nonneg _))
    filter_upwards [pu] with x e
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [heightTop.eventually (eventually_gt_atTop (mass w (u x)))] with n b
    exact ((invariantCutJet sg kg cut hw hw e (heightPos n)).2.2 b).self_of_nhds.symm
  intro j
  refine (a.div_const (w j)).mono' (((measurable_pi_apply j).comp mu).aestronglyMeasurable) ?_
  filter_upwards [pu] with x e
  rw [Real.norm_eq_abs,abs_of_nonneg (e j)]
  exact (le_div_iff₀ (wp j)).mpr ((mul_comm _ _).trans_le (massMember wp e j))

end SpatialBarrier.Entry

end
