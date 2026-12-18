module

/- Adapted from spatial-global-attractor, Spatial/Part05.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SpatialRelaxation.SelectorTree
public import SpatialRelaxation.SelectorCounts
public import SpatialRelaxation.SelectorMoves

@[expose] public section

/-! ### DemandBounds -/

section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D p A c : ℝ}

theorem demandBounds [DecidableEq ι] (I : Finset (Fin n)) (i : ι)
    (tp : 0 < t) (tu : t ≤ 1) (late : 1 ≤ -log t) (pp : 0 < p)
    (lp : 0 ≤ L) (ap : 0 < A) (big : p ≤ A*t^2) (cover : 2*(S.K i+S.P i) ≤ A)
    (small : 2*(S.K i+2*S.P i)*c ≤ 1) (short : ∑ j, S.w j*(S.K j*(2*t)) ≤ 1)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G)
    (y : Fin n → ℝ) (q : y ∈ positiveCone (Fin n))
    (yk : S.x (S.slot i) ≤ y (S.slot i)) (same : ∀ j, j ≠ S.slot i → y j = S.x j)
    (alt : y (S.slot i) = S.x (S.slot i) ∨ y (S.slot i) ≤ c*p/t) :
    0 ≤ S.demand G I i t p ∧
    √p*S.demand G I i t p ≤ 2*√A*(L+7)*t*(-log t) ∧
    S.demand G I i t p ≤ (S.input y S.b q S.bp).selectedBase G I (S.slot i) t := by
  let k := S.slot i
  let R := S.input y S.b q S.bp
  let bonus := 4*(-log t)*(if k ∈ I then 1 else 0)
  have l := zero_le_one.trans late
  have bl : bonus ∈ Icc 0 (4*(-log t)) := by
    unfold bonus
    have f : 0 ≤ 4*(-log t) := by positivity
    split
    · rw [mul_one]; exact ⟨f,le_rfl⟩
    rw [mul_zero]
    exact ⟨le_rfl,f⟩
  let U := L+2-log (p/(A*t))+4*(-log t)
  have r (a : ℝ) (ha : a ∈ Ioo t (2*t)) :
      0 ≤ S.demandAt G I i t p a ∧ S.demandAt G I i t p a ≤ U ∧
        S.demandAt G I i t p a ≤ R.ownSlope G a R.x R.b k+bonus := by
    have pa := tp.trans ha.1
    have d := probeCover pp tp pa ha.2.le (S.pos k).le (S.kp i) (S.pp i)
      cover yk alt small
    have h := S.offeredRange (p := p) pa g i (div_pos pp (mul_pos ap tp))
      (le_trans (show p/(A*t) ≤ t by rw [div_le_iff₀ (by positivity)]; exact big.trans_eq (by ring)) tu) d.2
    have w : ∑ j, S.w j*(S.K j*a) ≤ 1 := (Finset.sum_le_sum (s := Finset.univ)
      fun j _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ha.2.le (S.kp j)) (S.wp j)).trans short
    have m : S.offered G i p a ≤ R.ownSlope G a R.x R.b k :=
      S.outputCompare pa S.pos S.bp q k yk same w d.1 g s
    have b := add_le_add h.2 bl.2
    have f := add_le_add m (le_refl bonus)
    refine ⟨S.demandPositive pa tu tp g I i p,?_⟩
    unfold demandAt
    split
    · exact ⟨b,f⟩
    exact ⟨(add_nonneg h.1 bl.1).trans b,(add_nonneg h.1 bl.1).trans f⟩
  have e := doubleSupport.mono fun v hv => r _ (windowScale tp hv (mem_of_mem_nhds (bandMem tp)))
  have j := S.demandInt tp sm g I i p
  have h := windowInt doubleSupport tp ((R.ownContinuous sm g k).mono
    (fun _ w => tp.trans_le w.1)) (mem_of_mem_nhds (bandMem tp))
  refine ⟨integral_nonneg_of_ae (e.mono fun _ w => w.1),?_,?_⟩
  · have b := integral_mono_ae j (integrable_const U) (e.mono fun _ w => w.2.1)
    rw [integral_const,probReal_univ,one_smul] at b
    exact (mul_le_mul_of_nonneg_left b (sqrt_nonneg _)).trans (probeLog pp tp ap lp late big)
  have z := integral_mono_ae j (h.add (integrable_const bonus)) (e.mono fun _ w => w.2.2)
  simp only [Pi.add_apply] at z
  rw [integral_add h (integrable_const bonus),integral_const,probReal_univ,one_smul] at z
  exact z

end SpatialBarrier.Frame.ScaleData

end

/-! ### PatchRestore -/

section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier

def RestoredAt (d v p y u t T Z E R B : ℝ) :=
  0 ≤ d ∧ √p*d ≤ E*t*(-log t) ∧
    d ≤ v + 40*R*(-log u)*u + 8*(u-y)/t + 4*Z/t + 4*B*T

theorem restoreAmount {t T y u R B E Z Z' p v d : ℝ} (tp : 0 < t) (le : t ≤ T)
    (yp : 0 ≤ y) (yu : y ≤ u) (ltu : 1 ≤ -log u) (rp : 0 ≤ R) (zp : 0 ≤ Z)
    (eq : T-t = u-y) (h : Z' ≤ Z+(u-y))
    (dp : 0 ≤ d) (cost : √p*d ≤ E*t*(-log t))
    (bound : d ≤ v + (40*R*(-log u)+4/t)*(T-t) + 4*(Z'+B*T^2)/T) :
    RestoredAt d v p y u t T Z E R B := by
  have q := tp.trans_le le
  have i := div_le_div_of_nonneg_left (add_nonneg zp (sub_nonneg.mpr yu)) tp le
  have j := (div_le_div_of_nonneg_right h q.le).trans i
  have a := mul_nonneg (mul_nonneg rp (zero_le_one.trans ltu)) yp
  have b : B*T^2/T = B*T := by field_simp
  refine ⟨dp,cost,?_⟩
  rw [eq] at bound
  linear_combination bound + 4*j + 40*a + 4*b

namespace Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H t T p A c M : ℝ}

omit [DecidableEq ι] in
theorem refCostPos (lp : 0 ≤ L) : 0 ≤ S.refCost L H := by
  have j : 0 ≤ S.loadRate := Finset.sum_nonneg fun i _ =>
    mul_nonneg (S.wp i) (add_nonneg (S.kp i) (S.pp i).le)
  have w : 0 ≤ ∑ i, S.w i*S.K i := Finset.sum_nonneg fun i _ => mul_nonneg (S.wp i) (S.kp i)
  unfold refCost
  positivity

theorem patchRestore (I : Finset (Fin n)) (i : ι)
    (tp : 0 < t) (tu : t ≤ 1) (late : 1 ≤ -log t) (pp : 0 < p)
    (lp : 0 ≤ L) (ap : 0 < A) (big : p ≤ A*t^2) (cover : 2*(S.K i+S.P i) ≤ A)
    (small : 2*(S.K i+2*S.P i)*c ≤ 1) (short : ∑ j, S.w j*(S.K j*(2*t)) ≤ 1)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G)
    (y : Fin n → ℝ) (q : y ∈ positiveCone (Fin n))
    (yk : S.x (S.slot i) ≤ y (S.slot i)) (same : ∀ j, j ≠ S.slot i → y j = S.x j)
    (alt : y (S.slot i) = S.x (S.slot i) ∨ y (S.slot i) ≤ c*p/t)
    (le : t ≤ T) (eq : T-t = y (S.slot i)-S.x (S.slot i)) (mass : ∑ j, y j = T)
    (lu : T ≤ 1) (ltT : 1 ≤ -log T) (kp : ∀ j, 0 < S.K j)
    (dp : 0 ≤ D) (bound : ∀ v, |G v| ≤ M)
    (b : ∀ a ∈ Icc t (2*T), ∀ v, y ≤ v → v ≤ S.cloud a y S.b 0 → WeightedHessian G v H) :
    RestoredAt (S.demand G I i t p)
      (deriv ((S.input y S.b q S.bp).selectedStep G I T (S.slot i)) 0)
      p (S.x (S.slot i)) (y (S.slot i)) t T (∑ j ∈ I, S.x j)
      (2*√A*(L+7)) (S.refCost L H) S.creditBound := by
  have j := S.demandBounds I i tp tu late pp lp ap big cover small short sm g s y q yk same alt
  have h := (S.input y S.b q S.bp).scaleRestore I (S.slot i) tp le ltT lu mass kp lp dp
    s sm g bound b
  have z : y (S.slot i) ≤ T :=
    (Finset.single_le_sum (fun j _ => (q j).le) (Finset.mem_univ (S.slot i))).trans_eq mass
  have e : (∑ j ∈ I, y j) ≤ (∑ j ∈ I, S.x j)+(y (S.slot i)-S.x (S.slot i)) := by
    have w : (∑ j ∈ I, (y j-S.x j)) ≤ y (S.slot i)-S.x (S.slot i) := by
      by_cases l : S.slot i ∈ I
      · exact le_of_eq (Finset.sum_eq_single_of_mem _ l (fun j _ ne => by rw [same j ne,sub_self]))
      rw [Finset.sum_eq_zero (fun j hj => by rw [same j (fun e => l (e ▸ hj)),sub_self])]
      exact sub_nonneg.mpr yk
    rw [Finset.sum_sub_distrib] at w
    linarith only [w]
  exact restoreAmount tp le (S.pos _).le yk (ltT.trans (neg_le_neg (log_le_log (q _) z)))
    (S.refCostPos lp) (Finset.sum_nonneg fun k _ => (S.pos k).le)
    eq e j.1 j.2.1 (j.2.2.trans h)

end Frame.ScaleData
end SpatialBarrier

end

/-! ### SmallScale -/

section

open Real MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L H : ℝ}

theorem zeroScale (p : 0 < a) (le : a ≤ t) {x : Fin n → ℝ}
    (q : x ∈ positiveCone (Fin n)) (b : ι → ℝ) :
    S.cloud a x b 0 ≤ S.cloud t x b 0 := by
  intro k
  simp only [cloud,jumpPoint,Pi.zero_apply,Nat.cast_zero,zero_mul,add_zero,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have z := S.kp i
  have h := (S.kp i).trans (S.big i).le
  have u := S.wp i
  have v := q (S.slot i)
  have j : 0 ≤ (Pi.single (S.slot i) 1 : Fin n → ℝ) k := by
    simp [Pi.single_apply]; split <;> norm_num
  unfold baseAt basePart shortCap fullCap
  gcongr

def SmallScale (G : (Fin n → ℝ) → ℝ) (H t : ℝ) :=
  0 < t ∧ t ≤ 1 ∧ 1 ≤ -log t ∧ (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 ∧
    ∀ x ∈ positiveCone (Fin n), ∑ j, x j = t → ∀ b : ι → ℝ,
      ∀ a ∈ Ioc 0 (2*t), ∀ v, x ≤ v → v ≤ S.cloud a x b 0 → WeightedHessian G v H

theorem smallScale (near : ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) → WeightedHessian G x H) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), S.SmallScale G H t := by
  have e : Continuous (fun v => ∑ j, S.w j*(S.K j*(2*v))) := by fun_prop
  have z : ∑ j, S.w j*(S.K j*(2*0)) < 1 := by simp
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    logDominates (fun _ => 1) continuousAt_const,
    (e.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds z),
    S.cloudTube near] with t tp tu l h w
  have p : 0 < t := tp
  refine ⟨p,tu.le,l,h.le,?_⟩
  intro x q mass b a ha v hv hi
  exact (w x q mass).2 b (2*t) ⟨by linarith,le_rfl⟩ v hv
    (hi.trans (S.zeroScale ha.1 ha.2 q b))

end SpatialBarrier.Frame.ScaleData

end

/-! ### MixtureEight -/

section

open Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H A : ℝ}

noncomputable def mixStep (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (x : Fin n → ℝ) (q : x ∈ positiveCone (Fin n))
    (b : ∀ i, ι i → ℝ) (u : ∀ i j, 0 ≤ b i j) (k : Fin n) (w : J → ℝ) :=
  patchMean w (fun i => ((S i).input x (b i) q (u i)).selectedStep G I t k)

noncomputable def mixCost (D : ℝ) (w : J → ℝ) :=
  ∑ i, w i*(S i).curveMax D

theorem mixtureEight [∀ i, DecidableEq (ι i)] (I : Finset (Fin n))
    (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) (kp : ∀ i j, 0 < (S i).K j)
    (near : ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) →
      |G x - ideal x| ≤ n*L*‖x‖ ∧ WeightedHessian G x H ∧
        ∀ k, |slopeField G k x + log (x k)| ≤ L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x (q : x ∈ positiveCone (Fin n)), ∑ k, x k = t →
      ∀ (b : ∀ i, ι i → ℝ) (u : ∀ i j, 0 ≤ b i j) (k : Fin n) (w : J → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i, w i = 1) →
      GoodSlice (mixStep S G I t x q b u k w) t (x k) (mixCost S D w) ∧
      ∀ δ > 0, EightBounds (mixStep S G I t x q b u k w) t (x k) (mixCost S D w) δ := by
  filter_upwards [self_mem_nhdsWithin,logDominates (fun _ => 1) continuousAt_const,
    eventually_all.mpr fun i => (S i).patchGood I lp dp s c g bound (kp i) near]
    with t pt lt h
  intro x q mass b u k w wp wm
  have y : x k ≤ t := (Finset.single_le_sum (fun j _ => (q j).le) (Finset.mem_univ k)).trans_eq mass
  have a := goodMean wp wm fun i => h i x q mass (b i) (u i) k
  have z : 0 ≤ mixCost S D w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (wp i) (add_nonneg (abs_nonneg _) zero_le_one)
  exact ⟨a,fun _ r => goodEight pt (q k) lt y z a r⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### MixtureLine -/

section

open Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H A : ℝ}

noncomputable def mixLine (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (x : Fin n → ℝ) (b : ∀ i, ι i → ℝ) (k : Fin n) (w : J → ℝ) (y : ℝ) :=
  ∑ i, w i * (S i).actual G I ((∑ j, x j)+y) (stepPoint x k y) (b i)

theorem mixTranslate (I : Finset (Fin n))
    (x : Fin n → ℝ) (b : ∀ i, ι i → ℝ) (k : Fin n) (w : J → ℝ) (y : ℝ)
    (q : stepPoint x k y ∈ positiveCone (Fin n)) (u : ∀ i j, 0 ≤ b i j) :
    (fun z => mixLine S G I x b k w (y+z)) =
      mixStep S G I ((∑ j, x j)+y) (stepPoint x k y) q b u k w := by
  ext z
  unfold mixLine mixStep patchMean selectedStep
  rw [← add_assoc,show stepPoint x k (y+z) = stepPoint (stepPoint x k y) k z by
    unfold stepPoint; rw [add_smul,add_assoc]]
  rfl

theorem mixtureLineData [∀ i, DecidableEq (ι i)] (I : Finset (Fin n))
    (lp : 0 ≤ L) (dp : 0 ≤ D) (s : SupportsCone G)
    (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ A) (kp : ∀ i j, 0 < (S i).K j)
    (near : ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) →
      |G x - ideal x| ≤ n*L*‖x‖ ∧ WeightedHessian G x H ∧
        ∀ k, |slopeField G k x + log (x k)| ≤ L) :
    ∃ ε > (0:ℝ), ∀ (x : Fin n → ℝ) (b : ∀ i, ι i → ℝ) (k : Fin n) (w : J → ℝ),
      x k = 0 → (∀ j, j ≠ k → 0 < x j) → (∀ i j, 0 ≤ b i j) → (∀ i, 0 ≤ w i) →
      (∑ i, w i = 1) → ∀ a d : ℝ, 0 < a → (∑ j, x j)+d < ε →
        LineData (mixLine S G I x b k w) (fun y => (∑ j, x j)+y) (mixCost S D w) a d := by
  have e := (mixtureEight S I lp dp s c g bound kp near).and
    (logDominates (fun _ => 1) continuousAt_const)
  obtain ⟨ε,ep,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  refine ⟨ε,ep,?_⟩
  intro x b k w xk xp u wp wm a d ap sm y hy
  have p : 0 < y := ap.trans_le hy.1
  have l : y < ε-∑ j, x j := by linarith only [hy.2,sm]
  filter_upwards [lt_mem_nhds p,gt_mem_nhds l] with r rp rl
  have q : stepPoint x k r ∈ positiveCone (Fin n) := by
    intro j
    by_cases z : j = k
    · rw [z,stepDiag,xk,zero_add]; exact rp
    simpa [stepPoint,z] using! xp j z
  have mass : (∑ j, stepPoint x k r j) = (∑ j, x j)+r := by
    simp [stepPoint,Finset.sum_add_distrib,Pi.single_apply]
  have h : r ≤ (∑ j, x j)+r := by
    apply le_add_of_nonneg_left
    exact Finset.sum_nonneg fun j _ => by
      by_cases z : j = k
      · rw [z,xk]
      exact (xp j z).le
  have j := v (show (∑ j, x j)+r ∈ Ioo 0 ε from ⟨rp.trans_le h,by linarith only [rl]⟩)
  refine ⟨rp,h,j.2,?_⟩
  rw [mixTranslate S I x b k w r q u]
  simpa only [stepDiag,xk,zero_add] using! (j.1 _ q mass b u k w wp wm).1

end SpatialBarrier.Frame.ScaleData

end

/-! ### RestoreMean -/

section

open Real MeasureTheory Set Filter Topology
namespace SpatialBarrier

variable {J : Type*} [Fintype J]

theorem restoreMean {w d v R B : J → ℝ} {p y u t T Z E : ℝ}
    (wp : ∀ i, 0 ≤ w i) (wm : ∑ i, w i = 1)
    (h : ∀ i, RestoredAt (d i) (v i) p y u t T Z E (R i) (B i)) :
    RestoredAt (∑ i, w i*d i) (∑ i, w i*v i) p y u t T Z E
      (∑ i, w i*R i) (∑ i, w i*B i) := by
  have z (i) := h i
  have m (x : ℝ) : ∑ i, w i*x = x := by rw [← Finset.sum_mul,wm,one_mul]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (wp i) (z i).1,?_,?_⟩
  · rw [Finset.mul_sum]
    apply le_trans _ (m _).le
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (z i).2.1 (wp i)
  have a := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (z i).2.2 (wp i)
  apply a.trans_eq
  simp only [mul_add,Finset.sum_add_distrib]
  rw [m (8*(u-y)/t),m (4*Z/t)]
  have r : (∑ i, w i*(40*R i*(-log u)*u)) = 40*(∑ i, w i*R i)*(-log u)*u := by
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have b : (∑ i, w i*(4*B i*T)) = 4*(∑ i, w i*B i)*T := by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [r,b]

end SpatialBarrier

end

/-! ### ExchangeTriangle -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier

/-- One ordered-triangle argument covers the three exchange estimates:
the decreasing metric, a bounded second derivative, and the variation
of the member probability coefficient. -/
theorem orderedTriangle (m h : ℝ → ℝ) (a b : ℝ) (ab : a ≤ b)
    (hm : IntervalIntegrable m volume a b)
    (hh : IntervalIntegrable (fun x => (b-x) * h x) volume a b)
    (pair : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc x b), m x * m y ≤ h x) :
    (∫ x in a..b, m x)^2 ≤ 2 * ∫ x in a..b, (b-x) * h x := by
  let G := fun x => ∫ y in b..x, m y
  have ac : AbsolutelyContinuousOnInterval G a b :=
    hm.absolutelyContinuousOnInterval_intervalIntegral (c := b) (by simp)
  have sq := ac.fun_mul ac
  have low : ∀ᵐ x ∂volume.restrict (Icc a b),
      (-2 : ℝ) * ((b-x)*h x) ≤ deriv (fun v => G v * G v) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hm.ae_hasDerivAt_integral, pair] with x hx hx' hp
    have d : HasDerivAt G (m x) x := hx' (Icc_subset_uIcc hx) b (by simp)
    change _ ≤ deriv (G * G) x
    rw [(d.mul d).deriv]
    have hi : IntervalIntegrable m volume x b := hm.mono_set (by
      rw [uIcc_of_le hx.2, uIcc_of_le ab]
      exact Icc_subset_Icc hx.1 le_rfl)
    have bound := intervalIntegral.integral_mono_ae_restrict hx.2 (hi.const_mul (m x))
      (intervalIntegrable_const (c := h x)) hp
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_symm] at bound
    change m x * (-G x) ≤ _ at bound
    linarith
  have k := intervalIntegral.integral_mono_ae_restrict ab (hh.const_mul (-2))
    sq.intervalIntegrable_deriv low
  rw [intervalIntegral.integral_const_mul, sq.integral_deriv_eq_sub,
    show G b = 0 by simp [G],
    show G a = -(∫ y in a..b, m y) from intervalIntegral.integral_symm a b] at k
  linarith

/-- Exchange dissipation controls the square of a path integral.
The derivative of the slope may be defined only almost everywhere. -/
theorem exchangeSquare (V m : ℝ → ℝ) (a b C : ℝ) (ab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval V a b)
    (hd : AbsolutelyContinuousOnInterval (deriv V) a b)
    (hm : IntervalIntegrable m volume a b)
    (pair : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ y ∂volume.restrict (Icc x b), m x * m y ≤ C * deriv (deriv V) x) :
    (∫ x in a..b, m x)^2 ≤ 2 * C * (V b - V a - deriv V a * (b-a)) := by
  let f := fun x : ℝ => b - x
  have af : AbsolutelyContinuousOnInterval f a b :=
    (show ContDiff ℝ 1 f by unfold f; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have df : deriv f = fun _ => -1 := by
    funext x
    exact ((hasDerivAt_id' x).const_sub b).deriv
  have eq := af.integral_mul_deriv_eq_deriv_mul hd
  rw [df, intervalIntegral.integral_const_mul, hv.integral_deriv_eq_sub] at eq
  have h := orderedTriangle m (fun x => C * deriv (deriv V) x) a b ab hm
    ((hd.intervalIntegrable_deriv.const_mul C).continuousOn_mul af.continuousOn) pair
  simp_rw [mul_left_comm (b - _) C] at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold f at eq
  rw [eq] at h
  linarith

end SpatialBarrier

end

/-! ### ExchangePath -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def exchangeCost (J : ι → ι → ℝ) (V D y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, J i j * (V i - V j - D j * (y i - y j))

/-- Exact cancellation for stationary directed flow. A common inward
shift is subtracted only from the physical source. -/
theorem exchangeWork (J : ι → ι → ℝ) (V D y : ι → ℝ) (τ : ℝ)
    (bal : ∀ i, ∑ j, J i j = ∑ j, J j i) :
    (∑ i, ∑ j, J i j * ((y i - τ) * (D j - D i))) =
      -exchangeCost J V D y := by
  let P := fun i => V i - (y i - τ) * D i
  have same : (∑ i, ∑ j, J i j * P i) = ∑ i, ∑ j, J i j * P j := by
    rw [Finset.sum_comm (f := fun i j => J i j * P j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, bal]
  apply eq_neg_of_add_eq_zero_left
  unfold exchangeCost
  rw [← sub_eq_zero] at same
  refine Eq.trans ?_ same
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold P
  ring

/-- For a nondecreasing primitive only descending edges need a
quadratic bound. Ascending edges cannot increase the total drop. -/
theorem exchangePath (J : ι → ι → ℝ) (V D y : ι → ℝ) (P : ℝ → ℝ)
    (mono : Monotone P) (pos : ∀ i j, 0 ≤ J i j)
    (support : ∀ i j, 0 ≤ V i - V j - D j * (y i - y j))
    (C c : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (est : ∀ i j, c ≤ J i j → y j ≤ y i →
      (P (y i) - P (y j))^2 ≤ C * (V i - V j - D j * (y i - y j)))
    (path : ℕ → ι) (N : ℕ) (edges : ∀ n < N, c ≤ J (path n) (path (n+1))) :
    P (y (path 0)) - P (y (path N)) ≤
      N * Real.sqrt (C * exchangeCost J V D y / c) := by
  let B := fun i j => V i - V j - D j * (y i - y j)
  let Q := exchangeCost J V D y
  let R := Real.sqrt (C * Q / c)
  have edge (i j : ι) (e : c ≤ J i j) : P (y i) - P (y j) ≤ R := by
    rcases le_total (y i) (y j) with h|h
    · exact (sub_nonpos.mpr (mono h)).trans (Real.sqrt_nonneg _)
    have hp (k l : ι) : 0 ≤ J k l * B k l := mul_nonneg (pos k l) (support k l)
    have one : c * B i j ≤ Q := by
      refine (mul_le_mul_of_nonneg_right e (support i j)).trans ?_
      refine (Finset.single_le_sum (f := fun l => J i l * B i l)
        (fun l _ => hp i l) (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun k => ∑ l, J k l * B k l)
        (fun k _ => Finset.sum_nonneg fun l _ => hp k l) (Finset.mem_univ i)
    have bound : (P (y i) - P (y j))^2 ≤ C * Q / c := by
      refine (est i j e h).trans ((le_div_iff₀ hc).mpr ?_)
      change C * B i j * c ≤ C * Q
      rw [mul_assoc, mul_comm (B i j)]
      exact mul_le_mul_of_nonneg_left one hC
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt bound))
  change _ ≤ (N : ℝ) * R
  induction N with
  | zero => simp
  | succ n ih =>
    have a := ih (fun k hk => edges k (Nat.lt_succ_of_lt hk))
    have b := edge _ _ (edges n (Nat.lt_succ_self n))
    rw [Nat.cast_succ]
    linarith

end SpatialBarrier

end

/-! ### PathIntegral -/

section

open MeasureTheory Set Filter

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

/-- A nonnegative metric may be supported only on a subinterval
of the full member range. This allows curvature bounds local to that
subinterval in the output comparison. -/
theorem pathIntegral (J : ι → ι → ℝ) (V m : ℝ → ℝ) (y : ι → ℝ)
    (a b C c : ℝ) (ab : a ≤ b) (mem : ∀ i, y i ∈ Icc a b)
    (hv : AbsolutelyContinuousOnInterval V a b)
    (hd : AbsolutelyContinuousOnInterval (deriv V) a b)
    (hi : Integrable m) (posm : ∀ᵐ x, 0 ≤ m x)
    (pair : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ z ∂volume.restrict (Icc x b),
      m x * m z ≤ C * deriv (deriv V) x)
    (pos : ∀ i j, 0 ≤ J i j)
    (support : ∀ i j, 0 ≤ V (y i) - V (y j) - deriv V (y j) * (y i - y j))
    (hc : 0 < c) (hC : 0 ≤ C)
    (path : ℕ → ι) (N : ℕ) (edges : ∀ n < N, c ≤ J (path n) (path (n+1)))
    (u v : ℝ) (hu : y (path N) ≤ u) (hv' : v ≤ y (path 0)) :
    (∫ x in u..v, m x) ≤ N * Real.sqrt (2*C * exchangeCost J (V ∘ y) (deriv V ∘ y) y / c) := by
  let P := fun z => ∫ x in (0 : ℝ)..z, m x
  have eq (x z : ℝ) : P z - P x = ∫ r in x..z, m r := by
    exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      hi.intervalIntegrable hi.intervalIntegrable).symm
  have mono : Monotone P := by
    intro x z h
    rw [← sub_nonneg, eq]
    exact intervalIntegral.integral_nonneg_of_ae h posm
  rw [← eq]
  refine (sub_le_sub (mono hv') (mono hu)).trans ?_
  refine exchangePath J (V ∘ y) (deriv V ∘ y) y P mono pos support (2*C) c hc
    (by positivity) ?_ path N edges
  intro i j _ h
  have sub := Icc_subset_Icc (mem j).1 (mem i).2
  have sub' : uIcc (y j) (y i) ⊆ uIcc a b := by rw [uIcc_of_le h, uIcc_of_le ab]; exact sub
  rw [eq]
  refine exchangeSquare V m _ _ C h (hv.mono sub') (hd.mono sub') hi.intervalIntegrable ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub pair] with x hx
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl (mem i).2) hx

end SpatialBarrier

end

/-! ### MemberVariation -/

section

open MeasureTheory Filter Set

namespace SpatialBarrier

noncomputable def memberCoeff (V : ℝ → ℝ) (τ x : ℝ) := (x-τ) * deriv V x - V x

/-- A uniform bound on x²V'' pays for the derivative of the member
weight, even when the inward shift is positive. -/
theorem memberVariation (V : ℝ → ℝ) (a b τ C : ℝ)
    (t0 : 0 ≤ τ) (ta : τ ≤ a) (ab : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval V a b)
    (hd : AbsolutelyContinuousOnInterval (deriv V) a b)
    (curv : ∀ᵐ x ∂volume.restrict (Icc a b),
      0 ≤ deriv (deriv V) x ∧ x^2 * deriv (deriv V) x ≤ C) :
    0 ≤ memberCoeff V τ b - memberCoeff V τ a ∧
    (memberCoeff V τ b - memberCoeff V τ a)^2 ≤
      2 * C * (V b - V a - deriv V a * (b-a)) := by
  let f := fun x : ℝ => x - τ
  have af : AbsolutelyContinuousOnInterval f a b :=
    (show ContDiff ℝ 1 f by unfold f; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have df : deriv f = fun _ => 1 := by
    funext x
    exact ((hasDerivAt_id' x).sub_const τ).deriv
  have eq := af.integral_mul_deriv_eq_deriv_mul hd
  simp only [df, one_mul, hv.integral_deriv_eq_sub] at eq
  have ident : memberCoeff V τ b - memberCoeff V τ a =
      ∫ x in a..b, f x * deriv (deriv V) x := by
    rw [eq]
    unfold memberCoeff f
    ring
  rw [ident]
  constructor
  · rw [intervalIntegral.integral_of_le ab]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self curv] with x hx hc
    exact mul_nonneg (sub_nonneg.mpr (ta.trans hx.1.le)) hc.1
  · refine exchangeSquare V _ a b C ab hv hd
      (hd.intervalIntegrable_deriv.continuousOn_mul af.continuousOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, curv] with x hx cx
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1 le_rfl) curv] with y hy cy
    have fy : 0 ≤ f y := sub_nonneg.mpr (ta.trans (hx.1.trans hy.1))
    have bd : f x * f y ≤ y^2 := by
      rw [sq]
      exact mul_le_mul ((sub_le_self x t0).trans hy.1) (sub_le_self y t0) fy
        (t0.trans (ta.trans (hx.1.trans hy.1)))
    have h := (mul_le_mul_of_nonneg_right bd cy.1).trans cy.2
    linarith only [mul_le_mul_of_nonneg_right h cx.1]

end SpatialBarrier

end

/-! ### LinePayment -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b : ℝ} {F t : ℝ → ℝ}

theorem lineRate (h : LineData F t C a b) (r : 0 < δ) :
    ContinuousOn (lowerRate F δ) (Icc a b) ∧ AntitoneOn (lowerRate F δ) (Icc a b) := by
  have j (x) (hx : x ∈ Icc a b) := (h x hx).self_of_nhds
  have d (x) (hx : x ∈ Icc a b) := sliceDiff (j x hx)
  have m : MonotoneOn F (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (d x hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).2.1.differentiableWithinAt)
    (fun x hx => (d x (interior_subset hx)).2.2.le)
  constructor
  · intro x hx
    have p := (d x hx).1
    have l := (j x hx).1
    have w := (d x hx).2.1.continuousAt
    have e := (weightDerivative r p).continuousAt.comp w
    exact (((e.div w p.ne').mul ((continuousAt_log l.ne').neg.pow 2)).div_const
      64).continuousWithinAt
  intro x hx y hy xy
  have xp := (d x hx).1
  have z := m hx hy xy
  obtain ⟨p,q,k,_⟩ := j y hy
  have l := (zero_lt_one.trans_le k).trans_le (neg_le_neg (log_le_log p q))
  have w : outerWeight δ (F y) ≤ outerWeight δ (F x) := by
    unfold outerWeight
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (sqrt_le_sqrt z) (sqrt_le_sqrt (add_le_add z le_rfl))
        (sqrt_nonneg _) (sqrt_nonneg _))
  have v := div_le_div₀ (outerBounds r xp).1.le w xp z
  exact div_le_div_of_nonneg_right
    (mul_le_mul v (pow_le_pow_left₀ l.le (neg_le_neg (log_le_log (j x hx).1 xy)) 2)
      (sq_nonneg _) (div_nonneg (outerBounds r xp).1.le xp.le)) (by norm_num)

theorem linePayment (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ) :
    (∫ x in a..b, √(lowerRate F δ x))^2 ≤
      outer δ (F b) - outer δ (F a) - deriv (outer δ ∘ F) a * (b-a) := by
  obtain ⟨i,m⟩ := lineRate h r
  obtain ⟨s,j,k⟩ := weakEight ab h c r
  have q : IntervalIntegrable (fun x => √(lowerRate F δ x)) volume a b :=
    i.sqrt.intervalIntegrable_of_Icc ab
  have p := exchangeSquare (outer δ ∘ F) (fun x => √(lowerRate F δ x)) a b (1/2) ab s j q
  rw [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] at p
  apply p
  filter_upwards [ae_restrict_mem measurableSet_Icc,k] with x hx hk
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have z := m hx (show y ∈ Icc a b from ⟨hx.1.trans hy.1,hy.2⟩) hy.1
  have l := (lineBounds (h x hx).self_of_nhds c r).1
  apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt z) (sqrt_nonneg _)).trans
  rw [Real.mul_self_sqrt l.le]
  linarith only [hk.1.1]

theorem lineVariation {τ : ℝ} (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C)
    (r : 0 < δ) (tp : 0 ≤ τ) (ta : τ ≤ a) :
    0 ≤ memberCoeff (outer δ ∘ F) τ b - memberCoeff (outer δ ∘ F) τ a ∧
    (memberCoeff (outer δ ∘ F) τ b - memberCoeff (outer δ ∘ F) τ a)^2 ≤
      2*(4*C+400)*(outer δ (F b)-outer δ (F a)-deriv (outer δ ∘ F) a*(b-a)) := by
  obtain ⟨s,j,k⟩ := weakEight ab h c r
  apply memberVariation _ _ _ _ _ tp ta ab s j
  filter_upwards [ae_restrict_mem measurableSet_Icc,k] with x hx hk
  have l := (lineBounds (h x hx).self_of_nhds c r).1
  constructor
  · linarith only [l,hk.1.1]
  linarith only [hk.2]

end SpatialBarrier

end

/-! ### LineSupport -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b : ℝ} {F t : ℝ → ℝ}

theorem lineSupport (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    0 ≤ outer δ (F x)-outer δ (F y)-deriv (outer δ ∘ F) y*(x-y) := by
  let V := outer δ ∘ F
  have d (z) (hz : z ∈ Icc a b) : DifferentiableAt ℝ V z := by
    have p := sliceDiff (h z hz).self_of_nhds
    exact (outerDerivative r p.1).differentiableAt.comp z p.2.1
  have w : ContinuousOn V (Icc a b) := fun z hz => (d z hz).continuousAt.continuousWithinAt
  have m : MonotoneOn (deriv V) (Icc a b) := by
    apply localSupportMono w
    intro z hz
    have l := lineBounds (h z hz).self_of_nhds c r
    filter_upwards [l.2,self_mem_nhdsWithin] with u hu nu
    have p := sq_pos_of_ne_zero (show u ≠ 0 from nu)
    have j : 0 < quadraticRemainder V z u := l.1.trans_le hu.1.1
    linarith only [(lt_div_iff₀ p).mp j]
  have e (v z : ℝ) (hv : v ∈ Icc a b) (hz : z ∈ Icc a b) (vz : v < z) :
      deriv V v*(z-v) ≤ V z-V v ∧ V z-V v ≤ deriv V z*(z-v) := by
    have i : Icc v z ⊆ Icc a b := Icc_subset_Icc hv.1 hz.2
    obtain ⟨s,hs,eq⟩ := exists_deriv_eq_slope V vz (w.mono i)
      (fun y hy => (d y (i (Ioo_subset_Icc_self hy))).differentiableWithinAt)
    have j := i (Ioo_subset_Icc_self hs)
    exact ⟨(le_div_iff₀ (sub_pos.mpr vz)).mp ((m hv j hs.1.le).trans_eq eq),
      (div_le_iff₀ (sub_pos.mpr vz)).mp (eq.symm.trans_le (m j hz hs.2.le))⟩
  change 0 ≤ V x - V y - deriv V y * (x-y)
  rcases lt_trichotomy x y with l | l | l
  · linarith only [(e x y hx hy l).2]
  · simp [l]
  exact sub_nonneg.mpr (e y x hy hx l).1

theorem linePath {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (y : ι → ℝ)
    (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a b) (pos : ∀ i j, 0 ≤ J i j)
    {κ : ℝ} (kp : 0 < κ) (path : ℕ → ι) (N : ℕ)
    (edges : ∀ n < N, κ ≤ J (path n) (path (n+1)))
    {u v : ℝ} (hu : y (path N) ≤ u) (hv : v ≤ y (path 0)) (uv : u ≤ v) :
    (∫ x in u..v, √(lowerRate F δ x)) ≤ N * √(exchangeCost J
      ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ) := by
  obtain ⟨i,m⟩ := lineRate h r
  obtain ⟨s,j,k⟩ := weakEight ab h c r
  let f := fun x => √(lowerRate F δ x)
  let g := (Icc a b).indicator f
  have gi : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr
    i.sqrt.integrableOn_Icc
  have gp : ∀ᵐ x, 0 ≤ g x := Eventually.of_forall fun x =>
    indicator_nonneg (fun _ _ => sqrt_nonneg _) x
  have e (x) (hx : x ∈ Icc a b) : g x = f x := indicator_of_mem hx _
  have pair : ∀ᵐ x ∂volume.restrict (Icc a b), ∀ᵐ z ∂volume.restrict (Icc x b),
      g x*g z ≤ 1/2*deriv (deriv (outer δ ∘ F)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,k] with x hx hk
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have w : z ∈ Icc a b := ⟨hx.1.trans hz.1,hz.2⟩
    rw [e x hx,e z w]
    have l := (lineBounds (h x hx).self_of_nhds c r).1
    apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (m hx w hz.1)) (sqrt_nonneg _)).trans
    rw [Real.mul_self_sqrt l.le]
    linarith only [hk.1.1]
  have a' := pathIntegral J (outer δ ∘ F) g y a b (1/2) κ ab mem s j gi gp pair pos
    (fun i j => lineSupport h c r (mem i) (mem j)) kp (by norm_num) path N edges u v hu hv
  rw [show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] at a'
  apply le_trans (le_of_eq _) a'
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le uv]
  exact fun x hx => (e x ⟨(mem _).1.trans (hu.trans hx.1),hx.2.trans (hv.trans (mem _).2)⟩).symm

end SpatialBarrier

end

/-! ### WeightDrop -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b : ℝ} {F t : ℝ → ℝ}

theorem weightBound {x z : ℝ} (h : SliceAt F C z x) (r : 0 < δ) :
    outerCurv δ (F x)*deriv F x ≤
      56*√(outerWeight δ (F x)/F x)*√(lowerRate F δ x) := by
  obtain ⟨hp,_,v⟩ := sliceDiff h
  obtain ⟨xp,xt,l,g⟩ := h
  have yp := (zero_lt_one.trans_le l).trans_le (neg_le_neg (log_le_log xp xt))
  have w := outerBounds r hp
  have p := (div_pos w.1 hp).le
  have d := unshift g.1.2.1
  have u : deriv F x ≤ 7*(-log x) := d.deriv.trans_le g.2
  apply (mul_le_mul w.2.2.2.1 u v.le p).trans_eq
  unfold lowerRate
  rw [Real.sqrt_div (mul_nonneg p (sq_nonneg _)),Real.sqrt_mul p,
    Real.sqrt_sq yp.le,show √(64:ℝ) = 8 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  linear_combination -7*(-log x)*Real.sq_sqrt p

theorem weightDrop (ab : a ≤ b) (h : LineData F t C a b) (r : 0 < δ) :
    0 ≤ outerWeight δ (F a)-outerWeight δ (F b) ∧
    outerWeight δ (F a)-outerWeight δ (F b) ≤
      56*√(outerWeight δ (F a)/F a)*(∫ x in a..b, √(lowerRate F δ x)) := by
  have i (x) (hx : x ∈ Icc a b) := (h x hx).self_of_nhds
  have d (x) (hx : x ∈ Icc a b) := sliceDiff (i x hx)
  have m : MonotoneOn F (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (d x hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).2.1.differentiableWithinAt)
    (fun x hx => (d x (interior_subset hx)).2.2.le)
  have ha := left_mem_Icc.mpr ab
  have ap := (d a ha).1
  have l (x) (hx : x ∈ Icc a b) : outerWeight δ (F x) ≤ outerWeight δ (F a) := by
    have z := m ha hx hx.1
    unfold outerWeight
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (sqrt_le_sqrt z) (sqrt_le_sqrt (add_le_add z le_rfl))
        (sqrt_nonneg _) (sqrt_nonneg _))
  refine ⟨sub_nonneg.mpr (l b (right_mem_Icc.mpr ab)),?_⟩
  let B := 56*√(outerWeight δ (F a)/F a)
  have k (x) (hx : x ∈ Icc a b) :=
    (weightDerivative r (d x hx).1).comp x (d x hx).2.1.hasDerivAt
  have j : IntegrableOn (fun x => -(B*√(lowerRate F δ x))) (Icc a b) :=
    (continuousOn_const.mul (lineRate h r).1.sqrt).neg.integrableOn_Icc
  have v := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ab
    (fun x hx => (k x hx).continuousAt.continuousWithinAt)
    (g' := fun x => -outerCurv δ (F x)*deriv F x)
    (fun x hx => (k x (Ioo_subset_Icc_self hx)).hasDerivWithinAt) j
    (fun x hx => by
      have e := Ioo_subset_Icc_self hx
      have z := div_le_div₀ (outerBounds r ap).1.le (l x e) ap (m ha e e.1)
      change -(B*√(lowerRate F δ x)) ≤ -outerCurv δ (F x)*deriv F x
      rw [neg_mul,neg_le_neg_iff]
      exact (weightBound (i x e) r).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt z) (by norm_num)) (sqrt_nonneg _)))
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at v
  simp only [Function.comp_apply,B] at v
  linarith only [v]

end SpatialBarrier

end

/-! ### LocalSlope -/

section

open MeasureTheory Set Filter

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

/-- Local curvature is enough. The path may leave the interval where
the upper bound holds, and no lower bound on the interval length enters. -/
theorem localSlopeTransfer (J : ι → ι → ℝ) (V : ℝ → ℝ) (y : ι → ℝ)
    (a b C c : ℝ) (ab : a ≤ b) (mem : ∀ i, y i ∈ Icc a b)
    (hv : AbsolutelyContinuousOnInterval V a b)
    (hd : AbsolutelyContinuousOnInterval (deriv V) a b)
    (conv : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ deriv (deriv V) x)
    (pos : ∀ i j, 0 ≤ J i j)
    (support : ∀ i j, 0 ≤ V (y i) - V (y j) - deriv V (y j) * (y i - y j))
    (hc : 0 < c) (hC : 0 ≤ C)
    (path : ℕ → ι) (N : ℕ) (edges : ∀ n < N, c ≤ J (path n) (path (n+1)))
    (u v : ℝ) (hu : y (path N) ≤ u) (hv' : v ≤ y (path 0)) (uv : u ≤ v)
    (upper : ∀ᵐ x ∂volume.restrict (Ioc u v), deriv (deriv V) x ≤ C) :
    deriv V v - deriv V u ≤ N * Real.sqrt (2*C * exchangeCost J (V ∘ y) (deriv V ∘ y) y / c) := by
  have sub := Icc_subset_Icc ((mem (path N)).1.trans hu) (hv'.trans (mem (path 0)).2)
  have loc := hd.mono (c := u) (d := v) (by rw [uIcc_of_le uv, uIcc_of_le ab]; exact sub)
  let m := (Ioc u v).indicator (deriv (deriv V))
  have hi : Integrable m := (integrable_indicator_iff measurableSet_Ioc).mpr
    loc.intervalIntegrable_deriv.1
  have bd : ∀ᵐ x, 0 ≤ m x ∧ m x ≤ C := by
    have lo := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans sub) conv
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp lo,
      (ae_restrict_iff' measurableSet_Ioc).mp upper] with x hx hx'
    by_cases h : x ∈ Ioc u v
    · rw [show m x = _ from indicator_of_mem h (deriv (deriv V))]
      exact ⟨hx h, hx' h⟩
    · simp [m, h, hC]
  have eq : deriv V v - deriv V u = ∫ x in u..v, m x := by
    rw [← loc.integral_deriv_eq_sub, intervalIntegral.integral_of_le uv,
      intervalIntegral.integral_of_le uv]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (indicator_of_mem hx (deriv (deriv V))).symm
  rw [eq]
  refine pathIntegral J V m y a b C c ab mem hv hd hi (bd.mono fun _ h => h.1) ?_
    pos support hc hC path N edges u v hu hv'
  filter_upwards [conv, ae_restrict_of_ae bd] with x hx mx
  filter_upwards [ae_restrict_of_ae bd] with z mz
  have hl : m x ≤ deriv (deriv V) x := by
    by_cases h : x ∈ Ioc u v <;> simp [m,h,hx]
  rw [mul_comm C]
  exact mul_le_mul hl mz.2 mz.1 hx

end SpatialBarrier

end

/-! ### PathPayment -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b : ℝ} {F t : ℝ → ℝ}

theorem pathWeight {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (y : ι → ℝ)
    (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a b) (pos : ∀ i j, 0 ≤ J i j)
    {κ : ℝ} (kp : 0 < κ) (path : ℕ → ι) (N : ℕ)
    (edges : ∀ n < N, κ ≤ J (path n) (path (n+1)))
    {u v : ℝ} (hu : y (path N) ≤ u) (hv : v ≤ y (path 0)) (uv : u ≤ v) :
    outerWeight δ (F u)-outerWeight δ (F v) ≤
      56*√(outerWeight δ (F u)/F u)*(N * √(exchangeCost J
      ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ)) := by
  have l : LineData F t C u v := fun x hx =>
    h x ⟨(mem _).1.trans (hu.trans hx.1),hx.2.trans (hv.trans (mem _).2)⟩
  exact (weightDrop uv l r).2.trans (mul_le_mul_of_nonneg_left
    (linePath J y ab h c r mem pos kp path N edges hu hv uv) (by positivity))

theorem pathSlope {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (y : ι → ℝ)
    (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a b) (pos : ∀ i j, 0 ≤ J i j)
    {κ : ℝ} (kp : 0 < κ) (path : ℕ → ι) (N : ℕ)
    (edges : ∀ n < N, κ ≤ J (path n) (path (n+1)))
    {u v : ℝ} (hu : y (path N) ≤ u) (hv : v ≤ y (path 0)) (uv : u ≤ v)
    {p : ℝ} (pp : 0 < p) (low : ∀ x ∈ Ioc u v, p ≤ t x*x) :
    deriv (outer δ ∘ F) v - deriv (outer δ ∘ F) u ≤
      N * √(2*((4*C+1600)/p)*exchangeCost J
        ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ) := by
  have sub : Ioc u v ⊆ Icc a b := fun x hx =>
    ⟨(mem _).1.trans (hu.trans hx.1.le),hx.2.trans (hv.trans (mem _).2)⟩
  obtain ⟨s,j,k⟩ := weakEight ab h c r
  refine localSlopeTransfer J (outer δ ∘ F) y a b ((4*C+1600)/p) κ ab mem s j ?_ pos
    (fun i j => lineSupport h c r (mem i) (mem j)) kp (by positivity) path N edges u v hu hv uv ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc,k] with x hx hk
    have z := (lineBounds (h x hx).self_of_nhds c r).1
    linarith only [z,hk.1.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset sub k]
    with x hx hk
  have z := (hk.1.2.trans (sharpRate (h x (sub hx)).self_of_nhds)).trans
    (div_le_div_of_nonneg_left (by positivity) pp (low x hx))
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)] at z
  exact z.trans_eq (by ring)

end SpatialBarrier

end

/-! ### EndpointWeight -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b : ℝ} {F t : ℝ → ℝ}

theorem endpointWeight {x z : ℝ} (h : SliceAt F C z x) (r : 0 < δ) :
    outerWeight δ (F x)*(-log x) ≤ 8*√(lowerRate F δ x) ∧
    outerWeight δ (F x)*(x*(-log x)) ≤ 4 := by
  have hp := (sliceDiff h).1
  obtain ⟨xp,xt,l,g⟩ := h
  have tp := xp.trans_le xt
  have lp := zero_lt_one.trans_le l
  have yp := lp.trans_le (neg_le_neg (log_le_log xp xt))
  obtain ⟨wp,w,_,_,_⟩ := outerBounds r hp
  constructor
  · have e : outerWeight δ (F x) ≤ √(outerWeight δ (F x)/F x) := by
      apply (Real.le_sqrt wp.le (by positivity)).mpr
      rw [sq]
      exact (mul_le_mul_of_nonneg_left w wp.le).trans_eq (by ring)
    apply (mul_le_mul_of_nonneg_right e yp.le).trans_eq
    unfold lowerRate
    rw [Real.sqrt_div (mul_nonneg (div_pos wp hp).le (sq_nonneg (-log x))),Real.sqrt_mul (by positivity),Real.sqrt_sq yp.le,
      show √(64:ℝ) = 8 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    ring
  have e : x*(-log x) ≤ 2*z*(-log z) := by
    have v := mul_le_mul xt (logRatio xp xt l) (mul_nonneg xp.le (sq_nonneg _)) tp.le
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [v]
  have a : z*(-log z)/2 ≤ F x := by simpa using! g.1.1.1
  apply (mul_le_mul_of_nonneg_right w (mul_pos xp yp).le).trans
  rw [one_div,inv_mul_le_iff₀ hp]
  linarith only [a,e]

theorem endpointLength (ab : a ≤ b) (h : LineData F t C a b) (r : 0 < δ) :
    outerWeight δ (F b)*(b-a) ≤ 8*(∫ x in a..b, √(lowerRate F δ x)) := by
  have z := (h b (right_mem_Icc.mpr ab)).self_of_nhds
  have w := (outerBounds r (sliceDiff z).1).1
  have p := z.2.2.1.trans (neg_le_neg (log_le_log z.1 z.2.1))
  have e := (le_mul_of_one_le_right w.le p).trans (endpointWeight z r).1
  obtain ⟨i,m⟩ := lineRate h r
  have j : ∀ᵐ x ∂volume.restrict (Icc a b), √(lowerRate F δ b) ≤ √(lowerRate F δ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sqrt_le_sqrt (m hx (right_mem_Icc.mpr ab) hx.2)
  have l := intervalIntegral.integral_mono_ae_restrict ab
    (intervalIntegrable_const (c := √(lowerRate F δ b))) (i.sqrt.intervalIntegrable_of_Icc ab) j
  rw [intervalIntegral.integral_const,smul_eq_mul] at l
  linarith only [l,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr ab)]

end SpatialBarrier

end

/-! ### PaidRestore -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {p d v y u t T Z E R B W U M A : ℝ}

theorem movingCharge (tp : 0 < t) (pp : 0 < p) (ap : 0 < A) (big : p ≤ A*t^2)
    (z : W*(u-y) ≤ 8*M) (mp : 0 ≤ M) :
    W*((u-y)/t) ≤ 8*√A*(M/√p) := by
  have q : √p ≤ √A*t := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,sq_sqrt ap.le]
    exact ⟨by positivity,big⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ tp (sqrt_pos_of_pos pp)]
  linarith only [mul_le_mul_of_nonneg_right z (sqrt_nonneg p),
    mul_le_mul_of_nonneg_left q mp]

theorem weightCharge {H : ℝ} (pp : 0 < p) (mp : 0 ≤ M) (ep : 0 ≤ E)
    (dp : 0 ≤ d) (hp : 0 < H) (lo : t*(-log t)/2 ≤ H) (w : W ≤ 1/H)
    (drop : W-U ≤ 56*√(W/H)*M) (price : √p*d ≤ E*t*(-log t)) :
    (W-U)*d ≤ 112*E*(M/√p) := by
  have a : √(W/H) ≤ 1/H := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,(div_le_div_of_nonneg_right w hp.le).trans_eq (by ring)⟩
  have j := drop.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by norm_num)) mp)
  have b : (W-U)*H ≤ 56*M := by
    rw [← le_div_iff₀ hp]
    exact j.trans_eq (by ring)
  have c : √p*d ≤ 2*E*H := by
    linarith only [price,mul_le_mul_of_nonneg_left lo ep]
  rw [← mul_div_assoc,le_div_iff₀ (sqrt_pos_of_pos pp)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right b (mul_nonneg (sqrt_nonneg p) dp),
    mul_le_mul_of_nonneg_left c mp]

theorem paidRestore (h : RestoredAt d v p y u t T Z E R B)
    (tp : 0 < t) (pp : 0 < p) (ap : 0 < A) (big : p ≤ A*t^2) (mp : 0 ≤ M)
    (zp : 0 ≤ Z) (rp : 0 ≤ R) (bp : 0 ≤ B) (up : 0 ≤ U) (ord : U ≤ W)
    (move : U*(u-y) ≤ 8*M) (unit : U*(u*(-log u)) ≤ 4)
    (cap : U*T ≤ 2) (change : (W-U)*d ≤ 112*E*(M/√p)) :
    W*d ≤ U*v + (160*R+8*B+4*W*Z/t) + (112*E+64*√A)*(M/√p) := by
  have j := movingCharge tp pp ap big move mp
  have a := mul_le_mul_of_nonneg_right ord (div_nonneg zp tp.le)
  linear_combination mul_le_mul_of_nonneg_left h.2.2 up + change + 8*j + 4*a +
    40*mul_le_mul_of_nonneg_left unit rp + 4*mul_le_mul_of_nonneg_left cap bp

end SpatialBarrier

end

/-! ### LineRestore -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ y u p d Z E R B A M : ℝ} {F t : ℝ → ℝ}

theorem lineRestore (yu : y ≤ u) (h : LineData F t C y u) (r : 0 < δ)
    (pp : 0 < p) (ap : 0 < A) (big : p ≤ A*(t y)^2)
    (mp : 0 ≤ M) (zp : 0 ≤ Z) (ep : 0 ≤ E) (rp : 0 ≤ R) (bp : 0 ≤ B)
    (cost : (∫ x in y..u, √(lowerRate F δ x)) ≤ M)
    (b : RestoredAt d (deriv F u) p y u (t y) (t u) Z E R B) :
    outerWeight δ (F y)*d ≤ -deriv (outer δ ∘ F) u +
      (160*R+8*B+4*outerWeight δ (F y)*Z/t y) + (112*E+64*√A)*(M/√p) := by
  have l := (h y (left_mem_Icc.mpr yu)).self_of_nhds
  have j := (h u (right_mem_Icc.mpr yu)).self_of_nhds
  have tp := l.1.trans_le l.2.1
  have tq := j.1.trans_le j.2.1
  obtain ⟨hp,_,_⟩ := sliceDiff l
  obtain ⟨hq,dq,_⟩ := sliceDiff j
  have a := outerBounds r hp
  have e := outerBounds r hq
  have z := weightDrop yu h r
  have w := z.2.trans (mul_le_mul_of_nonneg_left cost (by positivity))
  have low : t y*(-log (t y))/2 ≤ F y := by simpa using! l.2.2.2.1.1.1
  have hi : t u*(-log (t u))/2 ≤ F u := by simpa using! j.2.2.2.1.1.1
  have cap : outerWeight δ (F u)*t u ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right e.2.1 tq.le).trans
    rw [one_div,inv_mul_le_iff₀ hq]
    linarith only [hi,mul_le_mul_of_nonneg_left j.2.2.1 tq.le]
  have diff := ((outerDerivative r hq).comp u dq.hasDerivAt).deriv
  rw [diff,neg_mul,neg_neg]
  exact paidRestore b tp pp ap big mp zp rp bp e.1.le (sub_nonneg.mp z.1)
    ((endpointLength yu h r).trans (mul_le_mul_of_nonneg_left cost (by norm_num)))
    (endpointWeight j r).2 cap (weightCharge pp mp ep b.1 hp low a.2.1 w b.2.1)

theorem lineSlope {a b : ℝ} (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ) :
    MonotoneOn (deriv (outer δ ∘ F)) (Icc a b) ∧
    ∀ x ∈ Icc a b, 0 ≤ -deriv (outer δ ∘ F) x := by
  have j (x) (hx : x ∈ Icc a b) := sliceDiff (h x hx).self_of_nhds
  constructor
  · have e : ContinuousOn (outer δ ∘ F) (Icc a b) := fun x hx =>
      ((outerDerivative r (j x hx).1).continuousAt.comp
        (j x hx).2.1.continuousAt).continuousWithinAt
    apply localSupportMono e
    intro z hz
    have l := lineBounds (h z hz).self_of_nhds c r
    filter_upwards [l.2,self_mem_nhdsWithin] with v hv nv
    have p := sq_pos_of_ne_zero (show v ≠ 0 from nv)
    linarith only [(lt_div_iff₀ p).mp (l.1.trans_le hv.1.1)]
  intro x hx
  obtain ⟨p,d,v⟩ := j x hx
  rw [((outerDerivative r p).comp x d.hasDerivAt).deriv,neg_mul,neg_neg]
  exact (mul_pos (outerBounds r p).1 v).le

noncomputable def transferPoint (y h t c p : ℝ) := max y (min h (c*p/t))

theorem transferCases {h c : ℝ} (yp : 0 < y) (tp : 0 < t y) (m : Monotone t) :
    y ≤ transferPoint y h (t y) c p ∧
    transferPoint y h (t y) c p ≤ max y h ∧
    (transferPoint y h (t y) c p = y ∨ transferPoint y h (t y) c p ≤ c*p/t y) ∧
    (transferPoint y h (t y) c p < h →
      ∀ x ∈ Ioc (transferPoint y h (t y) c p) h, c*p ≤ t x*x) := by
  unfold transferPoint
  refine ⟨le_max_left _ _,max_le_max le_rfl (min_le_left _ _),?_,?_⟩
  · rcases le_total (min h (c*p/t y)) y with l | l
    · exact Or.inl (max_eq_left l)
    exact Or.inr (max_le (l.trans (min_le_right _ _)) (min_le_right _ _))
  intro j x hx
  have e : min h (c*p/t y) < h := lt_of_le_of_lt (le_max_right _ _) j
  have z : c*p/t y ≤ h := by
    by_contra! l
    rw [min_eq_left l.le] at e
    exact (lt_irrefl _ e)
  have l := (le_max_left _ _).trans hx.1.le
  have v := (le_max_right _ _).trans hx.1.le
  rw [min_eq_right z] at v
  exact ((div_le_iff₀ tp).mp v).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (m l) (yp.le.trans l))

end SpatialBarrier

end

/-! ### OutputIntegral -/

section

open MeasureTheory Set intervalIntegral

namespace SpatialBarrier

/-- Integrate the inverse square root error in the transfer to the
actual receiving member. No bound at the singular endpoint is needed. -/
theorem outputIntegral (D : ℝ → ℝ) (b d S E C Q : ℝ) (hd : 0 ≤ d) (db : d ≤ b)
    (hs : 0 ≤ S) (hq : 0 ≤ Q) (hi : IntervalIntegrable D volume 0 d)
    (point : ∀ p ∈ Ioo 0 d, D p ≤ S + E + C * Real.sqrt (Q / p)) :
    (∫ p in (0 : ℝ)..d, D p) ≤ b*S + d*E + 2*C*Real.sqrt (d*Q) := by
  have hr : -1 < -(1/2 : ℝ) := by norm_num
  have hp : ∀ p ∈ Ioo 0 d, D p ≤ S + E + (C * Real.sqrt Q) * p ^ (-(1/2 : ℝ)) := by
    intro p h
    have a := point p h
    rw [Real.sqrt_div hq, div_eq_mul_inv, ← mul_assoc] at a
    rw [Real.rpow_neg h.1.le, ← Real.sqrt_eq_rpow]
    exact a
  have k : IntervalIntegrable (fun p : ℝ => p ^ (-(1/2 : ℝ))) volume 0 d :=
    intervalIntegrable_rpow' hr
  have h := integral_mono_on_of_le_Ioo hd hi
    ((_root_.intervalIntegrable_const (c := S + E)).add (k.const_mul (C * Real.sqrt Q))) hp
  rw [intervalIntegral.integral_add _root_.intervalIntegrable_const (k.const_mul _), intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr),
    show -(1/2 : ℝ) + 1 = 1/2 by norm_num, Real.zero_rpow (by norm_num),
    ← Real.sqrt_eq_rpow] at h
  rw [Real.sqrt_mul hd]
  linarith [mul_le_mul_of_nonneg_right db hs]

end SpatialBarrier

end

/-! ### PathEleven -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b p d Z E R B A β : ℝ} {F t : ℝ → ℝ}

theorem splitCharge {Q κ : ℝ} (N : ℕ) (p0 : 0 < p) (b0 : 0 < β) (cp : 0 ≤ C) :
    N * √(2*((4*C+1600)/(β*p))*Q/κ) =
      √(2*(4*C+1600)/β) * (N * √(Q/κ)/√p) := by
  rw [show 2*((4*C+1600)/(β*p))*Q/κ = (2*(4*C+1600)/β/p)*(Q/κ) by ring,
    sqrt_mul (by positivity),sqrt_div (by positivity)]
  ring

noncomputable def transferCost (E A C β : ℝ) :=
  112*E+64*√A+√(2*(4*C+1600)/β)

theorem pathEleven {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (y : ι → ℝ)
    (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a b) (pos : ∀ i j, 0 ≤ J i j)
    {κ : ℝ} (kp : 0 < κ) (path : ℕ → ι) (N : ℕ)
    (edges : ∀ n < N, κ ≤ J (path n) (path (n+1)))
    {x z : ℝ} (xm : x ∈ Icc (y (path N)) (y (path 0)))
    (zm : z ∈ Icc (y (path N)) (y (path 0))) (mt : Monotone t)
    (pp : 0 < p) (ap : 0 < A) (big : p ≤ A*(t x)^2) (be : 0 < β)
    (zp : 0 ≤ Z) (ep : 0 ≤ E) (rp : 0 ≤ R) (bp : 0 ≤ B)
    (ready : ∀ u, x ≤ u → u ≤ max x z → (u = x ∨ u ≤ β*p/t x) →
      RestoredAt d (deriv F u) p x u (t x) (t u) Z E R B) :
    outerWeight δ (F x)*d ≤ -deriv (outer δ ∘ F) z +
      (160*R+8*B+4*outerWeight δ (F x)*Z/t x) + transferCost E A C β *
      (N * √(exchangeCost J ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ)/√p) := by
  let u := transferPoint x z (t x) β p
  have sub : Icc (y (path N)) (y (path 0)) ⊆ Icc a b :=
    Icc_subset_Icc (mem _).1 (mem _).2
  have w := (h x (sub xm)).self_of_nhds
  obtain ⟨l,j,k,cut⟩ := transferCases (h := z) (c := β) (p := p) w.1 (w.1.trans_le w.2.1) mt
  have um : u ∈ Icc (y (path N)) (y (path 0)) :=
    ⟨xm.1.trans l,j.trans (max_le xm.2 zm.2)⟩
  let M := N * √(exchangeCost J ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ)
  have mp : 0 ≤ M := by unfold M; positivity
  have v : LineData F t C x u := fun s hs => h s (sub (Icc_subset_Icc xm.1 um.2 hs))
  have i := linePath J y ab h c r mem pos kp path N edges xm.1 um.2 l
  have paid := lineRestore l v r pp ap big mp zp ep rp bp i (ready u l j k)
  have slope : deriv (outer δ ∘ F) z - deriv (outer δ ∘ F) u ≤
      √(2*(4*C+1600)/β) * (M/√p) := by
    rcases lt_or_ge u z with lt | ge
    · have a' := pathSlope J y ab h c r mem pos kp path N edges um.1 zm.2 lt.le
        (mul_pos be pp) (cut lt)
      rw [splitCharge N pp be c] at a'
      exact a'
    exact (sub_nonpos.mpr ((lineSlope h c r).1 (sub zm) (sub um) ge)).trans (by positivity)
  unfold transferCost
  change outerWeight δ (F x)*d ≤ -deriv (outer δ ∘ F) z +
    (160*R+8*B+4*outerWeight δ (F x)*Z/t x) +
    (112*E+64*√A+√(2*(4*C+1600)/β))*(M/√p)
  linear_combination paid + slope

end SpatialBarrier

end

/-! ### IntegratedEleven -/

section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b p d Z E R B A β : ℝ} {F t : ℝ → ℝ}

theorem integratedEleven {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (y : ι → ℝ)
    (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a b) (pos : ∀ i j, 0 ≤ J i j)
    {κ : ℝ} (kp : 0 < κ) (path : ℕ → ι) (N : ℕ)
    (edges : ∀ n < N, κ ≤ J (path n) (path (n+1)))
    {x z : ℝ} (xm : x ∈ Icc (y (path N)) (y (path 0)))
    (zm : z ∈ Icc (y (path N)) (y (path 0))) (mt : Monotone t)
    (D : ℝ → ℝ) (anti : Antitone D) (ap : 0 < A) (be : 0 < β)
    (zp : 0 ≤ Z) (ep : 0 ≤ E) (rp : 0 ≤ R) (bp : 0 ≤ B)
    {b₀ : ℝ} (dp : 0 ≤ d) (db : d ≤ b₀) (big : d ≤ A*(t x)^2)
    (ready : ∀ p ∈ Ioo 0 d, ∀ u, x ≤ u → u ≤ max x z → (u = x ∨ u ≤ β*p/t x) →
      RestoredAt (D p) (deriv F u) p x u (t x) (t u) Z E R B) :
    (∫ p in (0:ℝ)..d, outerWeight δ (F x)*D p) ≤
      b₀*(-deriv (outer δ ∘ F) z) + d*(160*R+8*B+4*outerWeight δ (F x)*Z/t x) +
      2*transferCost E A C β*√d*(N * √(exchangeCost J
        ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ)) := by
  let M := N * √(exchangeCost J ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ)
  have mp : 0 ≤ M := by unfold M; positivity
  have hz := (lineSlope h c r).2 z (Icc_subset_Icc (mem _).1 (mem _).2 zm)
  have i : IntervalIntegrable (fun p => outerWeight δ (F x)*D p) volume 0 d :=
    anti.intervalIntegrable.const_mul _
  have j := outputIntegral _ b₀ d _ (160*R+8*B+4*outerWeight δ (F x)*Z/t x)
    (transferCost E A C β) (M^2) dp db hz (sq_nonneg _) i (fun p hp => by
      rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq mp]
      exact pathEleven J y ab h c r mem pos kp path N edges xm zm mt hp.1 ap
        (hp.2.le.trans big) be zp ep rp bp (ready p hp))
  rw [Real.sqrt_mul dp,Real.sqrt_sq mp,← mul_assoc _ (√d)] at j
  exact j

end SpatialBarrier

end

/-! ### MixRestore -/

section

open Real Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H A M β t T p : ℝ}

noncomputable def mixDemand (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (x : Fin n → ℝ) (q : x ∈ positiveCone (Fin n))
    (b : ∀ i, ι i → ℝ) (u : ∀ i j, 0 ≤ b i j) (o : ∀ i, ι i) (w : J → ℝ)
    (t p : ℝ) :=
  ∑ i, w i*((S i).input x (b i) q (u i)).demand G I (o i) t p

theorem mixDemandMono (I : Finset (Fin n))
    (x : Fin n → ℝ) (q : x ∈ positiveCone (Fin n))
    (b : ∀ i, ι i → ℝ) (u : ∀ i j, 0 ≤ b i j) (o : ∀ i, ι i) (w : J → ℝ)
    (wp : ∀ i, 0 ≤ w i) (tp : 0 < t) (tu : t ≤ 1)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G) :
    Antitone (mixDemand S G I x q b u o w t) := by
  intro p₁ p₂ h
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (((S i).input x (b i) q (u i)).demandMono tp tu sm g s I (o i) h) (wp i)

theorem mixRestore [∀ i, DecidableEq (ι i)] (I : Finset (Fin n)) (k : Fin n)
    (x y : Fin n → ℝ) (q : x ∈ positiveCone (Fin n)) (h : y ∈ positiveCone (Fin n))
    (b : ∀ i, ι i → ℝ) (u : ∀ i j, 0 ≤ b i j) (o : ∀ i, ι i) (w : J → ℝ)
    (wp : ∀ i, 0 ≤ w i) (wm : ∑ i, w i = 1) (slot : ∀ i, (S i).slot (o i) = k)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G)
    (lp : 0 ≤ L) (dp : 0 ≤ D) (bound : ∀ v, 0 ≤ G v ∧ G v ≤ M)
    (kp : ∀ i j, 0 < (S i).K j) (ap : 0 < A)
    (cover : ∀ i, 2*((S i).K (o i)+(S i).P (o i)) ≤ A)
    (small : ∀ i, 2*((S i).K (o i)+2*(S i).P (o i))*β ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1) (late : 1 ≤ -log t)
    (st : ∀ i, (S i).SmallScale G H t) (su : ∀ i, (S i).SmallScale G H T)
    (pp : 0 < p) (big : p ≤ A*t^2)
    (le : t ≤ T) (eq : T-t = y k-x k) (mass : ∑ j, y j = T)
    (yk : x k ≤ y k) (same : ∀ j, j ≠ k → y j = x j)
    (alt : y k = x k ∨ y k ≤ β*p/t) :
    RestoredAt (mixDemand S G I x q b u o w t p) (deriv (mixStep S G I T y h b u k w) 0)
      p (x k) (y k) t T (∑ j ∈ I, x j) (2*√A*(L+7))
      (∑ i, w i*(S i).refCost L H) (∑ i, w i*(S i).creditBound) := by
  let F i := ((S i).input y (b i) h (u i)).selectedStep G I T k
  have dc (i) : DifferentiableAt ℝ (F i) 0 := by
    let R := (S i).input y (b i) h (u i)
    have f := R.externalFirst (tp.trans_le le) I g bound
    exact (R.jointNumerator (tp.trans_le le) k I s sm g
      (fun v => (abs_of_nonneg (bound v).1).trans_le (bound v).2) dp f.1 f.2).differentiableAt
  have d : HasDerivAt (mixStep S G I T y h b u k w) (∑ i, w i*deriv (F i) 0) 0 :=
    HasDerivAt.fun_sum fun i _ => (dc i).hasDerivAt.const_mul (w i)
  rw [d.deriv]
  unfold mixDemand
  apply restoreMean wp wm
  intro i
  let R := (S i).input x (b i) q (u i)
  have e : R.slot (o i) = k := slot i
  have j := R.patchRestore I (o i) tp tu late pp lp ap big (cover i) (small i)
    (st i).2.2.2.1 sm g s y h (by rw [e]; exact yk) (by rw [e]; exact same)
    (by rw [e]; exact alt) le (by rw [e]; exact eq) mass (su i).2.1 (su i).2.2.1
    (kp i) dp (fun v => (abs_of_nonneg (bound v).1).trans_le (bound v).2)
    (H := H) (fun a ha => (su i).2.2.2.2 y h mass (b i) a ⟨tp.trans_le ha.1,ha.2⟩)
  rw [e] at j
  exact j

end SpatialBarrier.Frame.ScaleData

end

/-! ### OutputSlot -/

section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame

structure ValidPrice {n : ℕ} (G : (Fin n → ℝ) → ℝ) (L D H M : ℝ) : Prop where
  lp : 0 ≤ L
  dp : 0 ≤ D
  smooth : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v
  ray : RayControl G L D
  support : SupportsCone G
  bound : ∀ v, 0 ≤ G v ∧ G v ≤ M
  near : ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) →
    |G x - ideal x| ≤ n*L*‖x‖ ∧ WeightedHessian G x H ∧ ∀ k, |ScaleData.slopeField G k x + log (x k)| ≤ L

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    {G : (Fin n → ℝ) → ℝ} {L D H A M β a d y z p : ℝ}

structure OutputSlot (S : ∀ i, ScaleData n (ι i)) (A β : ℝ) where
  k : Fin n
  x : Fin n → ℝ
  b : ∀ i, ι i → ℝ
  o : ∀ i, ι i
  w : J → ℝ
  xk : x k = 0
  xp : ∀ j, j ≠ k → 0 < x j
  bp : ∀ i j, 0 ≤ b i j
  wp : ∀ i, 0 ≤ w i
  wm : ∑ i, w i = 1
  slot : ∀ i, (S i).slot (o i) = k
  cover : ∀ i, 2*((S i).K (o i)+(S i).P (o i)) ≤ A
  small : ∀ i, 2*((S i).K (o i)+2*(S i).P (o i))*β ≤ 1

namespace OutputSlot
open ScaleData
variable {S : ∀ i, ScaleData n (ι i)} (U : OutputSlot S A β)
noncomputable def total (y : ℝ) := (∑ j, U.x j)+y
noncomputable def atValue (y : ℝ) := stepPoint U.x U.k y
noncomputable def line (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) :=
  mixLine S G I U.x U.b U.k U.w
noncomputable def selected (I : Finset (Fin n)) (y : ℝ) := ∑ j ∈ I, U.atValue y j
noncomputable def ref (L H : ℝ) := ∑ i, U.w i*(S i).refCost L H
noncomputable def credits := ∑ i, U.w i*(S i).creditBound

omit [∀ i, Fintype (ι i)] in
theorem atSlot (y : ℝ) : U.atValue y U.k = y := by rw [atValue,stepDiag,U.xk,zero_add]

omit [∀ i, Fintype (ι i)] in
theorem atPos (hy : 0 < y) : U.atValue y ∈ positiveCone (Fin n) := by
  intro j
  by_cases h : j = U.k
  · rw [h,U.atSlot]; exact hy
  simpa [atValue,stepPoint,h] using! U.xp j h

omit [∀ i, Fintype (ι i)] in
theorem atMass (y : ℝ) : ∑ j, U.atValue y j = U.total y := by
  simp [total,atValue,stepPoint,Finset.sum_add_distrib,Pi.single_apply]

omit [∀ i, Fintype (ι i)] in
theorem totalPos (hy : 0 < y) : 0 < U.total y := by
  have z := U.atPos hy
  rw [← U.atMass]
  exact (z U.k).trans_le (Finset.single_le_sum (fun j _ => (z j).le) (Finset.mem_univ U.k))

noncomputable def output (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) {y : ℝ} (hy : 0 < y) :=
  mixDemand S G I (U.atValue y) (U.atPos hy) U.b U.bp U.o U.w (U.total y)

def Ready (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (D H a d : ℝ) :=
  LineData (U.line G I) U.total (mixCost S D U.w) a d ∧
    ∀ y ∈ Icc a d, ∀ i, (S i).SmallScale G H (U.total y)

theorem readyRange [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    (I : Finset (Fin n)) (v : ValidPrice G L D H M) (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ∀ (U : OutputSlot S A β) (a d : ℝ), 0 < a → U.total d < ε →
      U.Ready G I D H a d := by
  obtain ⟨ε,ep,h⟩ := mixtureLineData S I v.lp v.dp v.support v.smooth v.ray v.bound kp v.near
  have e := eventually_all.mpr fun i => (S i).smallScale (G := G) (H := H)
    (v.near.mono fun _ hx p => (hx p).2.1)
  obtain ⟨η,j,w⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  refine ⟨min ε η,lt_min ep j,?_⟩
  intro X x z p l
  refine ⟨h X.x X.b X.k X.w X.xk X.xp X.bp X.wp X.wm x z p (l.trans_le (min_le_left _ _)),?_⟩
  intro y hy
  have t : X.total y ≤ X.total z := add_le_add le_rfl hy.2
  exact w (show X.total y ∈ Ioo 0 η from
    ⟨X.totalPos (p.trans_le hy.1), t.trans_lt (l.trans_le (min_le_right _ _))⟩)

end OutputSlot
end SpatialBarrier.Frame

end

/-! ### DiagonalLoss -/

section

open Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {W t L D H M : ℝ}

noncomputable def diagonalLoss (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (k : Fin n) :=
  -(fderiv ℝ (fderiv ℝ G) x (Pi.single k 1) (Pi.single k 1))

theorem diagonalNonneg (s : SupportsCone G) (p : x ∈ positiveCone (Fin n))
    (c : ContDiffAt ℝ ∞ G x) (k : Fin n) : 0 ≤ diagonalLoss G x k := by
  let e : Fin n → ℝ := Pi.single k 1
  have q (i) : 0 ≤ e i := by simp [e,Pi.single_apply]; split <;> norm_num
  apply neg_nonneg.mpr
  apply le_of_tendsto_of_tendsto (alongSlope c e e).tendsto_slope_zero_right tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with r rp
  change 0 < r at rp
  have m : x+r • e ∈ positiveCone (Fin n) :=
    fun i => add_pos_of_pos_of_nonneg (p i) (mul_nonneg rp.le (q i))
  have l := s x p _ m
  have u := s _ m x p
  rw [add_sub_cancel_left,map_smul,smul_eq_mul] at l
  rw [show x-(x+r • e) = -(r • e) by abel,map_neg,map_smul,smul_eq_mul] at u
  rw [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_eq_div,div_le_iff₀ rp]
  exact le_of_mul_le_mul_left (by linarith only [l,u]) rp

theorem ValidPrice.curvature (g : ValidPrice G L D H M) (p : x ∈ positiveCone (Fin n))
    (wp : 0 ≤ W) (b : W*t ≤ 1) (k : Fin n) :
    0 ≤ W*diagonalLoss G x k ∧ W*diagonalLoss G x k*t*x k ≤ D := by
  have h := diagonalNonneg g.support p (g.smooth x p) k
  have z := (g.ray.2 x p).2.2 k k
  rw [mul_self_sqrt (p k).le] at z
  have d : x k*diagonalLoss G x k ≤ D := by
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (p k).le).trans z
  refine ⟨mul_nonneg wp h,?_⟩
  linarith only [d,mul_le_mul_of_nonneg_right b (mul_nonneg (p k).le h)]

namespace ScaleData
variable {ι : Type*} [Fintype ι] (S : ScaleData n ι)
  {a B R d : ℝ} {s : Finset ι} {k : Fin n}

noncomputable def frozenMove (s : Finset ι) (a : ℝ) (m : ι → ℕ)
    (x r : ℝ) (v : ι → ℝ) :=
  S.yCoeff s a m*x + S.remainderMove s a m r v + countPair s m (S.largeMove a v)

noncomputable def frozenLoss (G : (Fin n → ℝ) → ℝ) (W a : ℝ) (k : Fin n) (m : ι → ℕ) :=
  W*diagonalLoss G (S.cloud a S.x S.b m) k

structure Motion (S : ScaleData n ι) (s : Finset ι) (k : Fin n) (t B x r : ℝ) (v : ι → ℝ) : Prop where
  member : x^2 ≤ B*S.x k
  residual : r^2 ≤ B*t*S.x k
  donor : ∀ i ∈ s, (v i)^2 ≤ B*S.b i

theorem rowOfPrice (g : ValidPrice G L D H M) (wp : 0 ≤ W) (b : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1) (lo : t ≤ a) (hi : a ≤ 2*t)
    (bp : 0 ≤ B) (slot : ∀ i ∈ s, S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (l : S.Motion s k t B x r v)
    (u : S.Motion s k t B (d*x) z (fun j => d' j*v j))
    (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i ∈ s, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R) (m : ι → ℕ) :
    0 ≤ S.rowCost s B D ∧
    FrozenRow s m t (S.rowCost s B D) R (S.frozenLoss G W a k m)
      (S.yCoeff s a m*x) (S.yCoeff s a m*(d*x))
      (S.remainderMove s a m r v) (S.remainderMove s a m z (fun i => d' i*v i))
      (S.largeMove a v) (S.largeMove a (fun i => d' i*v i)) := by
  have f := g.curvature (S.cloudPos (tp.trans_le lo) S.pos S.bp m).2 wp b k
  have j := S.rowTerms s k slot tp tu lo hi f.1 bp g.dp m v x r f.2 l.donor l.member l.residual
  have y := S.rowTerms s k slot tp tu lo hi f.1 bp g.dp m _ _ _ f.2 u.donor u.member u.residual
  exact ⟨j.1,f.1,⟨d,e.1,e.2.1,e.2.2,by ring⟩,
    fun i p => ⟨d' i,(w i p).1,(w i p).2.1,(w i p).2.2,S.largeMoveRate _ _ _ _⟩,
    ⟨j.2.2.1,y.2.2.1⟩,⟨j.2.1,y.2.1⟩,fun i p q => ⟨j.2.2.2 i p q,y.2.2.2 i p q⟩⟩

end ScaleData
end SpatialBarrier.Frame

end

/-! ### PrincipalAverage -/

section

open MeasureTheory Real
open scoped NNReal
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {s : Finset ι} {k : Fin n} {a t W B R d L D H M : ℝ}

noncomputable def rowLoad (s : Finset ι) := 2*∑ i ∈ s, S.w i*S.P i

omit [Fintype ι] in
theorem rowRate (s : Finset ι) (p : 0 < a) (h : a ≤ 2*t) :
    ((∑ i ∈ s, S.r a i : ℝ≥0) : ℝ) ≤ S.rowLoad s*t := by
  have e (i) : (S.r a i : ℝ) = S.w i*S.P i*a :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (S.wp i) (S.pp i).le) p.le)
  simp only [NNReal.coe_sum,e,← Finset.sum_mul,rowLoad]
  linarith only [mul_le_mul_of_nonneg_left h
    (Finset.sum_nonneg (s := s) (fun i _ => mul_nonneg (S.wp i) (S.pp i).le))]

noncomputable def principal (G : (Fin n → ℝ) → ℝ) (W a : ℝ) (s : Finset ι) (k : Fin n)
    (x r z d : ℝ) (v d' : ι → ℝ) (m : ι → ℕ) :=
  S.frozenLoss G W a k m * S.frozenMove s a m x r v *
    S.frozenMove s a m (d*x) z (fun i => d' i*v i)

noncomputable def principalCost (s : Finset ι) (R B D : ℝ) :=
  16*R*(4*S.rowCost s B D)*(1+S.rowLoad s+(9/2)*(S.rowLoad s)^2)

theorem principalAverage (g : ValidPrice G L D H M) (wp : 0 ≤ W) (b : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1) (lo : t ≤ a) (hi : a ≤ 2*t)
    (bp : 0 ≤ B) (slot : ∀ i ∈ s, S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (l : S.Motion s k t B x r v)
    (u : S.Motion s k t B (d*x) z (fun j => d' j*v j))
    (rp : 1 ≤ R) (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i ∈ s, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R) :
    Integrable (S.principal G W a s k x r z d v d') (countsLaw (S.r a)) ∧
      -S.principalCost s R B D ≤
        ∫ m, S.principal G W a s k x r z d v d' m ∂countsLaw (S.r a) := by
  have f := S.rowOfPrice g wp b tp tu lo hi bp slot x r z v d' l u e w
  exact frozenAverage (S.r a) s (S.rowLoad s) tp tu (f 0).1 rp
    (S.rowRate s (tp.trans_le lo) hi)
    (S.frozenLoss G W a k) (fun m => S.yCoeff s a m*x)
    (fun m => S.yCoeff s a m*(d*x)) (fun m => S.remainderMove s a m r v)
    (fun m => S.remainderMove s a m z (fun i => d' i*v i))
    (fun _ => S.largeMove a v) (fun _ => S.largeMove a (fun i => d' i*v i))
    (fun m => (f m).2)

end SpatialBarrier.Frame.ScaleData

end

/-! ### PieceAffine -/

section

open Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} {S : ScaleData n ι} {a : ℝ}

noncomputable def piece (S : ScaleData n ι) (a : ℝ) (i : ι) (c : ℕ) (x b : ℝ) :=
  basePart (S.B i) b (S.K i) x (S.w i) a + c*jumpSize (S.B i) b (S.K i) x (S.P i) a

theorem OffWall.pieceAffine (h : S.OffWall a) (i : ι) :
    ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 0, ∀ m : ι → ℕ,
      S.piece a i (m i) (S.x (S.slot i)+z.1) (S.b i+z.2 i) =
        S.piece a i (m i) (S.x (S.slot i)) (S.b i) +
          (S.yMove a m i*z.1 + S.smallMove a z.2 i + m i*S.largeMove a z.2 i) := by
  let y := S.x (S.slot i)
  have u : Continuous (fun z : ℝ × (ι → ℝ) => S.b i+z.2 i) := by fun_prop
  have r : Continuous (fun z : ℝ × (ι → ℝ) => fullCap (S.B i) (S.b i+z.2 i) a) := by
    unfold fullCap
    fun_prop
  have w : Continuous (fun z : ℝ × (ι → ℝ) => S.K i*(y+z.1)*a) := by fun_prop
  have ap := h.ap
  have pp := S.pp i
  rcases (h.upper i).lt_or_gt with l|l
  · have hp := u.continuousAt.eventually (gt_mem_nhds
      (show S.b i+(0 : ℝ × (ι → ℝ)).2 i < S.B i*a^2 by simpa using! l))
    have t := h.lower i
    rw [fullCap,min_eq_left l.le] at t
    rcases t.lt_or_gt with b|b
    · have e := (u.continuousAt (x := 0)).eventually_lt w.continuousAt (by simpa [y] using! b)
      filter_upwards [hp,e] with z j k m
      unfold y at k
      simp only [piece,basePart,jumpSize,shortCap,fullCap,yMove,smallMove,largeMove,
        min_eq_left (le_of_lt j),min_eq_left l.le,min_eq_left (le_of_lt k),min_eq_left b.le,
        ite_eq_right b.not_gt,ite_eq_left (And.intro l b.le),ite_eq_right (show ¬ (S.b i < S.B i*a^2 ∧ S.K i*S.x (S.slot i)*a < S.b i) from fun a => b.not_gt a.2)]
      ring
    have e := (w.continuousAt (x := 0)).eventually_lt u.continuousAt (by simpa [y] using! b)
    filter_upwards [hp,e] with z j k m
    unfold y at k
    simp only [piece,basePart,jumpSize,shortCap,fullCap,yMove,smallMove,largeMove,
      min_eq_left (le_of_lt j),min_eq_left l.le,min_eq_right (le_of_lt k),min_eq_right b.le,
      b,l,b.not_ge,true_and,ite_true,ite_false]
    field_simp
    ring
  have hp := u.continuousAt.eventually (lt_mem_nhds
    (show S.B i*a^2 < S.b i+(0 : ℝ × (ι → ℝ)).2 i by simpa using! l))
  have t := h.lower i
  rcases t.lt_or_gt with b|b
  · have e := (r.continuousAt (x := 0)).eventually_lt w.continuousAt (by simpa [y] using! b)
    filter_upwards [hp,e] with z j k m
    unfold y at k
    simp only [piece,basePart,jumpSize,shortCap,yMove,smallMove,largeMove,
      min_eq_left (le_of_lt k),min_eq_left b.le,ite_eq_right b.not_gt,l.not_gt,false_and,ite_false]
    rw [fullCap,fullCap,min_eq_right (le_of_lt j),min_eq_right l.le]
    ring
  have e := (w.continuousAt (x := 0)).eventually_lt r.continuousAt (by simpa [y] using! b)
  filter_upwards [hp,e] with z j k m
  unfold y at k
  simp only [piece,basePart,jumpSize,shortCap,yMove,smallMove,largeMove,
    min_eq_right (le_of_lt k),min_eq_right b.le,ite_eq_left b,l.not_gt,false_and,ite_false]
  rw [fullCap,fullCap,min_eq_right (le_of_lt j),min_eq_right l.le]
  field_simp
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### FrozenAffine -/

section

open Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} {S : ScaleData n ι} {a : ℝ} [Fintype ι] [DecidableEq ι]

theorem OffWall.cloudAffine (h : S.OffWall a) (s : Finset ι) (k : Fin n)
    (hs : ∀ i, i ∈ s ↔ S.slot i = k) :
    ∀ᶠ z : ℝ × (ι → ℝ) in 𝓝 0, ∀ m,
      S.cloud a (stepPoint S.x k z.1) (fun i => if i ∈ s then S.b i+z.2 i else S.b i) m =
        stepPoint (S.cloud a S.x S.b m) k (S.frozenMove s a m z.1 0 z.2) := by
  filter_upwards [eventually_all.mpr fun i => h.pieceAffine i] with z hz m
  let d := fun i => S.yMove a m i*z.1 + S.smallMove a z.2 i + m i*S.largeMove a z.2 i
  have e : S.frozenMove s a m z.1 0 z.2 = z.1 + ∑ i ∈ s, d i := by
    simp only [frozenMove,yCoeff,remainderMove,countPair,d,Finset.sum_add_distrib,
      add_mul,Finset.sum_mul,mul_zero]
    ring
  let u := fun i => (Pi.single (S.slot i) 1 : Fin n → ℝ)
  let b := fun i => if i ∈ s then S.b i+z.2 i else S.b i
  let q := fun (x : Fin n → ℝ) (c : ι → ℝ) i => S.piece a i (m i) (x (S.slot i)) (c i) • u i
  let v := (Pi.single k 1 : Fin n → ℝ)
  have l (i : ι) : q (stepPoint S.x k z.1) b i =
      q S.x S.b i + (if i ∈ s then d i • v else 0) := by
    by_cases j : i ∈ s
    · have t : stepPoint S.x k z.1 (S.slot i) = S.x (S.slot i)+z.1 := by
        simp [stepPoint,(hs i).mp j]
      unfold q
      rw [t,show b i = S.b i+z.2 i by simp [b,j],hz i m,add_smul,ite_eq_left j]
      simp only [d,u,v,(hs i).mp j]
    simp [q,b,j,stepPoint,Pi.single_eq_of_ne (mt (hs i).mpr j)]
  change S.x + z.1 • v + (∑ i, q (stepPoint S.x k z.1) b i) =
    S.x + (∑ i, q S.x S.b i) + S.frozenMove s a m z.1 0 z.2 • v
  simp_rw [l]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,e,add_smul,Finset.sum_smul]
  abel

end SpatialBarrier.Frame.ScaleData

end

/-! ### FrozenLinear -/

section

open MeasureTheory Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι) {a : ℝ} [Fintype ι]

theorem frozenInt (s : Finset ι) (x r : ℝ) (v : ι → ℝ) :
    Integrable (fun m => S.frozenMove s a m x r v) (countsLaw (S.r a)) := by
  have j (i : ι) : Integrable (fun m => S.yMove a m i) (countsLaw (S.r a)) := by
    unfold yMove
    split
    · exact (integrable_const _).sub ((countInt (S.r a) i).mul_const _)
    exact integrable_const _
  have l : Integrable (S.yCoeff s a) (countsLaw (S.r a)) :=
    (integrable_const _).add (integrable_finsetSum s fun i _ => j i)
  exact ((l.mul_const x).add ((l.mul_const r).add (integrable_const _))).add
    (integrable_finsetSum s fun i _ => (countInt (S.r a) i).mul_const (S.largeMove a v i))

omit [Fintype ι] in
theorem frozenLinear (s : Finset ι) (m : ι → ℕ) (x r y z u t : ℝ) (v w : ι → ℝ) :
    S.frozenMove s a m (u*(x+r)+t*(y+z)) 0 (fun i => u*v i+t*w i) =
      u*S.frozenMove s a m x r v+t*S.frozenMove s a m y z w := by
  have j (i : ι) : S.smallMove a (fun i => u*v i+t*w i) i =
      u*S.smallMove a v i+t*S.smallMove a w i := by
    unfold smallMove
    split <;> ring
  have l (i : ι) : (m i : ℝ)*S.largeMove a (fun i => u*v i+t*w i) i =
      u*((m i : ℝ)*S.largeMove a v i)+t*((m i : ℝ)*S.largeMove a w i) := by
    unfold largeMove
    split <;> ring
  simp only [frozenMove,remainderMove,countPair,j,l,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### FrozenLine -/

section

open Filter Topology Real
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {L D H M u v δ : ℝ}

theorem ValidPrice.lineBounds (g : ValidPrice G L D H M) (k : Fin n)
    (p : x ∈ positiveCone (Fin n)) (dp : 0 < δ)
    (l : stepPoint x k (-δ*u) ∈ positiveCone (Fin n))
    (r : stepPoint x k (δ*u) ∈ positiveCone (Fin n)) :
    |partialPrice (fderiv ℝ G x) k*u| ≤ M/δ ∧
    |diagonalLoss G x k*u| ≤ D/δ := by
  have f := g.support x p _ l
  have j := g.support x p _ r
  have b := (g.bound (stepPoint x k (-δ*u))).1
  have c := (g.bound (stepPoint x k (δ*u))).1
  simp only [stepPoint,add_sub_cancel_left,map_smul,smul_eq_mul] at f j b c
  have a := l k
  have d := r k
  rw [stepDiag] at a d
  have z := (g.ray.2 x p).2.2 k k
  rw [mul_self_sqrt (p k).le] at z
  constructor
  · rw [le_div_iff₀ dp,← abs_of_pos dp,← abs_mul,abs_le]
    unfold partialPrice
    constructor <;> linarith only [b,c,f,j,(g.bound x).2]
  rw [le_div_iff₀ dp,abs_mul,diagonalLoss,abs_neg,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ((mul_comm _ (x k)).le.trans z)
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]; linarith
  rw [abs_of_nonpos h]; linarith

theorem ValidPrice.lineSlopes (g : ValidPrice G L D H M) (x : Fin n → ℝ) (k : Fin n)
    (q : ℝ → ℝ) (l : HasDerivAt q u v)
    (p : stepPoint x k (q v) ∈ positiveCone (Fin n)) :
    HasDerivAt (fun t => G (stepPoint x k (q t)))
      (partialPrice (fderiv ℝ G (stepPoint x k (q v))) k*u) v ∧
    HasDerivAt (fun t => partialPrice (fderiv ℝ G (stepPoint x k (q t))) k)
      (-diagonalLoss G (stepPoint x k (q v)) k*u) v := by
  let e : Fin n → ℝ := Pi.single k 1
  have a := g.smooth _ p
  have b : ContDiffAt ℝ 1 (fderiv ℝ G) (stepPoint x k (q v)) := a.fderiv_right (by decide)
  have c : HasDerivAt (fun t => stepPoint x k (q t)) (u • e) v :=
    (l.smul_const e).const_add x
  have f := (a.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v c
  have j := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt v
    ((b.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt v c)
  constructor
  · simpa [partialPrice,e,mul_comm,Function.comp_def] using! f
  simpa [partialPrice,e,diagonalLoss,mul_comm,Function.comp_def] using! j

end SpatialBarrier.Frame

end

/-! ### FrozenFirst -/

section

open Filter Topology Real MeasureTheory Set
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : (Fin n → ℝ) → ℝ} {L D H M δ : ℝ}

theorem ValidPrice.expectedSlope (g : ValidPrice G L D H M) (r : ι → ℝ≥0)
    (k : Fin n) (X : (ι → ℕ) → Fin n → ℝ) (A : (ι → ℕ) → ℝ)
    (dp : 0 < δ)
    (p : ∀ t : ℝ, |t| < 2*δ → ∀ m, stepPoint (X m) k (t*A m) ∈ positiveCone (Fin n)) :
    Integrable (fun m => partialPrice (fderiv ℝ G (X m)) k*A m) (countsLaw r) ∧
    HasDerivAt (fun t => ∫ m, G (stepPoint (X m) k (t*A m)) ∂countsLaw r)
      (∫ m, partialPrice (fderiv ℝ G (X m)) k*A m ∂countsLaw r) 0 := by
  let Y := fun (t : ℝ) m => stepPoint (X m) k (t*A m)
  let F := fun t m => G (Y t m)
  let f := fun t m => partialPrice (fderiv ℝ G (Y t m)) k*A m
  have meas (w : (ι → ℕ) → ℝ) : AEStronglyMeasurable w (countsLaw r) :=
    (measurable_of_countable w).aestronglyMeasurable
  have pos (t : ℝ) (h : t ∈ Ioo (-δ) δ) (m) : Y t m ∈ positiveCone (Fin n) :=
    p t (abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩) m
  have dom (m) (t : ℝ) (h : t ∈ Ioo (-δ) δ) : ‖f t m‖ ≤ M/δ := by
    have e (s : ℝ) (hs : |s| ≤ δ) : stepPoint (Y t m) k (s*A m) ∈ positiveCone (Fin n) := by
      have j := p (t+s) ((abs_add_le _ _).trans_lt (by linarith [abs_lt.mpr h])) m
      simpa only [Y,stepPoint,add_mul,add_smul,add_assoc] using! j
    rw [norm_eq_abs]
    exact (g.lineBounds k (pos t h m) dp (e (-δ) (by simp [abs_of_pos dp])) (e δ (by simp [abs_of_pos dp]))).1
  have diff (m) (t : ℝ) (h : t ∈ Ioo (-δ) δ) :
      HasDerivAt (fun z => F z m) (f t m) t :=
    (g.lineSlopes _ k (fun z => z*A m) (by simpa using! (hasDerivAt_id' t).mul_const (A m))
      (pos t h m)).1
  have hi : Integrable (F 0) (countsLaw r) :=
    countBounded (fun m => (abs_of_nonneg (g.bound (Y 0 m)).1).le.trans (g.bound _).2)
  have l := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := f)
    (Ioo_mem_nhds (neg_lt_zero.mpr dp) dp) (Eventually.of_forall fun _ => meas _)
    hi (meas _) (Eventually.of_forall dom) (integrable_const _) (Eventually.of_forall diff)
  simpa only [F,f,Y,zero_mul,stepPoint,zero_smul,add_zero] using! l

end SpatialBarrier.Frame

end

/-! ### FrozenSecond -/

section

open Filter Topology Real MeasureTheory Set
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : (Fin n → ℝ) → ℝ} {L D H M δ : ℝ}

theorem ValidPrice.expectedMixed (g : ValidPrice G L D H M) (r : ι → ℝ≥0)
    (k : Fin n) (X : (ι → ℕ) → Fin n → ℝ) (A B : (ι → ℕ) → ℝ)
    (dp : 0 < δ) (bi : Integrable B (countsLaw r))
    (p : ∀ s : ℝ, |s| < δ → ∀ t : ℝ, |t| < 2*δ → ∀ m,
      stepPoint (stepPoint (X m) k (s*B m)) k (t*A m) ∈ positiveCone (Fin n)) :
    HasDerivAt (fun s => deriv (fun t => ∫ m,
      G (stepPoint (stepPoint (X m) k (s*B m)) k (t*A m)) ∂countsLaw r) 0)
      (∫ m, -diagonalLoss G (X m) k*A m*B m ∂countsLaw r) 0 := by
  let Y := fun (s : ℝ) m => stepPoint (X m) k (s*B m)
  let F := fun s m => partialPrice (fderiv ℝ G (Y s m)) k*A m
  let f := fun s m => -diagonalLoss G (Y s m) k*A m*B m
  have meas (w : (ι → ℕ) → ℝ) : AEStronglyMeasurable w (countsLaw r) :=
    (measurable_of_countable w).aestronglyMeasurable
  have pos (s : ℝ) (h : s ∈ Ioo (-δ) δ) (m) : Y s m ∈ positiveCone (Fin n) := by
    simpa [Y,stepPoint] using! p s (abs_lt.mpr h) 0 (by simp; linarith) m
  have dom (m) (s : ℝ) (h : s ∈ Ioo (-δ) δ) : ‖f s m‖ ≤ D/δ*|B m| := by
    have j := p s (abs_lt.mpr h)
    have l := (g.lineBounds (u := A m) k (pos s h m) dp
      (j (-δ) (by rw [abs_neg,abs_of_pos dp];linarith) m)
      (j δ (by rw [abs_of_pos dp];linarith) m)).2
    unfold f
    rw [norm_eq_abs,abs_mul,neg_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right l (abs_nonneg _)
  have diff (m) (s : ℝ) (h : s ∈ Ioo (-δ) δ) :
      HasDerivAt (fun z => F z m) (f s m) s := by
    have l := (g.lineSlopes (X m) k (fun z => z*B m) (u := B m)
      (by simpa using! (hasDerivAt_id' s).mul_const (B m)) (pos s h m)).2.mul_const (A m)
    rw [mul_right_comm] at l
    exact l
  have hi : Integrable (F 0) (countsLaw r) :=
    (g.expectedSlope r k (Y 0) A dp (p 0 (by simpa using! dp))).1
  have nh := Ioo_mem_nhds (neg_lt_zero.mpr dp) dp
  have l := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := f)
    nh (Eventually.of_forall fun _ => meas _) hi (meas _) (Eventually.of_forall dom)
    (bi.abs.const_mul (D/δ)) (Eventually.of_forall diff)).2
  have e : f 0 = fun m => -diagonalLoss G (X m) k*A m*B m := by
    funext m
    simp [f,Y,stepPoint]
  rw [e] at l
  apply l.congr_of_eventuallyEq
  filter_upwards [nh] with s hs
  exact (g.expectedSlope r k (Y s) A dp (p s (abs_lt.mpr hs))).2.deriv

end SpatialBarrier.Frame

end

/-! ### FrozenTube -/

section

open Filter Topology Real MeasureTheory Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ScaleData n ι} {a : ℝ}

noncomputable def rowPlane (S : ScaleData n ι) (a : ℝ) (s : Finset ι) (k : Fin n)
    (x r y z : ℝ) (v w : ι → ℝ) (u t : ℝ) :=
  S.cloud a (stepPoint S.x k (u*(x+r)+t*(y+z)))
    (fun i => if i ∈ s then S.b i+(u*v i+t*w i) else S.b i)

theorem OffWall.rowTube (h : S.OffWall a) (s : Finset ι) (k : Fin n)
    (hs : ∀ i, i ∈ s ↔ S.slot i = k) (x r y z : ℝ) (v w : ι → ℝ)
    (b : ∀ i ∈ s, S.b i = 0 → v i = 0 ∧ w i = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| < δ → ∀ t : ℝ, |t| < 2*δ → ∀ m,
      S.rowPlane a s k x r y z v w u t m ∈ positiveCone (Fin n) ∧
      S.rowPlane a s k x r y z v w u t m =
        stepPoint (stepPoint (S.cloud a S.x S.b m) k (u*S.frozenMove s a m x r v))
          k (t*S.frozenMove s a m y z w) := by
  let q := fun p : ℝ × ℝ => (p.1*(x+r)+p.2*(y+z),fun i => p.1*v i+p.2*w i)
  have c : Continuous q := by unfold q; fun_prop
  have e : Tendsto q (𝓝 0) (𝓝 0) := by
    simpa [q] using! (c.tendsto (0 : ℝ × ℝ))
  have j : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), stepPoint S.x k (q p).1 ∈ positiveCone (Fin n) := by
    change ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ i, 0 < stepPoint S.x k (q p).1 i
    refine eventually_all.mpr fun i => ?_
    have l : Continuous (fun p => stepPoint S.x k (q p).1 i) := by
      unfold stepPoint
      fun_prop
    exact (l.continuousAt (x := 0)).eventually (lt_mem_nhds (show 0 < stepPoint S.x k (q 0).1 i by simpa [stepPoint,q] using! S.pos i))
  have g : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ i, 0 ≤ if i ∈ s then S.b i+(q p).2 i else S.b i := by
    refine eventually_all.mpr fun i => ?_
    by_cases d : i ∈ s
    · simp only [ite_eq_left d]
      rcases (S.bp i).eq_or_lt with f|f
      · exact Eventually.of_forall fun p => by simp [q,(b i d f.symm).1,(b i d f.symm).2,← f]
      have l : Continuous (fun p => S.b i+(q p).2 i) := by fun_prop
      exact ((l.continuousAt (x := 0)).eventually
        (lt_mem_nhds (show 0 < S.b i+(q 0).2 i by simpa [q] using! f))).mono fun _ a => a.le
    exact Eventually.of_forall fun _ => by simpa [d] using! S.bp i
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp
    ((j.and g).and (e.eventually (h.cloudAffine s k hs)))
  refine ⟨ε/2,by positivity,fun u hu t ht m => ?_⟩
  have f := sub (show (u,t) ∈ Metric.ball (0 : ℝ × ℝ) ε by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,norm_eq_abs,norm_eq_abs]
    exact max_lt (by dsimp;linarith) (by dsimp;linarith))
  refine ⟨(S.cloudPos h.ap f.1.1 f.1.2 m).2,?_⟩
  refine (f.2 m).trans ?_
  dsimp only [q]
  rw [S.frozenLinear,stepPoint,stepPoint,stepPoint,add_smul,add_assoc]

end SpatialBarrier.Frame.ScaleData

end

/-! ### FrozenHessian -/

section

open MeasureTheory Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {s : Finset ι} {k : Fin n} {a t W B R d L D H M : ℝ}

noncomputable def planeSlope (G : (Fin n → ℝ) → ℝ) (a : ℝ) (s : Finset ι) (k : Fin n)
    (x r y z : ℝ) (v w : ι → ℝ) (p : ℝ) :=
  deriv (fun q => ∫ m, G (S.rowPlane a s k x r y z v w p q m) ∂countsLaw (S.r a)) 0

theorem frozenHessian (off : S.OffWall a) (g : ValidPrice G L D H M) (wp : 0 ≤ W) (b : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1) (lo : t ≤ a) (hi : a ≤ 2*t)
    (bp : 0 ≤ B) (slot : ∀ i, i ∈ s ↔ S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (l : S.Motion s k t B x r v)
    (u : S.Motion s k t B (d*x) z (fun j => d' j*v j))
    (rp : 1 ≤ R) (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i ∈ s, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R) :
    DifferentiableAt ℝ (S.planeSlope G a s k x r (d*x) z v (fun i => d' i*v i)) 0 ∧
    -S.principalCost s R B D ≤ -W*deriv (S.planeSlope G a s k x r (d*x) z v
      (fun i => d' i*v i)) 0 := by
  let V := fun i => d' i*v i
  let A := fun m => S.frozenMove s a m (d*x) z V
  let C := fun m => S.frozenMove s a m x r v
  have zero (i) (j : i ∈ s) (f : S.b i = 0) : v i = 0 ∧ V i = 0 := by
    have h := l.donor i j
    rw [f,mul_zero] at h
    have e : v i = 0 := by nlinarith
    exact ⟨e,by simp [V,e]⟩
  obtain ⟨δ,dp,h⟩ := off.rowTube s k slot x r (d*x) z v V zero
  have j := g.expectedMixed (S.r a) k (S.cloud a S.x S.b) A C dp (S.frozenInt s x r v)
    (fun p hp q hq m => (h p hp q hq m).2 ▸ (h p hp q hq m).1)
  have f : HasDerivAt (S.planeSlope G a s k x r (d*x) z v V)
      (∫ m, -diagonalLoss G (S.cloud a S.x S.b m) k*A m*C m ∂countsLaw (S.r a)) 0 := by
    apply j.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr dp) dp] with p hp
    unfold planeSlope
    apply Filter.EventuallyEq.deriv_eq
    have qd : 0 < 2*δ := by positivity
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr qd) qd] with q hq
    exact integral_congr_ae (Eventually.of_forall fun m =>
      congrArg G (h p (abs_lt.mpr hp) q (abs_lt.mpr hq) m).2)
  refine ⟨f.differentiableAt,?_⟩
  change _ ≤ -W*deriv (S.planeSlope G a s k x r (d*x) z v V) 0
  rw [f.deriv,← integral_const_mul]
  refine (S.principalAverage g wp b tp tu lo hi bp (fun i j => (slot i).mp j)
    x r z v d' l u rp e w).2.trans_eq ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun m => ?_
  unfold principal frozenLoss A C V
  ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### RowPrice -/

section

open Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D H M : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

noncomputable def rowPrice (G : (Fin n → ℝ) → ℝ) (a : ℝ) (x : Fin n → ℝ) (b : ι → ℝ)
    (k : Fin n) (y : ℝ) (v : ι → ℝ) :=
  y*S.ownSlope G a x b k + ∑ i, v i*S.donorSlope G a x b i

theorem rowPricesContinuous (g : ValidPrice G L D H M) (p : 0 < a)
    (q : X t ∈ positiveCone (Fin n)) (u : ∀ᶠ r in 𝓝 t, ∀ i, 0 ≤ b r i)
    (cx : ContinuousAt X t) (cb : ContinuousAt b t) (k : Fin n) :
    ContinuousAt (fun r => S.ownSlope G a (X r) (b r) k) t ∧
    ∀ i, ContinuousAt (fun r => S.movedPrice G a (X r) (b r) i) t := by
  have pc := S.priceContinuous p q u cx cb g.ray g.smooth
  refine ⟨?_,fun i => pc (S.slot i) (fun m => m + Pi.single i 1)⟩
  unfold ownSlope
  apply ContinuousAt.add (pc k id)
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => ?_
  exact continuousAt_const.mul (continuousAt_const.mul
    ((pc (S.slot i) id).sub (pc (S.slot i) (fun m => m + Pi.single i 1))))

theorem rowDerivative (g : ValidPrice G L D H M) (p : 0 < a)
    (k : Fin n) (y : ℝ) (v : ι → ℝ)
    (q : ∀ᶠ r in 𝓝 t, X r ∈ positiveCone (Fin n))
    (u : ∀ᶠ r in 𝓝 t, ∀ i, 0 ≤ b r i)
    (cx : ContinuousAt X t) (cb : ContinuousAt b t)
    (off : ∀ i, b t i ≠ S.B i*a^2)
    (xx : ∀ r z, X r-X z = ((r-z)*y) • Pi.single k 1)
    (bb : ∀ r z i, b r i-b z i = (r-z)*v i) :
    HasDerivAt (fun r => S.valueAt G a (X r) (b r)) (S.rowPrice G a (X t) (b t) k y v) t := by
  have j := S.rowPricesContinuous g p q.self_of_nhds u cx cb k
  have l : ContinuousAt (fun r => S.rowPrice G a (X r) (b r) k y v) t := by
    apply ContinuousAt.add (continuousAt_const.mul j.1)
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => ContinuousAt.mul continuousAt_const ?_
    have d : ContinuousAt (fun r => b r i) t := (continuous_apply i).continuousAt.comp cb
    unfold donorSlope
    rcases (off i).lt_or_gt with e|e
    · apply ((show ContinuousAt (fun _ : ℝ => S.w i) t from continuousAt_const).mul (j.2 i)).congr
      filter_upwards [d.eventually (gt_mem_nhds e)] with r hr
      rw [ite_eq_left (le_of_lt hr)]
      rfl
    apply (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) t from continuousAt_const).congr
    filter_upwards [d.eventually (lt_mem_nhds e)] with r hr
    rw [ite_eq_right (not_le_of_gt hr)]
  have bound (x) : |G x| ≤ M := (abs_of_nonneg (g.bound x).1).le.trans (g.bound x).2
  have h (r z) (r1 : X r ∈ positiveCone (Fin n)) (r2 : ∀ i, 0 ≤ b r i)
      (z1 : X z ∈ positiveCone (Fin n)) (z2 : ∀ i, 0 ≤ b z i) :
      S.valueAt G a (X r) (b r)-S.valueAt G a (X z) (b z) ≤
        (r-z)*S.rowPrice G a (X z) (b z) k y v := by
    simpa only [rowPrice,bb,mul_add,Finset.mul_sum,mul_assoc] using!
      S.cloudTangent p z1 z2 g.ray g.support bound k r1 r2 (xx r z)
  apply supportingDerivative l
  filter_upwards [q,u] with r qr ur
  exact ⟨h r t qr ur q.self_of_nhds u.self_of_nhds,h t r q.self_of_nhds u.self_of_nhds qr ur⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### PlanePrice -/

section

open Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a L D H M : ℝ}

theorem planePrice (g : ValidPrice G L D H M) (off : S.OffWall a)
    (s : Finset ι) (k : Fin n) (x r y z : ℝ) (v w : ι → ℝ)
    (out : ∀ i, i ∉ s → v i = 0 ∧ w i = 0)
    (zero : ∀ i, S.b i = 0 → v i = 0 ∧ w i = 0) :
    S.planeSlope G a s k x r y z v w =ᶠ[𝓝 0]
      fun p => S.rowPrice G a (stepPoint S.x k (p*(x+r))) (fun i => S.b i+p*v i) k (y+z) w := by
  let X := fun p q : ℝ => stepPoint S.x k (p*(x+r)+q*(y+z))
  let b := fun p q : ℝ => fun i => S.b i+(p*v i+q*w i)
  have c (p) : Continuous (X p) := by unfold X stepPoint; fun_prop
  have d (p) : Continuous (b p) := by unfold b; fun_prop
  have j : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ i, 0 < X p 0 i := by
    refine eventually_all.mpr fun i => ?_
    have u : Continuous (fun p => X p 0 i) := by unfold X stepPoint; fun_prop
    exact (u.continuousAt (x := 0)).eventually
      (lt_mem_nhds (show 0 < X 0 0 i by simpa [X,stepPoint] using! S.pos i))
  have l : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ i, b p 0 i ≠ S.B i*a^2 ∧ (0 < b p 0 i ∨ w i = 0 ∧ b p 0 i = 0) := by
    refine eventually_all.mpr fun i => ?_
    have u : Continuous (fun p => b p 0 i) := by unfold b; fun_prop
    have ne := (u.continuousAt (x := 0)).eventually_ne
      (show b 0 0 i ≠ S.B i*a^2 by simpa [b] using! off.upper i)
    rcases (S.bp i).eq_or_lt with h|h
    · exact ne.mono fun p hp => ⟨hp,Or.inr ⟨(zero i h.symm).2,by simp [b,(zero i h.symm).1,← h]⟩⟩
    exact ne.and (((u.continuousAt (x := 0)).eventually
      (lt_mem_nhds (show 0 < b 0 0 i by simpa [b] using! h))).mono fun _ t => Or.inl t)
  filter_upwards [j,l] with p jp lp
  have px : ∀ᶠ q in 𝓝 (0 : ℝ), X p q ∈ positiveCone (Fin n) := by
    change ∀ᶠ q in 𝓝 (0 : ℝ), ∀ i, 0 < X p q i
    exact eventually_all.mpr fun i => ((continuous_apply i).comp (c p)).continuousAt.eventually
      (lt_mem_nhds (jp i))
  have pb : ∀ᶠ q in 𝓝 (0 : ℝ), ∀ i, 0 ≤ b p q i := by
    refine eventually_all.mpr fun i => ?_
    rcases (lp i).2 with h|⟨e,f⟩
    · exact (((continuous_apply i).comp (d p)).continuousAt.eventually
        (lt_mem_nhds h)).mono fun _ t => t.le
    exact Eventually.of_forall fun q => by simpa [b,e] using! f.ge
  have eq (q : ℝ) : (fun i => if i ∈ s then S.b i+(p*v i+q*w i) else S.b i) = b p q := by
    funext i
    by_cases h : i ∈ s
    · simp [b,h]
    simp [b,h,(out i h).1,(out i h).2]
  have m := S.rowDerivative g off.ap k (y+z) w px pb (c p).continuousAt (d p).continuousAt
    (fun i => (lp i).1) (by
      intro u t
      simp only [X,stepPoint,add_sub_add_left_eq_sub,← sub_smul,sub_mul])
    (by intro u t i; unfold b; ring)
  simp only [planeSlope,rowPlane,eq]
  simpa only [valueAt,X,b,zero_mul,add_zero] using! m.deriv

end SpatialBarrier.Frame.ScaleData

end

/-! ### CapRise -/

section

open Set Filter Topology
namespace SpatialBarrier

variable {a b : ℝ} {f : ℝ → ℝ}

theorem finiteRise (s : Finset ℝ) (ab : a ≤ b) (c : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, x ∉ s → DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x) :
    f a ≤ f b := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have l := monotoneOn_of_deriv_nonneg (convex_Icc a b) c
      (fun x h => (d x (by simpa only [interior_Icc] using! h) (Finset.notMem_empty x)).1.differentiableWithinAt)
      (fun x h => (d x (by simpa only [interior_Icc] using! h) (Finset.notMem_empty x)).2)
    exact l (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  | @insert t s _ ih =>
    by_cases h : t ∈ Ioo a b
    · have l := ih h.1.le (c.mono (Icc_subset_Icc le_rfl h.2.le))
        (fun x hx u => d x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hx.2.ne,u]))
      exact l.trans (ih h.2.le (c.mono (Icc_subset_Icc h.1.le le_rfl))
        (fun x hx u => d x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',u])))
    apply ih ab c
    intro x hx u
    exact d x hx (by simp [u,show x ≠ t from fun e => h (e ▸ hx)])

noncomputable def capIndicator (b v c t : ℝ) :=
  if b+t*v ≤ c then (1 : ℝ) else 0

theorem capRise (b v c d : ℝ) (dp : 0 ≤ d) :
    Monotone (fun t => -(d*v)*capIndicator b v c t) := by
  intro x y h
  dsimp only [capIndicator]
  split_ifs with j k k
  · exact le_rfl
  · have u : 0 ≤ v := by
      by_contra! l
      linarith [mul_le_mul_of_nonpos_right h l.le]
    simp [mul_nonneg dp u]
  · have u : v ≤ 0 := by
      by_contra! l
      linarith [mul_le_mul_of_nonneg_right h l.le]
    simpa using! mul_nonpos_of_nonneg_of_nonpos dp u
  exact le_rfl

theorem capRemainder {b' : ℝ} (b v c : ℝ) (h : ContinuousOn f (Icc a b')) :
    ContinuousOn (fun t => capIndicator b v c t * (f t-f ((c-b)/v))) (Icc a b') := by
  by_cases j : v = 0
  · simp only [capIndicator,j,mul_zero,add_zero]
    exact continuousOn_const.mul (h.sub continuousOn_const)
  unfold capIndicator
  simp only [ite_mul,one_mul,zero_mul]
  refine ContinuousOn.if ?_ ((h.sub continuousOn_const).mono inter_subset_left) continuousOn_const
  intro t ht
  have e : b+t*v = c := frontier_le_subset_eq (show Continuous (fun t => b+t*v) by fun_prop)
    continuous_const ht.2
  rw [show (c-b)/v = t from (div_eq_iff j).mpr (by linarith),sub_self]

end SpatialBarrier

end

/-! ### CapTransport -/

section

open Set Filter Topology
namespace SpatialBarrier

variable {a b : ℝ} {ι : Type*} [Fintype ι]

theorem capTransport (s : Finset ℝ) (ab : a ≤ b) (F U : ℝ → ℝ) (B v c : ι → ℝ)
    (g : ι → ℝ → ℝ) (C : ℝ)
    (uc : ContinuousOn U (Icc a b)) (gc : ∀ i, ContinuousOn (g i) (Icc a b))
    (gp : ∀ i t, 0 ≤ g i t)
    (e : ∀ t ∈ Icc a b, F t = U t + ∑ i, -(g i t*v i)*capIndicator (B i) (v i) (c i) t)
    (off : ∀ x ∈ Ioo a b, x ∉ s → ∀ i, B i+x*v i ≠ c i)
    (d : ∀ x ∈ Ioo a b, x ∉ s → DifferentiableAt ℝ F x ∧ -C ≤ deriv F x) :
    F a-C*(b-a) ≤ F b := by
  let r := fun i => (c i-B i)/v i
  let J := fun t => ∑ i, -(g i (r i)*v i)*capIndicator (B i) (v i) (c i) t
  have m : J a ≤ J b := Finset.sum_le_sum fun i _ => capRise _ _ _ _ (gp i (r i)) ab
  let R := fun t => F t-J t+C*t
  have h : ContinuousOn R (Icc a b) := by
    have l : ContinuousOn (fun t => U t + (∑ i, -v i*(capIndicator (B i) (v i) (c i) t *
        (g i t-g i (r i)))) + C*t) (Icc a b) :=
      (uc.add (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
        (capRemainder _ _ _ (gc i)))).add (continuousOn_const.mul continuousOn_id)
    apply l.congr
    intro t ht
    dsimp only [R,J]
    rw [e t ht,add_sub_assoc,← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    ring
  have u : R a ≤ R b := by
    apply finiteRise s ab h
    intro t ht n
    have j : J =ᶠ[𝓝 t] fun _ => J t := by
      have l (i) : ∀ᶠ y in 𝓝 t, capIndicator (B i) (v i) (c i) y =
          capIndicator (B i) (v i) (c i) t := by
        have z : ContinuousAt (fun y => B i+y*v i) t := by fun_prop
        rcases (off t ht n i).lt_or_gt with p|p
        · filter_upwards [z.eventually (gt_mem_nhds p)] with y hy
          simp only [capIndicator,ite_eq_left (le_of_lt hy),ite_eq_left p.le]
        filter_upwards [z.eventually (lt_mem_nhds p)] with y hy
        simp only [capIndicator,ite_eq_right (not_le_of_gt hy),ite_eq_right p.not_ge]
      filter_upwards [eventually_all.mpr l] with y hy
      exact Finset.sum_congr rfl fun i _ => by rw [hy i]
    have dj : HasDerivAt J 0 t := (hasDerivAt_const t (J t)).congr_of_eventuallyEq j
    have k := ((d t ht n).1.hasDerivAt.sub dj).add ((hasDerivAt_id' t).const_mul C)
    exact ⟨k.differentiableAt,le_trans (by linarith [(d t ht n).2]) k.deriv.ge⟩
  unfold R at u
  linarith

end SpatialBarrier

end

/-! ### RowTransport -/

section

open Filter Topology MeasureTheory Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a l r W L D H M : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

theorem rowTransport (g : ValidPrice G L D H M) (p : 0 < a)
    (k : Fin n) (y : ℝ) (v d B : ι → ℝ) (wp : 0 ≤ W) (dp : ∀ i, 0 ≤ d i)
    (lr : l ≤ r) (s : Finset ℝ) (C : ℝ)
    (q : ∀ t ∈ Icc l r, X t ∈ positiveCone (Fin n))
    (u : ∀ t ∈ Icc l r, ∀ᶠ z in 𝓝 t, ∀ i, 0 ≤ b z i)
    (cx : Continuous X) (cb : Continuous b)
    (bb : ∀ t i, b t i = B i+t*v i)
    (off : ∀ t ∈ Ioo l r, t ∉ s → ∀ i, b t i ≠ S.B i*a^2)
    (F : ℝ → ℝ)
    (f : ∀ t, F t = -W*S.rowPrice G a (X t) (b t) k y (fun i => d i*v i))
    (h : ∀ t ∈ Ioo l r, t ∉ s → DifferentiableAt ℝ F t ∧ -C ≤ deriv F t) :
    F l-C*(r-l) ≤ F r := by
  let P := fun i t => S.movedPrice G a (X t) (b t) i
  let U := fun t => -W*(y*S.ownSlope G a (X t) (b t) k)
  let Q := fun i t => W*d i*S.w i*max (P i t) 0
  have pc (t) (ht : t ∈ Icc l r) := S.rowPricesContinuous g p (q t ht) (u t ht)
    cx.continuousAt cb.continuousAt k
  apply capTransport s lr F U B v (fun i => S.B i*a^2) Q C _ _ _ _ _ h
  · exact fun t ht => (continuousAt_const.mul
      (continuousAt_const.mul (pc t ht).1)).continuousWithinAt
  · exact fun i t ht => (continuousAt_const.mul
      (((pc t ht).2 i).max continuousAt_const)).continuousWithinAt
  · intro i t
    exact mul_nonneg (mul_nonneg (mul_nonneg wp (dp i)) (S.wp i)) (le_max_right _ _)
  · intro t ht
    rw [f,rowPrice,mul_add,Finset.mul_sum]
    apply congrArg (U t + ·)
    apply Finset.sum_congr rfl
    intro i _
    have j : 0 ≤ P i t := (S.movedRange p (q t ht) (u t ht).self_of_nhds g.ray g.support i).1
    dsimp only [Q]
    rw [max_eq_left j,capIndicator,← bb,donorSlope]
    unfold P
    split <;> ring
  · intro t ht n i
    rw [← bb]
    exact off t ht n i

end SpatialBarrier.Frame.ScaleData

end

/-! ### FrozenTransport -/

section

open Filter Topology Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {s : Finset ι} {k : Fin n} {a t W B R d L D H M : ℝ}
    {l h : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

theorem frozenTransport (g : ValidPrice G L D H M) (wp : 0 ≤ W) (wt : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1) (lo : t ≤ a) (hi : a ≤ 2*t)
    (bp : 0 ≤ B) (slot : ∀ i, i ∈ s ↔ S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (out : ∀ i, i ∉ s → v i = 0)
    (rp : 1 ≤ R) (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R)
    (lh : l ≤ h) (bad : Finset ℝ) (cx : Continuous X) (cb : Continuous b)
    (q : ∀ p ∈ Icc l h, X p ∈ positiveCone (Fin n))
    (u : ∀ p ∈ Icc l h, ∀ i, 0 ≤ b p i)
    (xx : ∀ p j, X (p+j) = stepPoint (X p) k (j*(x+r)))
    (bb : ∀ p j i, b (p+j) i = b p i+j*v i)
    (m : ∀ p, ∀ hp : p ∈ Icc l h, (S.input (X p) (b p) (q p hp) (u p hp)).Motion s k t B x r v)
    (m' : ∀ p, ∀ hp : p ∈ Icc l h, (S.input (X p) (b p) (q p hp) (u p hp)).Motion
      s k t B (d*x) z (fun i => d' i*v i))
    (off : ∀ p, ∀ hp : p ∈ Ioo l h, p ∉ bad →
      (S.input (X p) (b p) (q p (Ioo_subset_Icc_self hp)) (u p (Ioo_subset_Icc_self hp))).OffWall a) :
    -W*S.rowPrice G a (X l) (b l) k (d*x+z) (fun i => d' i*v i) - S.principalCost s R B D*(h-l) ≤
    -W*S.rowPrice G a (X h) (b h) k (d*x+z) (fun i => d' i*v i) := by
  let F := fun p => -W*S.rowPrice G a (X p) (b p) k (d*x+z) (fun i => d' i*v i)
  have zero (p) (hp : p ∈ Icc l h) (i) (j : b p i = 0) : v i = 0 := by
    by_cases f : i ∈ s
    · have y : (v i)^2 ≤ B*b p i := (m p hp).donor i f
      rw [j,mul_zero] at y
      nlinarith
    exact out i f
  have uv (p) (hp : p ∈ Icc l h) : ∀ᶠ y in 𝓝 p, ∀ i, 0 ≤ b y i := by
    refine eventually_all.mpr fun i => ?_
    rcases (u p hp i).eq_or_lt with f|f
    · exact Eventually.of_forall fun y => by
        have j := bb p (y-p) i
        rw [add_sub_cancel,zero p hp i f.symm,mul_zero,add_zero] at j
        exact (u p hp i).trans_eq j.symm
    exact (((continuous_apply i).comp cb).continuousAt.eventually
      (lt_mem_nhds f)).mono fun _ j => j.le
  apply S.rowTransport g (tp.trans_le lo) k (d*x+z) v d' (b 0) wp (fun i => (w i).1.le)
    lh bad _ q uv cx cb (fun p i => by simpa using! bb 0 p i)
    (fun p hp j => (off p hp j).upper) F (fun _ => rfl)
  intro p hp j
  have ph := Ioo_subset_Icc_self hp
  let T := S.input (X p) (b p) (q p ph) (u p ph)
  have f := T.frozenHessian (off p hp j) g wp wt tp tu lo hi bp slot x r z v d'
    (m p ph) (m' p ph) rp e (fun i _ => w i)
  have l' := T.planePrice g (off p hp j) s k x r (d*x) z v (fun i => d' i*v i)
    (fun i o => ⟨out i o,by simp [out i o]⟩)
    (fun i o => ⟨zero p ph i o,by simp [zero p ph i o]⟩)
  have eq : (fun y => F (p+y)) =ᶠ[𝓝 0] fun y =>
      -W*T.planeSlope G a s k x r (d*x) z v (fun i => d' i*v i) y := by
    filter_upwards [l'] with y hy
    unfold F
    rw [xx,show b (p+y) = fun i => b p i+y*v i from funext (bb p y),hy]
    rfl
  have dy := (f.1.hasDerivAt.const_mul (-W)).congr_of_eventuallyEq eq
  have dj := dy.comp_of_eq p ((hasDerivAt_id' p).sub_const p) (by simp)
  simp only [Function.comp_def,add_sub_cancel,mul_one] at dj
  have dm := dj
  exact ⟨dm.differentiableAt,f.2.trans_eq dm.deriv.symm⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### PathWalls -/

section

open Filter Topology MeasureTheory Set
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {a l h : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

private theorem atRoot {c v p : ℝ} (ne : c ≠ 0) (eq : c+p*v = 0) : -c/v = p := by
  have vn : v ≠ 0 := fun j => ne (by simpa [j] using! eq)
  exact (div_eq_iff vn).mpr (by linarith)

def FewWalls (a l h : ℝ) (X : ℝ → Fin n → ℝ) (b : ℝ → ι → ℝ)
    (q : ∀ t ∈ Icc l h, X t ∈ positiveCone (Fin n))
    (u : ∀ t ∈ Icc l h, ∀ i, 0 ≤ b t i) : Prop :=
  ∃ bad : Finset ℝ, ∀ t, ∀ ht : t ∈ Ioo l h, t ∉ bad →
      (S.input (X t) (b t) (q t (Ioo_subset_Icc_self ht))
        (u t (Ioo_subset_Icc_self ht))).OffWall a

theorem pathWalls (p : 0 < a) (k : Fin n) (y : ℝ) (v : ι → ℝ)
    (q : ∀ t ∈ Icc l h, X t ∈ positiveCone (Fin n))
    (u : ∀ t ∈ Icc l h, ∀ i, 0 ≤ b t i)
    (xx : ∀ t j, X (t+j) = stepPoint (X t) k (j*y))
    (bb : ∀ t j i, b (t+j) i = b t i+j*v i)
    (lh : l ≤ h) (low : ∀ i, X l (S.slot i) ≤ a)
    (start : (S.input (X l) (b l) (q l (left_mem_Icc.mpr lh))
      (u l (left_mem_Icc.mpr lh))).OffWall a) :
    S.FewWalls a l h X b q u := by
  let A := fun i => b l i-S.B i*a^2
  let B := fun i => b l i-S.K i*X l (S.slot i)*a
  let C := fun i => S.B i*a^2-S.K i*X l (S.slot i)*a
  let D := fun i => S.K i*(y*(Pi.single k 1 : Fin n → ℝ) (S.slot i))*a
  let roots := fun (c z : ι → ℝ) => Finset.univ.image (fun i => l + -(c i)/z i)
  refine ⟨roots A v ∪ roots B (fun i => v i-D i) ∪ roots C (fun i => -D i),?_⟩
  intro t ht nt
  have ex (i) : X t (S.slot i) = X l (S.slot i)+(t-l)*y*
      (Pi.single k 1 : Fin n → ℝ) (S.slot i) := by
    have e := xx l (t-l)
    rw [add_sub_cancel] at e
    rw [e]; rfl
  have eb (i) : b t i = b l i+(t-l)*v i := by simpa using! bb l (t-l) i
  have gt (i) : S.K i*X l (S.slot i)*a < S.B i*a^2 := by
    have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (low i) (S.kp i)) p.le
    linarith only [f,mul_lt_mul_of_pos_right (S.big i) (sq_pos_of_pos p)]
  have hit (c z : ι → ℝ) (i) (ne : c i ≠ 0) (eq : c i+(t-l)*z i = 0) : t ∈ roots c z :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [atRoot ne eq,add_sub_cancel]⟩
  simp only [Finset.mem_union,not_or] at nt
  refine ⟨p,?_,?_⟩
  · intro i e
    change b t i = S.B i*a^2 at e
    exact nt.1.1 (hit A v i (sub_ne_zero.mpr (start.upper i)) (by unfold A; linarith [eb i]))
  intro i e
  change min (b t i) (S.B i*a^2) = S.K i*X t (S.slot i)*a at e
  rcases le_total (b t i) (S.B i*a^2) with j|j
  · rw [min_eq_left j,ex,eb] at e
    have ne : B i ≠ 0 := by
      intro z
      have r := sub_eq_zero.mp z
      apply start.lower i
      change min (b l i) (S.B i*a^2) = S.K i*X l (S.slot i)*a
      rw [r,min_eq_left (gt i).le]
    exact nt.1.2 (hit B (fun i => v i-D i) i ne (by unfold B D; linarith))
  rw [min_eq_right j,ex] at e
  exact nt.2 (hit C (fun i => -D i) i (sub_ne_zero.mpr (gt i).ne') (by unfold C D; linarith))

end SpatialBarrier.Frame.ScaleData

end

/-! ### MeanRowPrice -/

section

open Filter Topology Set MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M : ℝ}

noncomputable def rowMean (G : (Fin n → ℝ) → ℝ) (t : ℝ) (k : Fin n) (y : ℝ) (v : ι → ℝ) :=
  y*S.ownMean G k t + ∑ i, v i*S.donorMean G i t

theorem meanRowPrice (g : ValidPrice G L D H M) (p : 0 < t) (k : Fin n) (y : ℝ) (v : ι → ℝ) :
    Integrable (fun r => S.rowPrice G (r*t) S.x S.b k y v) doubleLaw ∧
    (∫ r, S.rowPrice G (r*t) S.x S.b k y v ∂doubleLaw) = S.rowMean G t k y v := by
  have h := (windowInt doubleSupport p ((S.ownContinuous g.smooth g.ray k).mono
    (fun _ j => p.trans_le j.1)) (mem_of_mem_nhds (bandMem p))).const_mul y
  have j (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun r => v i*S.donorSlope G (r*t) S.x S.b i) doubleLaw := by
    have hi := windowInt doubleSupport p ((S.meanContinuous g.smooth g.ray (S.slot i)
      (fun m => m + Pi.single i 1)).mono (fun _ l => p.trans_le l.1)) (mem_of_mem_nhds (bandMem p))
    have ms : MeasurableSet {r : ℝ | S.b i ≤ S.B i*(r*t)^2} :=
      measurableSet_le measurable_const (by fun_prop)
    exact ((hi.const_mul (S.w i)).indicator ms).const_mul (v i)
  refine ⟨h.add (integrable_finsetSum _ j),?_⟩
  unfold rowPrice rowMean ownMean donorMean
  rw [integral_add h (integrable_finsetSum _ j),integral_const_mul,integral_finsetSum _ j]
  simp only [integral_const_mul]

end SpatialBarrier.Frame.ScaleData

end

/-! ### MeanTransport -/

section

open Filter Topology Set MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {s : Finset ι} {k : Fin n} {a t W B R d L D H M : ℝ}
    {l h : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

theorem meanTransport (g : ValidPrice G L D H M) (wp : 0 ≤ W) (wt : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1)
    (bp : 0 ≤ B) (slot : ∀ i, i ∈ s ↔ S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (out : ∀ i, i ∉ s → v i = 0)
    (rp : 1 ≤ R) (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R)
    (lh : l ≤ h) (cx : Continuous X) (cb : Continuous b)
    (q : ∀ p ∈ Icc l h, X p ∈ positiveCone (Fin n))
    (u : ∀ p ∈ Icc l h, ∀ i, 0 ≤ b p i)
    (xx : ∀ p j, X (p+j) = stepPoint (X p) k (j*(x+r)))
    (bb : ∀ p j i, b (p+j) i = b p i+j*v i)
    (m : ∀ p, ∀ hp : p ∈ Icc l h, (S.input (X p) (b p) (q p hp) (u p hp)).Motion s k t B x r v)
    (m' : ∀ p, ∀ hp : p ∈ Icc l h, (S.input (X p) (b p) (q p hp) (u p hp)).Motion
      s k t B (d*x) z (fun i => d' i*v i))

    (low : ∀ i, X l (S.slot i) ≤ t) (kp : ∀ i, 0 < S.K i) :
    -W*(S.input (X l) (b l) (q l (left_mem_Icc.mpr lh)) (u l (left_mem_Icc.mpr lh))).rowMean
        G t k (d*x+z) (fun i => d' i*v i) - S.principalCost s R B D*(h-l) ≤
    -W*(S.input (X h) (b h) (q h (right_mem_Icc.mpr lh)) (u h (right_mem_Icc.mpr lh))).rowMean
        G t k (d*x+z) (fun i => d' i*v i) := by
  let A := S.input (X l) (b l) (q l (left_mem_Icc.mpr lh)) (u l (left_mem_Icc.mpr lh))
  let Z := S.input (X h) (b h) (q h (right_mem_Icc.mpr lh)) (u h (right_mem_Icc.mpr lh))
  let V := fun i => d' i*v i
  let C := S.principalCost s R B D*(h-l)
  have i := A.meanRowPrice g tp k (d*x+z) V
  have j := Z.meanRowPrice g tp k (d*x+z) V
  have a := i.1.const_mul (-W)
  have f := j.1.const_mul (-W)
  have mon : ∀ᵐ y ∂doubleLaw,
      -W*A.rowPrice G (y*t) A.x A.b k (d*x+z) V-C ≤
      -W*Z.rowPrice G (y*t) Z.x Z.b k (d*x+z) V := by
    filter_upwards [doubleSupport,avoidWalls A.walls tp] with y hy n
    have bounds := windowScale tp hy (mem_of_mem_nhds (bandMem tp))
    have l' := bounds.1.le
    have h' := bounds.2.le
    have p := tp.trans_le l'
    have c : ∀ i, A.x (A.slot i) ≤ y*t := fun i => (low i).trans l'
    have start : A.OffWall (y*t) := away p c kp n
    obtain ⟨bad,off⟩ := S.pathWalls p k (x+r) v q u xx bb lh c start
    exact S.frozenTransport g wp wt tp tu l' h' bp slot x r z v d' out rp e w
      lh bad cx cb q u xx bb m m' off
  have o := integral_mono_ae (a.sub (integrable_const C)) f mon
  simp only [Pi.sub_apply] at o
  rw [integral_sub a (integrable_const C),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,i.2,j.2] at o
  exact o

end SpatialBarrier.Frame.ScaleData

end

/-! ### TotalRow -/

section

open Filter Topology Set MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M δ : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

theorem totalRow (g : ValidPrice G L D H M) (tp : 0 < t) (dp : 0 < δ)
    (k : Fin n) (y : ℝ) (v : ι → ℝ) (cx : Continuous X) (cb : Continuous b)
    (q : ∀ z ∈ Ioo (-2*δ) (2*δ), X z ∈ positiveCone (Fin n))
    (u : ∀ z ∈ Ioo (-2*δ) (2*δ), ∀ i, 0 ≤ b z i)
    (xx : ∀ z w, X z-X w = ((z-w)*y) • Pi.single k 1)
    (bb : ∀ z w i, b z i-b w i = (z-w)*v i)
    (p0 : X 0 ∈ positiveCone (Fin n)) (b0 : ∀ i, 0 ≤ b 0 i) :
    HasDerivAt (fun z => S.totalPrice G t (X z) (b z))
      ((S.input (X 0) (b 0) p0 b0).rowMean G t k y v) 0 := by
  let A := S.input (X 0) (b 0) p0 b0
  let F := fun z a => S.valueAt G a (X z) (b z)
  let P := fun z a => S.rowPrice G a (X z) (b z) k y v
  have h (w) : |G w| ≤ M := (abs_of_nonneg (g.bound w).1).le.trans (g.bound w).2
  have tang (a : ℝ) (ap : 0 < a) (z) (hz : z ∈ Ioo (-2*δ) (2*δ)) (w)
      (hw : w ∈ Ioo (-2*δ) (2*δ)) :
      F z a-F w a ≤ (z-w)*P w a := by
    simpa only [F,P,rowPrice,bb,mul_add,Finset.mul_sum,mul_assoc] using!
      S.cloudTangent ap (q w hw) (u w hw) g.ray g.support h k (q z hz) (u z hz) (xx z w)
  have bd (z a) : 0 ≤ F z a ∧ F z a ≤ M := by
    refine ⟨integral_nonneg fun _ => (g.bound _).1,?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using!
      (integral_mono (countBounded (r := S.r a) (A := fun m => G (S.cloud a (X z) (b z) m))
        (fun _ => h _)) (integrable_const M) (fun _ => (g.bound _).2))
  have narrow : Ioo (-δ) δ ⊆ Ioo (-2*δ) (2*δ) := Ioo_subset_Ioo (by linarith) (by linarith)
  have mean := A.meanRowPrice g tp k y v
  change HasDerivAt _ (A.rowMean G t k y v) 0
  rw [← mean.2]
  refine integralSlope (F := F) (d := P) (C := M/δ) tp (Ioo_mem_nhds (neg_lt_zero.mpr dp) dp)
    (fun z hz => S.valueContinuous tp g.ray.1 h (q z (narrow hz)) (u z (narrow hz))) ?_
    (fun a ha z hz w hw => tang a (tp.trans ha.1) z (narrow hz) w (narrow hw))
    mean.1.aestronglyMeasurable ?_
  · intro a ha z hz
    have e := tang a (tp.trans ha.1)
    have j := e (z+δ) ⟨by linarith [hz.1],by linarith [hz.2]⟩ z (narrow hz)
    have l := e (z-δ) ⟨by linarith [hz.1],by linarith [hz.2]⟩ z (narrow hz)
    rw [le_div_iff₀ dp,← abs_of_pos dp,← abs_mul,abs_le]
    constructor <;> linarith only [j,l,(bd z a).2,(bd (z+δ) a).1,(bd (z-δ) a).1]
  filter_upwards [doubleSupport,avoidWalls A.walls tp] with r hr nr
  have a := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
  have ap := tp.trans a.1
  have ne (i) : b 0 i ≠ S.B i*(r*t)^2 := by
    intro l
    apply nr
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩)
    change √(b 0 i/S.B i) = r*t
    rw [l,mul_div_cancel_left₀ _ ((S.kp i).trans_lt (S.big i)).ne',sqrt_sq ap.le]
  have m : Ioo (-2*δ) (2*δ) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  exact S.rowDerivative g ap k y v (Eventually.mono m q) (Eventually.mono m u)
    cx.continuousAt cb.continuousAt ne xx bb

end SpatialBarrier.Frame.ScaleData

end

/-! ### DonorIntegral -/

section

open Set Real MeasureTheory Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D A : ℝ}

theorem donorIntegral (p : 0 < t) (i : ι) (bp : 0 < S.b i)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) :
    HasDerivAt (fun z : ℝ => S.totalPrice G t S.x (S.b + z • Pi.single i 1))
      (S.donorMean G i t) 0 := by
  let y := fun z : ℝ => S.b + z • (Pi.single i 1 : ι → ℝ)
  let k := S.slot i
  let U := Ioi (-S.b i)
  have m : U ∈ 𝓝 0 := Ioi_mem_nhds (neg_neg_of_pos bp)
  have u (z) (hz : z ∈ U) (j : ι) : 0 ≤ y z j := by
    by_cases e : j = i
    · change -S.b i < z at hz
      simp only [e,y,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      linarith
    simpa [y,e] using! S.bp j
  have eq : y 0 = S.b := by simp [y]
  have out : S.donorMean G i t = ∫ r, S.donorSlope G (r*t) S.x (y 0) i ∂doubleLaw :=
    by rw [eq]; rfl
  rw [out]
  let C := L+2-log (min (S.x k) 1)
  refine integralSlope (F := fun z a => S.valueAt G a S.x (y z))
    (d := fun z a => S.donorSlope G a S.x (y z) i) (C := S.w i*C) p m
    (fun z hz => S.valueContinuous p g.1 bound S.pos (u z hz)) ?_ ?_ ?_ ?_
  · intro a ha z hz
    have ap := p.trans ha.1
    have h := S.priceRange ap S.pos (u z hz) g k
    have v := S.movedRange ap S.pos (u z hz) g s i
    have j := countBounded (r := S.r a) (fun m => (abs_of_nonneg (h m).1).trans_le (h m).2)
    have up : S.meanPrice G a S.x (y z) k ≤ C := by
      simpa [meanPrice] using! integral_mono j (integrable_const C) (fun m => (h m).2)
    simp only [donorSlope]
    split
    · rw [abs_of_nonneg (mul_nonneg (S.wp i) v.1)]
      exact mul_le_mul_of_nonneg_left (v.2.1.trans up) (S.wp i)
    rw [abs_zero]
    exact mul_nonneg (S.wp i) ((h 0).1.trans (h 0).2)
  · intro a ha z hz w hw
    have h := S.cloudTangent (p.trans ha.1) S.pos (u w hw) g s bound k S.pos (u z hz)
      (t := 0) (by simp)
    rw [zero_mul,zero_add,Finset.sum_eq_single i] at h
    · simpa [y] using! h
    · intro j _ l
      simp [y,l]
    simp
  · have hi := windowInt doubleSupport p ((S.meanContinuous c g k (fun m => m + Pi.single i 1)).mono
      (fun _ h => p.trans_le h.1)) (mem_of_mem_nhds (bandMem p))
    have ms : MeasurableSet {r : ℝ | S.b i ≤ S.B i*(r*t)^2} :=
      measurableSet_le measurable_const (by fun_prop)
    simp only [eq]
    exact ((hi.const_mul (S.w i)).indicator ms).aestronglyMeasurable
  filter_upwards [doubleSupport,avoidWalls {√(S.b i/S.B i)} p] with r hr ne
  have ap := p.trans (windowScale p hr (mem_of_mem_nhds (bandMem p))).1
  have big := (S.kp i).trans_lt (S.big i)
  have h : S.b i ≠ S.B i*(r*t)^2 := by
    intro e
    apply ne
    rw [Finset.mem_singleton,e,mul_div_cancel_left₀ _ big.ne',sqrt_sq ap.le]
  simp only [eq]
  exact S.donorDerivative ap S.pos S.bp g s bound c k i bp h

end SpatialBarrier.Frame.ScaleData

end

/-! ### CapInput -/

section

open Real MeasureTheory Filter Set Topology
namespace SpatialBarrier.Frame

noncomputable def capGate (B b t : ℝ) :=
  ∫ r, if b ≤ B*(r*t)^2 then (1:ℝ) else 0 ∂doubleLaw

theorem capInput {t B b : ℝ} (p : 0 < t) (big : 0 < B) :
    HasDerivAt (fun z => capAverage doubleLaw B (b+z) t) (capGate B b t) 0 := by
  let F := fun z a => fullCap B (b+z) a
  let d := fun z a => if b+z ≤ B*a^2 then (1:ℝ) else 0
  have e : capGate B b t = ∫ r, d 0 (r*t) ∂doubleLaw := by simp only [d,add_zero,capGate]
  rw [e]
  refine integralSlope (F := F) (d := d) (C := 1) p (univ_mem : univ ∈ 𝓝 (0:ℝ))
    (fun z _ => by unfold F fullCap; fun_prop) ?_ ?_ ?_ ?_
  · intro a _ z _
    simp only [d]
    split <;> norm_num
  · intro a _ z _ w _
    simp only [d,F,fullCap]
    split
    next l =>
      rw [min_eq_left l,mul_one]
      linarith only [min_le_left (b+z) (B*a^2)]
    next l =>
      rw [min_eq_right (le_of_not_ge l),mul_zero]
      exact sub_nonpos.mpr (min_le_right _ _)
  · exact (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const).aestronglyMeasurable
  filter_upwards [doubleSupport,avoidWalls {√(b/B)} p] with r hr ne
  have ap := p.trans (windowScale p hr (mem_of_mem_nhds (bandMem p))).1
  have h : b ≠ B*(r*t)^2 := by
    intro l
    apply ne
    rw [Finset.mem_singleton,l,mul_div_cancel_left₀ _ big.ne',sqrt_sq ap.le]
  have v : HasDerivAt (fun z => b+z) 1 0 := (hasDerivAt_id' _).const_add _
  simp only [d,F,fullCap,add_zero]
  rcases h.lt_or_gt with l|l
  · rw [ite_eq_left l.le]
    exact v.congr_of_eventuallyEq
      ((v.continuousAt.eventually_lt continuousAt_const (by simpa using! l)).mono
        fun _ hz => min_eq_left hz.le)
  rw [ite_eq_right (not_le.mpr l)]
  exact (hasDerivAt_const _ _).congr_of_eventuallyEq
    ((continuousAt_const.eventually_lt v.continuousAt (by simpa using! l)).mono
      fun _ hz => min_eq_right hz.le)

end SpatialBarrier.Frame

end

/-! ### DonorNumerator -/

section

open Real MeasureTheory
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D A : ℝ}

noncomputable def donorStep (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (i : ι) (z : ℝ) :=
  S.actual G I t S.x (S.b + z • Pi.single i 1)

theorem donorNumerator (p : 0 < t) (i : ι) (I : Finset (Fin n)) (bp : 0 < S.b i)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) :
    HasDerivAt (S.donorStep G I t i) (S.donorMean G i t +
      4*(-log t)*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0)) 0 := by
  let T := Finset.univ.filter fun j => S.slot j ∈ I
  let F := fun j (z : ℝ) => S.w j*capAverage doubleLaw (S.B j) ((S.b + z • (Pi.single i 1 : ι → ℝ)) j) t
  let d := fun j => if j = i then S.w i*capGate (S.B i) (S.b i) t else 0
  have h (j) (_ : j ∈ T) : HasDerivAt (F j) (d j) 0 := by
    by_cases e : j = i
    · subst j
      simpa [F,d] using! (capInput (b := S.b i) p ((S.kp i).trans_lt (S.big i))).const_mul (S.w i)
    simpa [F,d,e] using! (hasDerivAt_const (0:ℝ) (S.w j*capAverage doubleLaw (S.B j) (S.b j) t))
  have a := (S.donorIntegral p i bp s c g bound).add
    (((HasDerivAt.fun_sum h).const_add (∑ k ∈ I, S.x k)).const_mul (4*(-log t)))
  have e : (∑ j ∈ T, d j) = if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0 := by
    simp [T,d]
  rw [e] at a
  exact a

end SpatialBarrier.Frame.ScaleData

end

/-! ### GateFalls -/

section

open Filter Topology Set MeasureTheory Real
namespace SpatialBarrier.Frame

theorem gateFalls (B t : ℝ) : Antitone (fun b => capGate B b t) := by
  have i (x : ℝ) : Integrable (fun r => if x ≤ B*(r*t)^2 then (1:ℝ) else 0) doubleLaw :=
    (integrable_const (1 : ℝ)).indicator
      (show MeasurableSet {r : ℝ | x ≤ B*(r*t)^2} from measurableSet_le measurable_const (by fun_prop))
  intro x y h
  refine integral_mono (i y) (i x) fun r => ?_
  change (if y ≤ B*(r*t)^2 then (1:ℝ) else 0) ≤ (if x ≤ B*(r*t)^2 then 1 else 0)
  split_ifs <;> linarith

namespace ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι) {t l h : ℝ}

noncomputable def rowBonus (I : Finset (Fin n)) (t : ℝ) (b : ι → ℝ)
    (k : Fin n) (y : ℝ) (v : ι → ℝ) :=
  4*(-log t)*((if k ∈ I then y else 0)+∑ i, v i*
    (if S.slot i ∈ I then S.w i*capGate (S.B i) (b i) t else 0))

theorem bonusFalls (I : Finset (Fin n)) (tp : 0 < t) (tu : t ≤ 1)
    (k : Fin n) (y : ℝ) (v d : ι → ℝ) (dp : ∀ i, 0 ≤ d i) (lh : l ≤ h)
    (b : ℝ → ι → ℝ) (bb : ∀ p j i, b (p+j) i = b p i+j*v i) :
    S.rowBonus I t (b h) k y (fun i => d i*v i) ≤
      S.rowBonus I t (b l) k y (fun i => d i*v i) := by
  have z : 0 ≤ 4*(-log t) := mul_nonneg (by norm_num) (neg_nonneg.mpr (log_nonpos tp.le tu))
  apply mul_le_mul_of_nonneg_left _ z
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  have e := bb l (h-l) i
  rw [add_sub_cancel] at e
  split
  · rcases le_total 0 (v i) with u|u
    · have j : b l i ≤ b h i := e.symm ▸ le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr lh) u)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (gateFalls _ _ j) (S.wp i)) (mul_nonneg (dp i) u)
    have j : b h i ≤ b l i := e.symm ▸ add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lh) u)
    exact mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_left (gateFalls _ _ j) (S.wp i)) (mul_nonpos_of_nonneg_of_nonpos (dp i) u)
  exact le_rfl

end ScaleData
end SpatialBarrier.Frame

end

/-! ### ActualRow -/

section

open Filter Topology Set MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M : ℝ}

noncomputable def frozenSlice (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) (y : ℝ) (v : ι → ℝ) (z : ℝ) :=
  S.actual G I t (stepPoint S.x k (z*y)) (fun i => S.b i+z*v i)

theorem actualRow (g : ValidPrice G L D H M) (tp : 0 < t) (I : Finset (Fin n))
    (k : Fin n) (y : ℝ) (v : ι → ℝ) (zero : ∀ i, S.b i = 0 → v i = 0) :
    HasDerivAt (S.frozenSlice G I t k y v)
      (S.rowMean G t k y v+S.rowBonus I t S.b k y v) 0 := by
  let X := fun z : ℝ => stepPoint S.x k (z*y)
  let b := fun z : ℝ => fun i => S.b i+z*v i
  have cx : Continuous X := by unfold X stepPoint; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have ex : X 0 = S.x := by simp [X,stepPoint]
  have eb : b 0 = S.b := by funext; simp [b]
  have p0 : X 0 ∈ positiveCone (Fin n) := ex.symm ▸ S.pos
  have b0 : ∀ i, 0 ≤ b 0 i := by rw [eb]; exact S.bp
  have q : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, 0 < X z i :=
    eventually_all.mpr fun i => ((continuous_apply i).comp cx).continuousAt.eventually
      (lt_mem_nhds (p0 i))
  have u : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, 0 ≤ b z i := by
    refine eventually_all.mpr fun i => ?_
    rcases (S.bp i).eq_or_lt with l|l
    · exact Eventually.of_forall fun _ => by simp [b,zero i l.symm,← l]
    exact (((continuous_apply i).comp cb).continuousAt.eventually
      (lt_mem_nhds (show 0 < b 0 i by rw [eb];exact l))).mono fun _ h => h.le
  obtain ⟨ε,ep,j⟩ := Metric.mem_nhds_iff.mp (q.and u)
  have l (z : ℝ) (hz : z ∈ Ioo (-2*(ε/2)) (2*(ε/2))) :=
    j (show z ∈ Metric.ball (0:ℝ) ε by
      rw [Metric.mem_ball,dist_zero_right,norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have ht := S.totalRow g tp (half_pos ep) k y v cx cb (fun z hz => (l z hz).1)
    (fun z hz => (l z hz).2) (by
      intro z w
      simp only [X,stepPoint,add_sub_add_left_eq_sub,← sub_smul,sub_mul])
    (by intro z w i;unfold b;ring) p0 b0
  have hx (i) (_ : i ∈ I) : HasDerivAt (fun z => X z i) (if i = k then y else 0) 0 := by
    by_cases e : i = k
    · simpa [X,stepDiag,e] using! ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add (S.x k)
    simpa [X,stepPoint,e] using! hasDerivAt_const (0:ℝ) (S.x i)
  let T := Finset.univ.filter fun i => S.slot i ∈ I
  have hc (i) (_ : i ∈ T) :
      HasDerivAt (fun z => S.w i*capAverage doubleLaw (S.B i) (b z i) t)
        (v i*(S.w i*capGate (S.B i) (S.b i) t)) 0 := by
    have h := capInput (b := S.b i) tp ((S.kp i).trans_lt (S.big i))
    have j' := h.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const (v i)) (by simp)
    simpa [b,Function.comp_def,mul_left_comm,mul_comm,mul_assoc] using! j'.const_mul (S.w i)
  have f := ht.add (((HasDerivAt.fun_sum hx).add (HasDerivAt.fun_sum hc)).const_mul (4*(-log t)))
  change HasDerivAt (fun z => S.actual G I t (X z) (b z)) _ 0
  simpa [actual,rowBonus,T,Finset.sum_filter,mul_ite,rowMean,input,ownMean,donorMean,ex,eb]
    using! f

end SpatialBarrier.Frame.ScaleData

end

/-! ### ActualTransport -/

section

open Filter Topology Set MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {s : Finset ι} {k : Fin n} {a t W B R d L D H M : ℝ}
    {l h : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

theorem actualTransport (I : Finset (Fin n)) (g : ValidPrice G L D H M) (wp : 0 ≤ W) (wt : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1)
    (bp : 0 ≤ B) (slot : ∀ i, i ∈ s ↔ S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (out : ∀ i, i ∉ s → v i = 0)
    (rp : 1 ≤ R) (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R)
    (lh : l ≤ h) (cx : Continuous X) (cb : Continuous b)
    (q : ∀ p ∈ Icc l h, X p ∈ positiveCone (Fin n))
    (u : ∀ p ∈ Icc l h, ∀ i, 0 ≤ b p i)
    (xx : ∀ p j, X (p+j) = stepPoint (X p) k (j*(x+r)))
    (bb : ∀ p j i, b (p+j) i = b p i+j*v i)
    (m : ∀ p, ∀ hp : p ∈ Icc l h, (S.input (X p) (b p) (q p hp) (u p hp)).Motion s k t B x r v)
    (m' : ∀ p, ∀ hp : p ∈ Icc l h, (S.input (X p) (b p) (q p hp) (u p hp)).Motion
      s k t B (d*x) z (fun i => d' i*v i))

    (low : ∀ i, X l (S.slot i) ≤ t) (kp : ∀ i, 0 < S.K i) :
    -W*deriv ((S.input (X l) (b l) (q l (left_mem_Icc.mpr lh)) (u l (left_mem_Icc.mpr lh))).frozenSlice
        G I t k (d*x+z) (fun i => d' i*v i)) 0 - S.principalCost s R B D*(h-l) ≤
    -W*deriv ((S.input (X h) (b h) (q h (right_mem_Icc.mpr lh)) (u h (right_mem_Icc.mpr lh))).frozenSlice
        G I t k (d*x+z) (fun i => d' i*v i)) 0 := by
  let A := fun p hp => S.input (X p) (b p) (q p hp) (u p hp)
  let V := fun i => d' i*v i
  have y (p) (hp : p ∈ Icc l h) (i) (j : (A p hp).b i = 0) : V i = 0 := by
    by_cases f : i ∈ s
    · have j' := (m' p hp).donor i f
      rw [j,mul_zero] at j'
      unfold V
      nlinarith
    simp [V,out i f]
  have a (p) (hp : p ∈ Icc l h) := (A p hp).actualRow g tp I k (d*x+z) V (y p hp)
  have i := left_mem_Icc.mpr lh
  have j := right_mem_Icc.mpr lh
  have e' := S.meanTransport g wp wt tp tu bp slot x r z v d' out rp e w lh cx cb q u xx bb
    m m' low kp
  have j' := S.bonusFalls I tp tu k (d*x+z) v d' (fun i => (w i).1.le) lh b bb
  change -W*deriv ((A l i).frozenSlice G I t k (d*x+z) V) 0 - _ ≤
    -W*deriv ((A h j).frozenSlice G I t k (d*x+z) V) 0
  rw [(a l i).deriv,(a h j).deriv,mul_add,mul_add,add_sub_right_comm]
  exact add_le_add e' (mul_le_mul_of_nonpos_left j' (neg_nonpos.mpr wp))

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChordMember -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι) {k : Fin n}
    {s : Finset ι} {t B x r z d : ℝ} {v d' : ι → ℝ}

theorem rightBox {P : ℝ → ℝ → Prop} (h : ∀ᶠ z : ℝ × ℝ in 𝓝 0, P z.1 z.2) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ b ∈ Icc 0 a, P a b := by
  obtain ⟨ε,ep,f⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds ep).filter_mono nhdsWithin_le_nhds] with a ap ae
  intro b hb
  exact f (show (a,b) ∈ Metric.ball (0:ℝ × ℝ) ε by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,norm_eq_abs,norm_eq_abs]
    rw [abs_of_pos (show 0 < a from ap),abs_of_nonneg hb.1]
    exact max_lt ae (hb.2.trans_lt ae))

theorem chordMember {Y : ℝ → ℝ} (dy : HasDerivAt Y (x+r) 0)
    (y : ℝ) (yp : 0 < y) (tp : 0 < t)
    (rp : r^2 ≤ B*t*y) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 h,
      y/2 ≤ y+p*slope Y 0 h ∧ (slope Y 0 h-x)^2 ≤ (2*B+2)*t*(y+p*slope Y 0 h) := by
  let f := Function.update (slope Y 0) 0 (x+r)
  have c : ContinuousAt f 0 := continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp dy)
  have k : ContinuousAt (fun a : ℝ × ℝ => f a.1) 0 := by
    change ContinuousAt (f ∘ Prod.fst) (0 : ℝ × ℝ)
    exact ContinuousAt.comp (f := Prod.fst) (x := (0 : ℝ × ℝ)) c continuousAt_fst
  have j : ContinuousAt (fun a : ℝ × ℝ => y+a.2*f a.1) 0 :=
    continuousAt_const.add (continuousAt_snd.mul k)
  have u := j.eventually (lt_mem_nhds
    (show y/2 < y+(0:ℝ × ℝ).2*f (0:ℝ × ℝ).1 by simpa using! half_lt_self yp))
  have l := ((k.sub continuousAt_const).pow 2).eventually_lt
    (continuousAt_const.mul j) (show (f (0:ℝ × ℝ).1-x)^2 <
      (2*B+2)*t*(y+(0:ℝ × ℝ).2*f (0:ℝ × ℝ).1) by
        simp [f]; nlinarith [mul_pos tp yp,sq_nonneg r])
  have e := rightBox (P := fun h p => y/2 < y+p*f h ∧
      (f h-x)^2 < (2*B+2)*t*(y+p*f h)) (u.and l)
  filter_upwards [self_mem_nhdsWithin,e] with h hp he
  intro p ph
  have a := he p ph
  simp only [f,Function.update_of_ne (show 0 < h from hp).ne'] at a
  exact ⟨a.1.le,a.2.le⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChordMotion -/

section

open Set Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι) {k : Fin n}
    {s : Finset ι} {t B x r z d : ℝ} {v d' : ι → ℝ}

theorem chordDonor [Finite ι] (m : S.Motion s k t B x r v) (out : ∀ i, i ∉ s → v i = 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 h, ∀ i, S.b i/2 ≤ S.b i+p*v i := by
  apply rightBox
  refine eventually_all.mpr fun i => ?_
  rcases (S.bp i).eq_or_lt with l|l
  · have e : v i = 0 := by
      by_cases a : i ∈ s
      · have j := m.donor i a
        rw [← l,mul_zero] at j
        nlinarith
      exact out i a
    exact Eventually.of_forall fun _ => by simp [e,← l]
  have j : Continuous (fun p : ℝ × ℝ => S.b i+p.2*v i) := by fun_prop
  exact ((j.continuousAt (x := 0)).eventually (lt_mem_nhds
    (show S.b i/2 < S.b i+(0:ℝ × ℝ).2*v i by simpa using! half_lt_self l))).mono fun _ t => t.le

theorem Motion.chord {S : ScaleData n ι} (m : S.Motion s k t B x r v)
    (bp : 0 ≤ B) {X : Fin n → ℝ} {b : ι → ℝ}
    (q : X ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (xl : S.x k/2 ≤ X k) (bl : ∀ i, S.b i/2 ≤ b i) (r' : ℝ)
    (bound : r'^2 ≤ (2*B+2)*t*X k) :
    (S.input X b q u).Motion s k t (2*B+2) x r' v := by
  have two {a b : ℝ} (p : 0 ≤ b) (l : a/2 ≤ b) : B*a ≤ (2*B+2)*b := by
    linarith only [p,mul_le_mul_of_nonneg_left l bp]
  exact ⟨m.member.trans (two (q k).le xl),bound,fun i j => (m.donor i j).trans (two (u i) (bl i))⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### SecantTransport -/

section

open Filter Topology Set MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {s : Finset ι} {k : Fin n} {a t W B R d L D H M : ℝ}
    {l h : ℝ} {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

noncomputable def atSlice (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (k : Fin n) (y : ℝ) (v : ι → ℝ) (X : Fin n → ℝ) (b : ι → ℝ) :=
  deriv (fun q => S.actual G I t (stepPoint X k (q*y)) (fun i => b i+q*v i)) 0

theorem secantTransport (I : Finset (Fin n)) (g : ValidPrice G L D H M) (wp : 0 ≤ W) (wt : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1)
    (bp : 0 ≤ B) (slot : ∀ i, i ∈ s ↔ S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (out : ∀ i, i ∉ s → v i = 0)
    (rp : 1 ≤ R) (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R)
    (m : S.Motion s k t B x r v)
    (m' : S.Motion s k t B (d*x) z (fun i => d' i*v i))
    (low : ∀ i, S.x (S.slot i) ≤ t) (kp : ∀ i, 0 < S.K i)
    (Y : ℝ → ℝ) (dy : HasDerivAt Y (x+r) 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      -W*S.atSlice G I t k (d*x+z) (fun i => d' i*v i) S.x S.b -
        S.principalCost s R (2*B+2) D*h ≤
      -W*S.atSlice G I t k (d*x+z) (fun i => d' i*v i)
        (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i) := by
  filter_upwards [self_mem_nhdsWithin,chordMember dy _ (S.pos k) tp m.residual,
    S.chordDonor m out] with h hp hm hd
  change 0 < h at hp
  let a := slope Y 0 h
  let X := fun p : ℝ => stepPoint S.x k (p*a)
  let b := fun p : ℝ => fun i => S.b i+p*v i
  have low' (p) (ph : p ∈ Icc 0 h) : S.x k/2 ≤ X p k := by
    unfold X
    rw [stepDiag]
    exact (hm p ph).1
  have q (p) (ph : p ∈ Icc 0 h) : X p ∈ positiveCone (Fin n) := by
    intro i
    by_cases j : i = k
    · subst i
      exact (half_pos (S.pos k)).trans_le (low' p ph)
    simpa [X,stepPoint,j] using! S.pos i
  have u (p) (ph : p ∈ Icc 0 h) (i) : 0 ≤ b p i :=
    (div_nonneg (S.bp i) (by norm_num : (0:ℝ) ≤ 2)).trans (hd p ph i)
  have ex : X 0 = S.x := by simp [X,stepPoint]
  have eb : b 0 = S.b := by funext; simp [b]
  have eh : X h = stepPoint S.x k (Y h-Y 0) := by
    unfold X a
    rw [slope_def_field,sub_zero,mul_div_cancel₀ _ hp.ne']
  have f := S.actualTransport I g wp wt tp tu (B := 2*B+2) (by positivity) slot x (a-x) z v d' out
    rp e w hp.le (X := X) (b := b) (by unfold X stepPoint; fun_prop)
    (by unfold b; fun_prop) q u (by
      intro p j
      simp only [X,stepPoint,add_sub_cancel,add_mul,add_smul,add_assoc])
    (by intro p j i;unfold b;ring)
    (fun p ph => m.chord bp (q p ph) (u p ph) (low' p ph) (hd p ph) _ (by
      unfold X;rw [stepDiag];exact (hm p ph).2))
    (fun p ph => m'.chord bp (q p ph) (u p ph) (low' p ph) (hd p ph) _ (by
      have j := mul_le_mul_of_nonneg_left (low' p ph) (mul_nonneg bp tp.le)
      linarith only [m'.residual,j,mul_pos tp (q p ph k)]))
    (by rw [ex];exact low) kp
  let F := fun X b => -W*S.atSlice G I t k (d*x+z) (fun i => d' i*v i) X b
  change F (X 0) (b 0) - S.principalCost s R (2*B+2) D*(h-0) ≤ F (X h) (b h) at f
  rw [ex,eb,eh,sub_zero] at f
  exact f

end SpatialBarrier.Frame.ScaleData

end

/-! ### OuterKeep -/

section

open Filter Topology
namespace SpatialBarrier

variable {a b c d H L E C T δ : ℝ}

theorem reserveMixed (hp : 0 ≤ H) (dp : 0 < d) (lo : 1 ≤ L*d) (hi : d ≤ L)
    (left : H*b^2 ≤ E) (right : H*c^2 ≤ E) :
    H*d*a^2/2 - L*E ≤ H*(a+b)*(d*a+c) := by
  have ep := (mul_nonneg hp (sq_nonneg b)).trans left
  apply le_of_mul_le_mul_left _ dp
  linarith only [mul_nonneg hp (sq_nonneg (d*a+d*b+c)),
    mul_le_mul_of_nonneg_left left (sq_nonneg d),right,
    mul_le_mul_of_nonneg_right hi (mul_nonneg dp.le ep),
    mul_le_mul_of_nonneg_right lo ep]

theorem RightFloor.outerKeep (F P A : ℝ → ℝ)
    (hd : 0 < δ) (hp : 0 < F 0)
    (diff : HasDerivAt F (a+b) 0) (cont : ContinuousAt P 0) (e : P 0 = d*a+c)
    (dp : 0 < d) (lo : 1 ≤ L*d) (hi : d ≤ L)
    (left : outerCurv δ (F 0)*b^2 ≤ E) (right : outerCurv δ (F 0)*c^2 ≤ E)
    (frozen : RightFloor (fun h => -outerWeight δ (F 0)*A h) 0 (-C))
    (rest : RightFloor (fun h => -outerWeight δ (F 0)*(P h-A h)) 0
      (-(outerCurv δ (F 0)*d*a^2/4)-T)) :
    RightFloor (fun h => -outerWeight δ (F h)*P h) 0
      (outerCurv δ (F 0)*d*a^2/4 - (C+L*E+T)) := by
  have u := frozen.plus rest
  simp only [← mul_add,add_sub_cancel] at u
  have z := RightFloor.outerSlope hd hp u cont diff
  refine z.weaken ?_
  rw [e]
  have h := (sq_nonneg _).trans (outerBounds hd hp).2.2.2.2
  linarith only [reserveMixed (a := a) h dp lo hi left right]

namespace Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {s : Finset ι} {k : Fin n} {t W B R D M : ℝ}

theorem secantFloor (I : Finset (Fin n)) (g : ValidPrice G L D H M) (wp : 0 ≤ W) (wt : W*t ≤ 1)
    (tp : 0 < t) (tu : t ≤ 1)
    (bp : 0 ≤ B) (slot : ∀ i, i ∈ s ↔ S.slot i = k)
    (x r z : ℝ) (v d' : ι → ℝ) (out : ∀ i, i ∉ s → v i = 0)
    (rp : 1 ≤ R) (e : 0 < d ∧ 1 ≤ R*d ∧ d ≤ R)
    (w : ∀ i, 0 < d' i ∧ 1 ≤ R*d' i ∧ d' i ≤ R)
    (m : S.Motion s k t B x r v)
    (m' : S.Motion s k t B (d*x) z (fun i => d' i*v i))
    (low : ∀ i, S.x (S.slot i) ≤ t) (kp : ∀ i, 0 < S.K i)
    (Y : ℝ → ℝ) (dy : HasDerivAt Y (x+r) 0) :
    RightFloor (fun h => -W*S.atSlice G I t k (d*x+z) (fun i => d' i*v i)
      (stepPoint S.x k (Y h-Y 0)) (fun i => S.b i+h*v i)) 0
      (-S.principalCost s R (2*B+2) D) := by
  intro l hl
  filter_upwards [S.secantTransport I g wp wt tp tu bp slot x r z v d' out rp e w m m' low kp Y dy,
    self_mem_nhdsWithin] with h a p
  simp only [zero_add,sub_self,zero_mul,add_zero,show stepPoint S.x k 0 = S.x by simp [stepPoint]]
  linarith only [a,mul_lt_mul_of_pos_right hl (show 0 < h from p)]

end Frame.ScaleData
end SpatialBarrier

end

/-! ### ScaleCross -/

section

open Set Real Filter Topology
namespace SpatialBarrier

variable {F P : ℝ → ℝ → ℝ} {a b t C : ℝ}

theorem swapBound (le : a ≤ b) (l : DifferentiableAt ℝ (F a) t)
    (r : DifferentiableAt ℝ (F b) t)
    (row : ∀ᶠ z in 𝓝 t, ∀ x ∈ Icc a b, HasDerivAt (fun u => F u z) (P x z) x)
    (cross : ∀ᶠ z in 𝓝 t, ∀ x ∈ Icc a b, |P x z-P x t| ≤ C*|z-t|) :
    |deriv (F b) t-deriv (F a) t| ≤ C*(b-a) := by
  have j := (r.hasDerivAt.sub l.hasDerivAt).tendsto_slope_zero_right.abs
  apply le_of_tendsto j
  have u : Tendsto (fun h => t+h) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    simpa using! (continuous_const.add continuous_id' :
      Continuous (fun h : ℝ => t+h)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  filter_upwards [u.eventually row,u.eventually cross,self_mem_nhdsWithin] with h dh ch hp
  have p : 0 < h := hp
  let G := fun x => F x (t+h)-F x t
  have d (x) (hx : x ∈ Icc a b) : HasDerivAt G (P x (t+h)-P x t) x :=
    (dh x hx).sub (row.self_of_nhds x hx)
  have g := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (d x hx).differentiableAt) (C := C*h) (fun x hx => by
      rw [norm_eq_abs,(d x hx).deriv]
      simpa only [add_sub_cancel_left,abs_of_pos p] using! ch x hx)
    (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr le)] at g
  simp only [Pi.sub_apply,smul_eq_mul,inv_mul_eq_div,abs_div,abs_of_pos p,div_le_iff₀ p]
  rw [show F b (t+h)-F a (t+h)-(F b t-F a t) = G b-G a by unfold G;ring]
  exact g.trans_eq (by ring)

theorem scaleCross (le : a ≤ b) (l : DifferentiableAt ℝ (F a) t)
    (r : DifferentiableAt ℝ (F b) t)
    (row : ∀ᶠ z in 𝓝 t, ∀ x ∈ Icc a b, HasDerivAt (fun u => F u z) (P x z) x)
    (cross : ∀ᶠ z in 𝓝 t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (P x) z ∧
      |deriv (P x) z| ≤ C) :
    |deriv (F b) t-deriv (F a) t| ≤ C*(b-a) := by
  apply swapBound le l r row
  obtain ⟨ε,ep,j⟩ := Metric.mem_nhds_iff.mp cross
  filter_upwards [Metric.ball_mem_nhds t ep] with z hz
  intro x hx
  have d (y) (hy : y ∈ Metric.ball t ε) := j hy x hx
  have e := (convex_ball t ε).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (d y hy).1) (C := C) (fun y hy => by rw [norm_eq_abs];exact (d y hy).2)
    (Metric.mem_ball_self ep) hz
  simpa only [norm_eq_abs] using! e

end SpatialBarrier

end

/-! ### GateScale -/

section

open Set Real Filter Topology MeasureTheory
namespace SpatialBarrier.Frame

theorem gateScale (B b : ℝ) {t : ℝ} (p : 0 < t) :
    DifferentiableAt ℝ (capGate B b) t ∧ |deriv (capGate B b) t| ≤ 20/t ∧
      0 ≤ capGate B b t ∧ capGate B b t ≤ 1 := by
  let s := {a : ℝ | b ≤ B*a^2}
  have ms : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
  have f : capGate B b = fun x => ∫ r, s.indicator (fun _ => (1:ℝ)) (r*x) ∂doubleLaw := by
    funext x
    simp only [capGate,s,indicator,mem_ofPred_eq]
  have j := cutSpeed (f := fun _ => (1:ℝ)) continuousOn_const ms p
    (M := 1) (b := 0) (by intro a _;unfold indicator;split <;> norm_num)
  rw [f]
  refine ⟨j.1,by simpa using! j.2,integral_nonneg fun _ => by
    unfold indicator;split <;> norm_num,?_⟩
  have h : MeasurableSet {r : ℝ | r*t ∈ s} := (measurable_id.mul_const t) ms
  have i : Integrable (fun r => s.indicator (fun _ => (1:ℝ)) (r*t)) doubleLaw :=
    (integrable_const (1:ℝ)).indicator h
  simpa only [integral_const,probReal_univ,one_smul] using!
    integral_mono i (integrable_const (1:ℝ)) (fun r => by
      dsimp; unfold indicator;split <;> norm_num)

namespace ScaleData
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M : ℝ}

noncomputable def donorBase (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (i : ι) (t : ℝ) :=
  S.donorMean G i t +
    4*(-log t)*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0)

theorem inactiveBase (I : Finset (Fin n)) (i : ι) (p : 0 < t) (a : S.B i*(2*t)^2 < S.b i) :
    S.donorBase G I i t = 0 := by
  have ne (r) (hr : r ∈ scaleWindow) : ¬ S.b i ≤ S.B i*(r*t)^2 := by
    have l := windowScale p hr (mem_of_mem_nhds (bandMem p))
    exact not_le_of_gt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.trans l.1).le l.2.le 2)
        ((S.kp i).trans (S.big i).le)) a)
  have h : S.donorMean G i t = 0 := by
    unfold donorMean
    exact integral_eq_zero_of_ae (doubleSupport.mono fun r hr => ite_eq_right (ne r hr))
  have j : capGate (S.B i) (S.b i) t = 0 := by
    unfold capGate
    exact integral_eq_zero_of_ae (doubleSupport.mono fun r hr => ite_eq_right (ne r hr))
  simp [donorBase,h,j]

end ScaleData
end SpatialBarrier.Frame

end

/-! ### DonorBaseScale -/

section

open Set Real Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M : ℝ}

noncomputable def donorCross (i : ι) (L t : ℝ) :=
  if S.b i ≤ S.B i*(2*t)^2 then
    20*(S.w i*(L+2-log (S.donorFloor i)))/t + 4*S.w i*(1+20*|log t|)/t
  else 0

theorem donorBaseScale (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (p : 0 < t) (small : 2*t ≤ 1) (i : ι) (bp : 0 < S.b i) :
    DifferentiableAt ℝ (S.donorBase G I i) t ∧
    |deriv (S.donorBase G I i) t| ≤ S.donorCross i L t := by
  unfold donorCross
  split
  next h =>
    have j := S.donorScale p small i bp g.smooth g.ray
    have a := gateScale (S.B i) (S.b i) p
    have w := S.wp i
    have l : HasDerivAt (fun z : ℝ => 4*(-log z)) (4*(-(1/t))) t :=
      (((hasDerivAt_id' t).log p.ne').neg.const_mul 4)
    by_cases f : S.slot i ∈ I
    · have base : S.donorBase G I i = fun z => S.donorMean G i z +
          4*(-log z)*(S.w i*capGate (S.B i) (S.b i) z) := by
        funext z
        simp only [donorBase,ite_eq_left f]
      rw [base]
      have eq : HasDerivAt (fun z => S.donorMean G i z +
          4*(-log z)*(S.w i*capGate (S.B i) (S.b i) z)) _ t :=
        j.1.hasDerivAt.add (l.mul (a.1.hasDerivAt.const_mul (S.w i)))
      refine ⟨eq.differentiableAt,?_⟩
      rw [eq.deriv]
      apply (abs_add_le _ _).trans (add_le_add j.2 _)
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_neg,abs_div,abs_one,abs_of_pos p,abs_of_nonneg w,
        abs_of_nonneg a.2.2.1,abs_of_pos (by norm_num : (0:ℝ)<4)]
      have r := mul_le_mul_of_nonneg_left a.2.2.2
        (show 0 ≤ 4*(1/t)*S.w i by positivity)
      have s := mul_le_mul_of_nonneg_left a.2.1
        (show 0 ≤ 4*|log t| *S.w i by positivity)
      simp only [div_eq_mul_inv] at r s ⊢
      linarith only [r,s]
    have eq : S.donorBase G I i = S.donorMean G i := by
      funext a
      simp [donorBase,f]
    rw [eq]
    exact ⟨j.1,j.2.trans (le_add_of_nonneg_right (by positivity))⟩
  next h =>
    have e : S.donorBase G I i =ᶠ[𝓝 t] fun _ => 0 := by
      have c : Continuous (fun a : ℝ => S.B i*(2*a)^2) := by fun_prop
      filter_upwards [lt_mem_nhds p,(c.continuousAt (x := t)).eventually
        (gt_mem_nhds (lt_of_not_ge h))] with a ap ha
      exact S.inactiveBase I i ap ha
    have l := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e
    exact ⟨l.differentiableAt,by rw [l.deriv,abs_zero]⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### BaseCross -/

section

open Set Real Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M : ℝ}

noncomputable def rowBase (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (k : Fin n)
    (y : ℝ) (v : ι → ℝ) (t : ℝ) :=
  y*S.selectedBase G I k t + ∑ i, v i*S.donorBase G I i t

noncomputable def rowCross (k : Fin n) (y : ℝ) (v : ι → ℝ) (L H t : ℝ) :=
  |y| *S.crossCost k L H t + ∑ i, |v i| *S.donorCross i L t

theorem frozenBase (g : ValidPrice G L D H M) (tp : 0 < t) (I : Finset (Fin n))
    (k : Fin n) (y : ℝ) (v : ι → ℝ) (zero : ∀ i, S.b i = 0 → v i = 0) :
    HasDerivAt (S.frozenSlice G I t k y v) (S.rowBase G I k y v t) 0 := by
  have h := S.actualRow g tp I k y v zero
  convert! h using 1
  unfold rowBase selectedBase donorBase rowMean rowBonus
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have e : (∑ i, v i*(4*(-log t)*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0))) =
      ∑ i, 4*(-log t)*(v i*(if S.slot i ∈ I then S.w i*capGate (S.B i) (S.b i) t else 0)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  by_cases j : k ∈ I <;> simp only [j,ite_true,ite_false] <;> ring

theorem baseCross (g : ValidPrice G L D H M) (p : 0 < t) (small : 2*t ≤ 1)
    (I : Finset (Fin n)) (k : Fin n) (y : ℝ) (v : ι → ℝ) (bp : ∀ i, 0 < S.b i)
    (b : ∀ a ∈ Icc t (2*t), ∀ w, S.x ≤ w → w ≤ S.cloud a S.x S.b 0 → WeightedHessian G w H) :
    DifferentiableAt ℝ (S.rowBase G I k y v) t ∧
    |deriv (S.rowBase G I k y v) t| ≤ S.rowCross k y v L H t := by
  have j := S.baseDerivative p k I g.support g.smooth g.ray b
  have e (i) := S.donorBaseScale g I p small i (bp i)
  have d : HasDerivAt (S.rowBase G I k y v)
      (y*deriv (S.selectedBase G I k) t+∑ i, v i*deriv (S.donorBase G I i) t) t :=
    (j.1.hasDerivAt.const_mul y).add
      (HasDerivAt.fun_sum (fun i _ => (e i).1.hasDerivAt.const_mul (v i)))
  refine ⟨d.differentiableAt,?_⟩
  rw [d.deriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left j.2 (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (e i).2 (abs_nonneg _)

end SpatialBarrier.Frame.ScaleData

end

/-! ### MovingCross -/

section

open Set Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M l h C : ℝ}
    {X : ℝ → Fin n → ℝ} {b : ℝ → ι → ℝ}

theorem movingCross (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (I : Finset (Fin n)) (k : Fin n) (y : ℝ) (v : ι → ℝ) (lh : l ≤ h)
    (q : ∀ p ∈ Icc l h, X p ∈ positiveCone (Fin n))
    (u : ∀ p ∈ Icc l h, ∀ i, 0 < b p i)
    (xx : ∀ p j, X (p+j) = stepPoint (X p) k (j*y))
    (bb : ∀ p j i, b (p+j) i = b p i+j*v i)
    (cost : ∀ᶠ z in 𝓝 t, ∀ p, ∀ hp : p ∈ Icc l h,
      (S.input (X p) (b p) (q p hp) (fun i => (u p hp i).le)).rowCross k y v L H z ≤ C)
    (curv : ∀ᶠ z in 𝓝 t, ∀ p ∈ Icc l h, ∀ a ∈ Icc z (2*z),
      ∀ w, X p ≤ w → w ≤ S.cloud a (X p) (b p) 0 → WeightedHessian G w H) :
    |deriv (fun z => S.actual G I z (X h) (b h)) t -
     deriv (fun z => S.actual G I z (X l) (b l)) t| ≤ C*(h-l) := by
  let A := fun p hp => S.input (X p) (b p) (q p hp) (fun i => (u p hp i).le)
  let Q := fun p => if hp : p ∈ Icc l h then (A p hp).rowBase G I k y v else (fun _ => 0)
  let F := fun p z => S.actual G I z (X p) (b p)
  have diff (p) (hp : p ∈ Icc l h) : DifferentiableAt ℝ (F p) t :=
    ((A p hp).externalFirst tp I g.ray g.bound).2
  apply scaleCross (F := F) (P := Q) lh (diff l (left_mem_Icc.mpr lh)) (diff h (right_mem_Icc.mpr lh))
  · filter_upwards [lt_mem_nhds tp] with z zp p hp
    have e : (A p hp).frozenSlice G I z k y v = fun j => F (p+j) z := by
      funext j
      unfold F
      rw [xx,show b (p+j) = fun i => b p i+j*v i from funext (bb p j)]
      rfl
    have j := (A p hp).frozenBase g zp I k y v
      (fun i r => False.elim ((u p hp i).ne' r))
    rw [e] at j
    have f := j.comp_of_eq p ((hasDerivAt_id' p).sub_const p) (by simp)
    simpa only [Function.comp_def,add_sub_cancel,mul_one,Q,dite_eq_left hp] using! f
  have j : Continuous (fun z : ℝ => 2*z) := by fun_prop
  filter_upwards [cost,curv,lt_mem_nhds tp,(j.continuousAt (x := t)).eventually
    (gt_mem_nhds small)] with z hz cz zp zs p hp
  have w := (A p hp).baseCross g zp (le_of_lt zs) I k y v (u p hp) (cz p hp)
  dsimp only [Q]
  rw [dite_eq_left hp]
  exact ⟨w.1,w.2.trans (hz p hp)⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### GateMajor -/

section

open Set Real Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} (S : ScaleData n ι) {t L : ℝ}

noncomputable def donorRaw (i : ι) (L b t : ℝ) :=
  20*(S.w i*(L+2-log (min (b/(S.K i+S.P i)) 1)))/t + 4*S.w i*(1+20*|log t|)/t

noncomputable def major (i : ι) (L T b t : ℝ) :=
  if S.b i ≤ S.B i*(2*T)^2 then max (S.donorRaw i L b t) 0 else 0

theorem majorStart (i : ι) (lp : 0 ≤ L) (tp : 0 < t) (bp : 0 < S.b i) :
    S.major i L t (S.b i) t = S.donorCross i L t := by
  have p := S.wp i
  have l := log_nonpos (lt_min
    (div_pos bp (add_pos_of_nonneg_of_pos (S.kp i) (S.pp i))) one_pos).le (min_le_right _ _)
  have j : 0 ≤ S.donorRaw i L (S.b i) t := by
    unfold donorRaw
    have e : 0 ≤ L+2-log (min (S.b i/(S.K i+S.P i)) 1) := by linarith
    positivity
  unfold major
  rw [max_eq_left j]
  rfl

theorem majorContinuous (i : ι) (L : ℝ) (tp : 0 < t) (bp : 0 < S.b i) :
    ContinuousAt (fun z : ℝ × ℝ => S.major i L t z.1 z.2) (S.b i,t) := by
  have h : min (S.b i/(S.K i+S.P i)) 1 ≠ 0 :=
    (lt_min (div_pos bp (add_pos_of_nonneg_of_pos (S.kp i) (S.pp i))) one_pos).ne'
  by_cases e : S.b i ≤ S.B i*(2*t)^2
  · simp only [major,ite_eq_left e,donorRaw]
    fun_prop (disch := first | exact tp.ne' | exact h)
  simp only [major,ite_eq_right e]
  exact continuousAt_const

def safeGate (i : ι) (T b t : ℝ) := b ≤ S.B i*(2*t)^2 → S.b i ≤ S.B i*(2*T)^2

theorem nearGate (i : ι) (t : ℝ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (S.b i,t), S.safeGate i t z.1 z.2 := by
  by_cases e : S.b i ≤ S.B i*(2*t)^2
  · exact Eventually.of_forall fun _ _ => e
  have c : Continuous (fun z : ℝ × ℝ => S.B i*(2*z.2)^2) := by fun_prop
  filter_upwards [(c.continuousAt (x := (S.b i,t))).eventually_lt continuousAt_fst
    (lt_of_not_ge e)] with z h j
  exact (not_le_of_gt h j).elim

theorem gateMajor (i : ι) {T : ℝ} {X : Fin n → ℝ} {b : ι → ℝ}
    (q : X ∈ positiveCone (Fin n)) (u : ∀ i, 0 ≤ b i)
    (h : S.safeGate i T (b i) t) :
    (S.input X b q u).donorCross i L t ≤ S.major i L T (b i) t := by
  change (if b i ≤ S.B i*(2*t)^2 then S.donorRaw i L (b i) t else 0) ≤ _
  unfold major
  split
  next e => rw [ite_eq_left (h e)];exact le_max_left _ _
  split
  · exact le_max_right _ _
  exact le_rfl

end SpatialBarrier.Frame.ScaleData

end

/-! ### NearCross -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t L H C y : ℝ} {v : ι → ℝ}

set_option maxHeartbeats 230000 in
theorem nearCross {α : Type*} {l : Filter α} (k : Fin n) (tp : 0 < t) (lp : 0 ≤ L)
    (bp : ∀ i, 0 < S.b i) (h : S.rowCross k y v L H t < C)
    {X : α → Fin n → ℝ} {b : α → ι → ℝ} {T Y : α → ℝ}
    (cx : Tendsto X l (𝓝 S.x)) (cb : Tendsto b l (𝓝 S.b))
    (ct : Tendsto T l (𝓝 t)) (cy : Tendsto Y l (𝓝 y)) :
    ∀ᶠ p in l, ∀ q u, (S.input (X p) (b p) q u).rowCross k (Y p) v L H (T p) ≤ C := by
  let cost := fun x a => 40*(1*((∑ i, S.w i*(S.K i+S.P i))*(L+2-log (min x 1)) +
    n*((∑ i, S.w i*S.K i)*H))) + 4/a
  have j : ContinuousAt (fun z : ℝ × ℝ => cost z.1 z.2) (S.x k,t) := by
    have pos := (lt_min (S.pos k) one_pos).ne'
    unfold cost
    fun_prop (disch := first | exact tp.ne' | exact pos)
  have ck := (tendsto_pi_nhds.mp cx k).prodMk_nhds ct
  have c (i) := (tendsto_pi_nhds.mp cb i).prodMk_nhds ct
  have d (i) : Tendsto (fun p => |v i| * S.major i L t (b p i) (T p)) l
      (𝓝 (|v i| * S.donorCross i L t)) := by
    rw [← S.majorStart i lp tp (bp i)]
    have a := (S.majorContinuous i L tp (bp i)).tendsto.comp (c i)
    simpa only [Function.comp_def] using! (tendsto_const_nhds (x := |v i|)).mul a
  have f := j.tendsto.comp ck
  have g : Tendsto (fun p => |Y p| * cost (X p k) (T p)+
      ∑ i, |v i| * S.major i L t (b p i) (T p)) l (𝓝 (S.rowCross k y v L H t)) :=
    by simpa only [Function.comp_def,rowCross,crossCost,cost,referenceError] using! (cy.abs.mul f).add (tendsto_finsetSum Finset.univ fun i _ => d i)
  have e : ∀ᶠ p in l, ∀ i, S.safeGate i t (b p i) (T p) :=
    eventually_all.mpr fun i => (c i).eventually (S.nearGate i t)
  filter_upwards [e,g.eventually (gt_mem_nhds h)] with p ep hp q u
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (S.gateMajor (L := L) i q u (ep i)) (abs_nonneg (v i)))) hp.le

end SpatialBarrier.Frame.ScaleData

end

/-! ### SafeCloud -/

section

open Set Real Filter Topology
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

def SafeCloud (G : (Fin n → ℝ) → ℝ) (H t : ℝ) :=
  ∀ x ∈ positiveCone (Fin n), (∀ j, x j ≤ 2*t) → ∀ b : ι → ℝ,
    ∀ a ∈ Icc (t/2) (4*t), ∀ v, x ≤ v → v ≤ S.cloud a x b 0 → WeightedHessian G v H

theorem safeSmall (g : ValidPrice G L D H M) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), S.SafeCloud G H t := by
  obtain ⟨ε,ep,e⟩ := Metric.mem_nhds_iff.mp g.near
  let f (t : ℝ) := (1+∑ i, S.w i*S.K i*(4*t))*(2*t)
  have c : Continuous f := by unfold f; fun_prop
  have z : f 0 < ε := by simpa [f] using! ep
  filter_upwards [self_mem_nhdsWithin,
    (c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds z)]
    with t pt ht
  have p : 0 < t := pt
  intro x q low b s hs v hv hi
  have a : 0 ≤ 1+∑ i, S.w i*S.K i*(4*t) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (S.wp i) (S.kp i)) (by positivity))
  have r (k) := (q k).trans_le (hv k)
  have l : ‖v‖ ≤ f t := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg a (by positivity))).mpr
    intro k
    rw [norm_eq_abs,abs_of_pos (r k)]
    apply ((hi k).trans (S.zeroCloud q ((half_pos p).trans_le hs.1) k)).trans
    apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (S.wp i) (S.kp i))))) (q k).le).trans
    exact mul_le_mul_of_nonneg_left (low k) a
  exact (e (show v ∈ Metric.ball 0 ε by rw [Metric.mem_ball,dist_zero_right];exact l.trans_lt ht) r).2.1

end SpatialBarrier.Frame.ScaleData

end

/-! ### LocalRow -/

section

open Set Filter Topology Real
namespace SpatialBarrier.Frame.ScaleData

theorem movingBand {t : ℝ} {T : ℝ → ℝ} (ct : Tendsto T (𝓝[>] 0) (𝓝 t))
    {P : ℝ → ℝ → ℝ → Prop}
    (e : ∀ᶠ a : ℝ × ℝ × ℝ in 𝓝 (0,t,0), P a.1 a.2.1 a.2.2) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (T h), ∀ p ∈ Icc 0 h, P h z p := by
  obtain ⟨ε,ep,u⟩ := Metric.mem_nhds_iff.mp e
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds ep).filter_mono nhdsWithin_le_nhds,
    ct.eventually (Metric.ball_mem_nhds t ep)] with h hp he ht
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with z hz p ph
  apply u (show (h,z,p) ∈ Metric.ball (0,t,0) ε from ?_)
  simp only [Metric.mem_ball,Prod.dist_eq,dist_zero_right,norm_eq_abs,max_lt_iff]
  rw [abs_of_pos (show 0 < h from hp),abs_of_nonneg ph.1]
  exact ⟨he,hz,ph.2.trans_lt he⟩

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {t L H C y : ℝ} {v : ι → ℝ} {Y T : ℝ → ℝ}

theorem localRow (k : Fin n) (tp : 0 < t) (lp : 0 ≤ L)
    (bp : ∀ i, 0 < S.b i) (low : ∀ i, S.x i ≤ t) (cost : S.rowCross k y v L H t < C)
    (cy : ContinuousAt Y 0) (ey : Y 0 = y) (ct : Tendsto T (𝓝[>] 0) (𝓝 t)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (T h), ∀ p ∈ Icc 0 h,
      (∀ i, 0 < stepPoint S.x k (p*Y h) i ∧ stepPoint S.x k (p*Y h) i ≤ 2*t) ∧
      (∀ i, 0 < S.b i+p*v i) ∧
      ∀ q u, (S.input (stepPoint S.x k (p*Y h)) (fun i => S.b i+p*v i) q u).rowCross
        k (Y h) v L H z ≤ C := by
  apply movingBand ct
  let X := fun a : ℝ × ℝ × ℝ => stepPoint S.x k (a.2.2*Y a.1)
  let b := fun a : ℝ × ℝ × ℝ => fun i => S.b i+a.2.2*v i
  let o := ((0:ℝ),t,(0:ℝ))
  have j : ContinuousAt (fun a : ℝ × ℝ × ℝ => Y a.1) o := by
    exact ContinuousAt.comp (f := Prod.fst) (x := o) cy continuousAt_fst
  have cx : ContinuousAt X o := by
    unfold X stepPoint
    exact continuousAt_const.add ((continuousAt_snd.snd.mul j).smul continuousAt_const)
  have cb : Continuous b := by unfold b;fun_prop
  have tx : Tendsto X (𝓝 o) (𝓝 S.x) := by simpa [X,stepPoint,o] using! cx.tendsto
  have tb : Tendsto b (𝓝 o) (𝓝 S.b) := by simpa [b,o] using! cb.tendsto o
  have ty : Tendsto (fun a : ℝ × ℝ × ℝ => Y a.1) (𝓝 o) (𝓝 y) := by simpa [o,ey] using! j.tendsto
  have tz : Tendsto (fun a : ℝ × ℝ × ℝ => a.2.1) (𝓝 o) (𝓝 t) := continuousAt_snd.fst
  have p : ∀ᶠ a in 𝓝 o, ∀ i, X a i ∈ Ioo 0 (2*t) :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp tx i).eventually
      (Ioo_mem_nhds (S.pos i) (by linarith [low i]))
  have u : ∀ᶠ a in 𝓝 o, ∀ i, 0 < b a i :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp tb i).eventually (lt_mem_nhds (bp i))
  filter_upwards [p,u,S.nearCross k tp lp bp cost tx tb tz ty] with a pa ua ca
  exact ⟨fun i => ⟨(pa i).1,(pa i).2.le⟩,ua,ca⟩

end SpatialBarrier.Frame.ScaleData

end

/-! ### SecantScale -/

section

open Set Filter Topology Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D H M C y : ℝ} {Y T : ℝ → ℝ}

theorem secantScale (g : ValidPrice G L D H M) (tp : 0 < t) (small : 2*t < 1)
    (I : Finset (Fin n)) (k : Fin n) (v : ι → ℝ)
    (bp : ∀ i, 0 < S.b i) (low : ∀ i, S.x i ≤ t)
    (safe : S.SafeCloud G H t) (cost : S.rowCross k y v L H t < C)
    (dy : HasDerivAt Y y 0) (ct : Tendsto T (𝓝[>] 0) (𝓝 t)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      |deriv (fun z => S.actual G I z (stepPoint S.x k (Y h-Y 0))
          (fun i => S.b i+h*v i)) (T h) -
        deriv (fun z => S.actual G I z S.x S.b) (T h)| ≤ C*h := by
  let f := Function.update (slope Y 0) 0 y
  have c : ContinuousAt f 0 := continuousAt_update_same.mpr (hasDerivAt_iff_tendsto_slope.mp dy)
  have j := S.localRow k tp g.lp bp low cost c (by simp [f]) ct
  have w : ∀ᶠ z in 𝓝 t, t/2 < z ∧ z < 2*t ∧ 2*z < 1 :=
    (show ∀ᶠ z in 𝓝 t, t/2 < z from lt_mem_nhds (half_lt_self tp)).and
      ((show ∀ᶠ z in 𝓝 t, z < 2*t from gt_mem_nhds (by linarith)).and
        ((show ContinuousAt (fun z : ℝ => 2*z) t by fun_prop).eventually (gt_mem_nhds small)))
  filter_upwards [j,self_mem_nhdsWithin,ct.eventually (eventually_eventually_nhds.mpr w)] with h jh hp wh
  change 0 < h at hp
  let X := fun p : ℝ => stepPoint S.x k (p*f h)
  let b := fun p : ℝ => fun i => S.b i+p*v i
  have q (p) (ph : p ∈ Icc 0 h) : X p ∈ positiveCone (Fin n) :=
    fun i => ((jh.self_of_nhds p ph).1 i).1
  have u (p) (ph : p ∈ Icc 0 h) (i) : 0 < b p i := (jh.self_of_nhds p ph).2.1 i
  have p := (half_pos tp).trans wh.self_of_nhds.1
  have m := S.movingCross g p wh.self_of_nhds.2.2 I k (f h) v hp.le q u
    (by intro p r; simp only [X,stepPoint,add_mul,add_smul,add_assoc])
    (by intro p r i; unfold b;ring)
    (C := C) (H := H) (jh.mono fun z hz p ph => (hz p ph).2.2 _ _)
    (by
      filter_upwards [wh] with z hz p ph a ha
      exact safe (X p) (q p ph) (fun i => ((jh.self_of_nhds p ph).1 i).2) (b p) a
        ⟨hz.1.le.trans ha.1,ha.2.trans (by linarith [hz.2.1])⟩)
  have e : h*f h = Y h-Y 0 := by
    rw [show f h = slope Y 0 h from Function.update_of_ne hp.ne' _ _,slope_def_field,
      sub_zero,mul_div_cancel₀ _ hp.ne']
  have ex : X 0 = S.x := by simp [X,stepPoint]
  have eb : b 0 = S.b := by funext; simp [b]
  rw [ex,eb,sub_zero,show X h = stepPoint S.x k (Y h-Y 0) by unfold X;rw [e]] at m
  exact m

end SpatialBarrier.Frame.ScaleData

end
