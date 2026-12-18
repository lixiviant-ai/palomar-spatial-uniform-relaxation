module

/- Adapted from spatial-global-attractor, Spatial/Part12.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import SpatialRelaxation.SelectorTree
public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.SelectorDemand
public import SpatialRelaxation.SelectorSecants
public import SpatialRelaxation.SelectorHessian
public import SpatialRelaxation.SelectorPolicy
public import SpatialRelaxation.SelectorGain
public import SpatialRelaxation.SelectorRouting
public import SpatialRelaxation.SelectorExchange

@[expose] public section

/-! ### TerminalDrift -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {k : F}
    {p : E → ↥k.val} {u M : S → ℝ}

noncomputable def intoFlow (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u : S → ℝ) (j : A) (e : E) :=
  ∑ k : donors A F, N.singletonRates A u k.val e *
    ((projection A (N.dst e) j.val : ℝ) - if j.val = k.val then 1 else 0) * u k.val

omit [Fintype E] in
theorem intoOn {e : E} (h : N.fromDonor A F e) (u : S → ℝ) (j : A) :
    N.intoFlow A F u j e = N.flux u e * ((N.dst e j.val : ℝ) - (N.src e j.val : ℝ)) := by
  classical
  obtain ⟨k,h⟩ := h
  have b := j.property
  have c := congrFun h j.val
  simp only [projection,ite_eq_left b,unitCount,Pi.single_apply] at c
  unfold intoFlow
  rw [Finset.sum_eq_single k]
  · rw [mul_right_comm,N.singletonFlux A u ⟨k.val,(Finset.mem_filter.mp k.property).1⟩ e]
    simp only [atUnit,ite_eq_left h,mul_one,c,projection,ite_eq_left b]
    split <;> simp
  · intro i _ ne
    have t : projection A (N.src e) ≠ unitCount i.val := by
      intro z
      have s := congrFun (z.symm.trans h) i.val
      simp [unitCount,show i.val ≠ k.val from fun a => ne (Subtype.ext a)] at s
    simp [singletonRates,t]
  simp

omit [Fintype E] in
theorem intoOff {e : E} (h : ¬ N.fromDonor A F e) (u : S → ℝ) (j : A) :
    N.intoFlow A F u j e = 0 := by
  exact Finset.sum_eq_zero fun i _ => by
    simp [singletonRates,show projection A (N.src e) ≠ unitCount i.val from fun w => h ⟨i,w⟩]


theorem terminalColumn (up : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (N : Network S E) (n : ℕ) (i : ↥k.val) :
    ∑ e, N.intoFlow A F u i.val e =
      ∑ j : donors A F, N.donorMatrix A (donors A F) (N.singletonRates A u)
        (N.rateScale A M) n i.val.val j.val * u j.val := by
  have r := N.physicalRouting A (donors A F) up ub
  unfold intoFlow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [r.column n j.property,ite_eq_right ((Finset.mem_filter.mp j.property).2 k i.val i.property),
    sub_zero,arrowColumn,Finset.sum_mul]

end SpatialBarrier.Network

end

/-! ### RowLengths -/

section

namespace SpatialBarrier

theorem rowLengths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Q : ι → ι → ℝ) (off : ∀ i j, i ≠ j → 0 ≤ A i j)
    (p : ∀ i j, 0 ≤ Q i j)
    (inv : ∀ i j, ∑ k, Q i k * A k j = if i = j then -1 else 0) :
    ∃ L : ι → ℝ, (∀ i, 0 < L i) ∧ ∀ i, ∑ j, A i j * L j = -2 := by
  let B : Matrix ι ι ℝ := Matrix.of A
  let C : Matrix ι ι ℝ := Matrix.of Q
  have e : (-C)*B = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib,
      B,C,Matrix.of_apply,inv,Matrix.one_apply]
    split <;> norm_num
  have r (i j) : ∑ k, A i k * Q k j = if i = j then -1 else 0 := by
    have a := congrArg (fun Z : Matrix ι ι ℝ => Z i j) (mul_eq_one_comm.mp e)
    simp only [Matrix.mul_apply,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib,
      B,C,Matrix.of_apply,Matrix.one_apply] at a
    by_cases b : i = j
    · rw [ite_eq_left b] at a ⊢
      linarith only [a]
    rw [ite_eq_right b] at a ⊢
    linarith only [a]
  let L := fun i => ∑ j, Q i j * 2
  have eq (i) : ∑ j, A i j * L j = -2 := by
    simp only [L,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,r,ite_mul]
  have lp (i) : 0 ≤ L i := Finset.sum_nonneg fun j _ => mul_nonneg (p i j) (by norm_num)
  refine ⟨L,fun i => (lp i).lt_of_ne fun z => ?_,eq⟩
  have a : 0 ≤ ∑ j, A i j * L j := by
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases b : i = j
    · rw [← b,← z,mul_zero]
    exact mul_nonneg (off i j b) (lp j)
  linarith only [a,eq i]

end SpatialBarrier

end

/-! ### PhysicalLengths -/

section

open Filter Topology
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem Routed.metzler {r : S → E → ℝ} {d : ℝ} (h : N.Routed A D r d)
    (n : ℕ) (i j : S) (a : i ≠ j) : 0 ≤ N.donorMatrix A D r d n i j := by
  unfold donorMatrix drift
  rw [ite_eq_right a, sub_zero]
  exact mul_nonneg (zero_lt_one.trans h.large).le (h.nonneg _ _)

theorem physicalLengths {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) :
    ∃ L : S → ℝ, (∀ i, 0 < L i) ∧ ∀ᶠ v in 𝓝 u, ∀ i,
      ∑ j, N.donorMatrix A (donors A F) (N.singletonRates A v) (N.rateScale A M) n i j *
        L j ≤ -1 := by
  let T := donors A F
  let d := N.rateScale A M
  let B := fun v => N.donorMatrix A T (N.singletonRates A v) d n
  let Q := N.donorInverse A T (N.singletonRates A u) d n
  have h := N.physicalRouting A T p ub
  have m := h.mixed (completionEscape c)
  have dp : 0 < d := zero_lt_one.trans h.large
  have pos (i j) : 0 ≤ Q i j := by
    let b := fun l => if i = l then (1:ℝ) else 0
    have bp (l) : 0 ≤ b l := by unfold b; split <;> norm_num
    exact div_nonneg ((m.solve n b bp).2 j) dp.le
  obtain ⟨L,lp,eq⟩ := rowLengths (B u) Q (h.metzler n) pos (m.resolvent dp n)
  refine ⟨L,lp,eventually_all.mpr fun i => ?_⟩
  have smooth : ContinuousAt B u := (matrixSmooth T p ub n).continuousAt
  have a : ContinuousAt (fun v => ∑ j, B v i j * L j) u := by
    have a : Continuous (fun R : S → S → ℝ => ∑ j, R i j * L j) := by fun_prop
    exact a.continuousAt.comp smooth
  exact a.eventually (ge_mem_nhds ((eq i).trans_lt (by norm_num : (-2:ℝ) < -1)))

end SpatialBarrier.Network

end

/-! ### CapableRow -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

noncomputable def capableRow (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (k : F) : Finset S := by
  classical
  exact (donors A F).filter fun i => N.reachesGroup A F i k

noncomputable def faceMatrix (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) :=
  N.donorMatrix A (donors A F) (N.singletonRates A u) (N.rateScale A M) n

noncomputable def rowOutput (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (k : F) (i : S) :=
  ∑ l, tag A F l k * N.faceMatrix A F u M n l i

theorem capableColumn {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (k : F) (i : S) (b : i ∈ donors A F) :
    ∑ j ∈ N.capableRow A F k, N.faceYield A F u M n j k * N.faceMatrix A F u M n j i =
      -N.rowOutput A F u M n k i := by
  classical
  let T := donors A F
  let B := N.faceMatrix A F u M n
  let Q := N.donorInverse A T (N.singletonRates A u) (N.rateScale A M) n
  let f := N.rowOutput A F u M n k
  have h (a) (m : a ∈ T) : ∑ j ∈ T, Q a j * B j i = if a = i then -1 else 0 :=
    (physicalInverse c p ub n).2.2 a m i
  have eq : ∑ j ∈ T, (∑ a ∈ T, f a * Q a j) * B j i = -f i := by
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a ∈ T, f a * (if a = i then -1 else 0) := by
        refine Finset.sum_congr rfl fun a m => ?_
        rw [← Finset.mul_sum,h a m]
      _ = _ := by simp [mul_ite,show i ∈ T from b]
  refine Eq.trans (Finset.sum_subset (s₂ := T) (Finset.filter_subset _ _) ?_) eq
  intro j m t
  have a : ¬ N.reachesGroup A F j k := fun w => t (Finset.mem_filter.mpr ⟨m,w⟩)
  rw [(yieldSupport c p ub n m k).2 a,zero_mul]

end SpatialBarrier.Network

end

/-! ### CommonPrice -/

section

open Real
namespace SpatialBarrier.Frame
variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem commonPrice {m a b U V R M B L s t : ℝ} (I : Finset (Fin n)) (k : Fin n) (d : ℝ)
    (mp : 0 ≤ m) (mm : m ≤ M) (ap : 0 ≤ a) (bp : 0 ≤ b)
    (h : 0 ≤ B) (rp : 0 ≤ R) (lp : 0 ≤ L) (osc : |log t-log s| ≤ L) (u : U+4*L ≤ B) (v : V+4*L ≤ B) :
    (a-b)*(m*localPrice I k d s) ≤ proxyValue (localPrice I k d t) m a b U V R +
      (a+b)*(M*B+R) := by
  have delta : |localPrice I k d t-localPrice I k d s| ≤ 4*L := by
    unfold localPrice
    split
    · rw [show -log d+4*(-log t)*1-(-log d+4*(-log s)*1) = -(4*(log t-log s)) by ring,
        abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact mul_le_mul_of_nonneg_left osc (by norm_num)
    simpa using! mul_nonneg (by norm_num : (0:ℝ) ≤ 4) lp
  obtain ⟨lo,hi⟩ := abs_le.mp delta
  have ma : m*(localPrice I k d s-localPrice I k d t+U) ≤ M*B+R := by
    exact (mul_le_mul_of_nonneg_left (by linarith : localPrice I k d s-localPrice I k d t+U ≤ B) mp).trans
      ((mul_le_mul_of_nonneg_right mm h).trans (le_add_of_nonneg_right rp))
  have mb : m*(localPrice I k d t-localPrice I k d s+V) ≤ M*B :=
    (mul_le_mul_of_nonneg_left (by linarith : localPrice I k d t-localPrice I k d s+V ≤ B) mp).trans
      (mul_le_mul_of_nonneg_right mm h)
  unfold proxyValue
  linarith only [mul_le_mul_of_nonneg_left ma ap,mul_le_mul_of_nonneg_left mb bp]

end SpatialBarrier.Frame

end

/-! ### CommonArrow -/

section

open Real
namespace SpatialBarrier.Frame.ScaleData
variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)

noncomputable def commonArrow (I : Finset (Fin n)) (s : ℝ) (e : HighArrow n ι) :=
  (∑ k, (e.gain k-e.loss k)*(e.m k*localPrice I k (e.d k) s)) +
    ∑ i, S.w i*((e.input i-e.output i)*(e.m (S.slot i)*
      localPrice I (S.slot i) (e.d (S.slot i)) s))

noncomputable def totalCoeff (e : HighArrow n ι) :=
  (∑ k, (e.gain k+e.loss k)) + ∑ i, S.w i*(e.input i+e.output i)

theorem commonBound (I : Finset (Fin n)) (e : HighArrow n ι) {s t M U W V B L : ℝ}
    (mp : ∀ k, 0 ≤ e.m k) (mm : ∀ k, e.m k ≤ M)
    (term : ∀ k, 0 ≤ e.gain k ∧ 0 ≤ e.loss k)
    (don : ∀ i, 0 ≤ e.input i ∧ 0 ≤ e.output i)
    (h : 0 ≤ B) (rp : 0 ≤ e.R) (lp : 0 ≤ L) (osc : |log t-log s| ≤ L)
    (u : U+4*L ≤ B) (w : W+4*L ≤ B) (v : V+4*L ≤ B) :
    S.commonArrow I s e ≤ S.pricedArrow I t U W V e + S.totalCoeff e*(M*B+e.R) := by
  unfold commonArrow pricedArrow totalCoeff
  rw [add_mul,add_add_add_comm _ _ ((∑ k, (e.gain k+e.loss k)) * _),
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · exact commonPrice I k _ (mp k) (mm k) (term k).1 (term k).2 h rp lp osc u v
  rw [mul_assoc (S.w i), ← mul_add]
  exact mul_le_mul_of_nonneg_left (commonPrice I _ _ (mp _) (mm _) (don i).1 (don i).2
    h rp lp osc w v) (S.wp i)

end SpatialBarrier.Frame.ScaleData

end

/-! ### CommonPhysical -/

section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype ι] {n : ℕ} (N : Network S E)

noncomputable def direct (e : E) (u : S → ℝ) (j : S) (p : ℝ) :=
  N.flux u e*((N.dst e j : ℝ)-N.src e j)*p

theorem commonPhysical (P : ScaleData n ι) (A : Finset S) (u : Fin n → S → ℝ)
    (i : Fin n → S) (p : Fin n → ℝ) (o : ι → S) (e : E) (d : Fin n → ℝ)
    (I : Finset (Fin n)) (s R : ℝ) {D : Fin n → Type*} [∀ k, Fintype (D k)]
    (a : (Σ k, D k) ≃ ι) (slot : ∀ k j, P.slot (a ⟨k,j⟩) = k) :
    P.commonArrow I s (N.sampledArrow P A u i p o e d R) =
      (∑ k, N.direct e (u k) (i k) (localPrice I k (d k) s)/p k) +
      ∑ k, ∑ j, P.w (a ⟨k,j⟩)*N.direct e (u k) (o (a ⟨k,j⟩)) (localPrice I k (d k) s) := by
  unfold ScaleData.commonArrow
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sampledArrow,direct]
    rw [← N.factorFlux A e (u k)]
    ring
  rw [← Equiv.sum_comp a, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [sampledArrow,direct,slot]
  rw [← N.factorFlux A e (u k)]
  ring

end SpatialBarrier.Network

end

/-! ### PhysicalMean -/

section

open SpatialBarrier.Frame SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype ι] {n : ℕ} [NeZero n] (N : Network S E)
    {D B : Fin n → Type*} [∀ k, Fintype (D k)] [∀ k, Fintype (B k)]

theorem physicalMean (A : Finset S) (u : Fin n → S → ℝ) (e : E) (o : ι → S)
    (i : ∀ k, B k → S) (a : (Σ k, D k) ≃ ι) (d : Fin n → ℝ) (I : Finset (Fin n)) (s R : ℝ)
    (p : Perm (Fin n) → ∀ k, FinLaw (B k)) (pos : ∀ σ k b, 0 < (p σ k).w b)
    (P : Perm (Fin n) → (∀ k, B k) → ScaleData n ι) (w : ∀ k, Fin n → D k → ℝ)
    (slot : ∀ σ x k j, (P σ x).slot (a ⟨k,j⟩) = k)
    (weight : ∀ σ x k j, (P σ x).w (a ⟨k,j⟩) = w k (σ k) j) :
    (uniform (Perm (Fin n))).avg (fun σ => (independent (p σ)).avg (fun x =>
      (P σ x).commonArrow I s (N.sampledArrow (P σ x) A (u ∘ σ)
        (fun k => i k (x k)) (fun k => (p σ k).w (x k)) o e d R))) =
      (uniform (Fin n)).avg (fun l => ∑ k,
        ((∑ b, N.direct e (u l) (i k b) (localPrice I k (d k) s)) +
         ∑ j, w k l j*N.direct e (u l) (o (a ⟨k,j⟩)) (localPrice I k (d k) s))) := by
  refine Eq.trans ?_ (assignmentLaw p pos
    (fun k l b => N.direct e (u l) (i k b) (localPrice I k (d k) s))
    (fun k l => ∑ j, w k l j*N.direct e (u l) (o (a ⟨k,j⟩)) (localPrice I k (d k) s)))
  apply congrArg (uniform (Perm (Fin n))).avg
  funext σ
  apply congrArg (independent (p σ)).avg
  funext x
  rw [N.commonPhysical _ _ _ _ _ _ _ _ _ _ _ a (slot σ x)]
  simp only [weight, Function.comp_apply]

end SpatialBarrier.Network

end

/-! ### RowPriceSum -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ} {Y : A → F → ℕ}

theorem tagSum (k : F) (f : S → ℝ) :
    ∑ i, tag A F i k * f i = ∑ j : k.val, f j.val.val := by
  classical
  have t (i : S) : tag A F i k * f i =
      ∑ j : k.val, if j.val.val = i then f i else 0 := by
    by_cases b : ∃ j ∈ k.val, Subtype.val j = i
    · rw [tag,ite_eq_left b,one_mul]
      obtain ⟨j,m,rfl⟩ := b
      rw [Finset.sum_eq_single (⟨j,m⟩ : k.val)]
      · simp
      · exact fun a _ ne => ite_eq_right fun e => ne (Subtype.ext (Subtype.ext e))
      simp
    rw [tag,ite_eq_right b,zero_mul]
    exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun e => b ⟨_,j.property,e⟩).symm
  simp_rw [t]
  rw [Finset.sum_comm]
  simp

theorem rowPriceSum
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (f : S → ℝ) :
    ∑ i, N.linkCoeff A F u M n k i * f i =
      (∑ j : k.val, f j.val.val) + ∑ j : N.capableRow A F k,
        N.faceYield A F u M n j.val k * f j.val := by
  classical
  have d : (∑ j : N.capableRow A F k, N.faceYield A F u M n j.val k * f j.val) =
      ∑ i, if i ∈ N.capableRow A F k then N.faceYield A F u M n i k * f i else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_attach _ (fun i => N.faceYield A F u M n i k * f i)
  rw [← tagSum k f,d,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases b : i ∈ donors A F
  · rw [linkCoeff,ite_eq_left b,tagOff i b,zero_mul,zero_add]
    by_cases r : N.reachesGroup A F i k
    · rw [ite_eq_left (show i ∈ N.capableRow A F k from Finset.mem_filter.mpr ⟨b,r⟩)]
    rw [(yieldSupport c p ub n b k (N := N)).2 r,zero_mul,ite_self]
  simp [linkCoeff,capableRow,b]

end SpatialBarrier.Network

end

/-! ### TraceHighDrift -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

noncomputable def linkDrift (N : Network S E) (A : Finset S) (r : S → ℕ)
    (u : S → ℝ) (i : S) : ℝ := by
  classical
  exact ∑ e, if projection A (N.src e) ∈ N.linkage A r then
    N.flux u e * ((N.dst e i : ℝ) - N.src e i) else 0

noncomputable def linkDonor (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M : S → ℝ) (n : ℕ) (k : F) :=
  ∑ i : N.capableRow A F k, N.faceYield A F u M n i.val k * N.linkDrift A r u i.val

theorem Balanced.driftPair (h : N.Balanced q) (u z : S → ℝ)
    (hz : ∀ i, i ∉ A → z i = 0) (r : S → ℕ) :
    (∑ i, z i * N.linkDrift A r u i) = ∑ e, N.flux u e *
      (N.linkExtend A r z (N.dst e) - N.linkExtend A r z (N.src e)) := by
  classical
  simp only [linkDrift,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases b : projection A (N.src e) ∈ N.linkage A r
  · simp only [linkExtend,ite_eq_left b,ite_eq_left ((h.linkClosed A r e).mp b),charge,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases m : i ∈ A
    · simp only [projection,ite_eq_left m]
      ring
    simp [hz i m]
  simp [linkExtend,b,mt (h.linkClosed A r e).mpr b]

theorem Balanced.driftField (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) (k : F) :
    (∑ j : k.val, N.linkDrift A r u j.val.val) + N.linkDonor A r F u M n k =
      N.linkField A r F u M n k := by
  classical
  rw [linkDonor,← rowPriceSum c p ub n k _,h.fullField fam c cut s high free p ub n k]
  apply h.driftPair
  intro i out
  have w : i ∉ donors A F := fun b => out (Finset.mem_filter.mp b).1
  rw [linkCoeff,ite_eq_right w,tag]
  apply ite_eq_right
  rintro ⟨j,_,rfl⟩
  exact out j.property

end SpatialBarrier.Network

end

/-! ### LinkReassembly -/

section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q : S → ℝ} {F : Finset (Finset A)} {r : S → ℕ}

noncomputable def unitDrift (N : Network S E) (A : Finset S) (u : S → ℝ) (j i : S) :=
  N.arrowColumn A i (N.singletonRates A u i) j * u i

noncomputable def upperDrift (N : Network S E) (A : Finset S) (r : S → ℕ)
    (u : S → ℝ) (j : S) :=
  ∑ e ∈ N.linkHigh A r, N.flux u e * ((N.dst e j : ℝ) - N.src e j)

theorem Balanced.linkReassembly (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (u : S → ℝ) (j : A) :
    N.linkDrift A r u j.val = N.upperDrift A r u j.val +
      ∑ i : donors A F, if unitCount i.val ∈ N.linkage A r then N.unitDrift A u j.val i.val else 0 := by
  classical
  have pull (p : Prop) [Decidable p] (f : E → ℝ) :
      (if p then ∑ e, f e else 0) = ∑ e, if p then f e else 0 := by
    by_cases z : p <;> simp [z]
  have a (e : E) :
      (∑ i : donors A F, if unitCount i.val ∈ N.linkage A r then
        N.singletonRates A u i.val e * ((projection A (N.dst e) j.val : ℝ) -
          if j.val = i.val then 1 else 0) * u i.val else 0) =
      if projection A (N.src e) ∈ N.linkage A r then N.intoFlow A F u j e else 0 := by
    have pull' (p : Prop) [Decidable p] (f : donors A F → ℝ) :
        (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
      by_cases z : p <;> simp [z]
    rw [intoFlow,pull']
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases z : projection A (N.src e) = unitCount i.val
    · rw [z]
    simp [singletonRates,z]
  simp only [linkDrift,upperDrift,linkHigh,Finset.sum_filter,unitDrift,
    arrowColumn,Finset.sum_mul,pull]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [a]
  by_cases z : projection A (N.src e) ∈ N.linkage A r
  · rw [ite_eq_left z,ite_eq_left z]
    by_cases b : 2 ≤ ∑ i ∈ A, N.src e i
    · have off : ¬ N.fromDonor A F e := by
        rintro ⟨i,w⟩
        rw [donorSingle w] at b
        omega
      rw [ite_eq_left ⟨z,b⟩,intoOff off,add_zero]
    obtain ⟨i,m,_,w⟩ := h.lowDonor fam cut s high free (memLinkage.mp z)
      (by rwa [projectedDegree])
    rw [ite_eq_right (fun t => b t.2),zero_add,intoOn (show N.fromDonor A F e from ⟨⟨i,m⟩,w⟩)]
  simp [z]

end SpatialBarrier.Network

end

/-! ### HighPartition -/

section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q : S → ℝ}

noncomputable def highClasses (N : Network S E) (A : Finset S) : Finset (Finset (S → ℕ)) := by
  classical
  exact (N.highSources A).image fun e => N.linkage A (projection A (N.src e))

theorem highWitness (C : N.highClasses A) :
    ∃ r : S → ℕ, (∀ i, i ∉ A → r i = 0) ∧ 2 ≤ ∑ i ∈ A, r i ∧ N.linkage A r = C.val := by
  obtain ⟨e,he,w⟩ := Finset.mem_image.mp C.property
  refine ⟨projection A (N.src e),fun i h => by simp [projection,h],?_,w⟩
  rw [Finset.sum_congr rfl (show ∀ x ∈ A, projection A (N.src e) x = N.src e x
    from fun x a => by simp [projection,a])]
  exact (Finset.mem_filter.mp he).2

noncomputable def highRoot (C : N.highClasses A) := (highWitness C).choose

theorem Balanced.highPartition (h : N.Balanced q) (A : Finset S) (f : E → ℝ) :
    ∑ e ∈ N.highSources A, f e =
      ∑ C : N.highClasses A, ∑ e ∈ N.linkHigh A (highRoot C), f e := by
  classical
  rw [highSources,Finset.sum_filter]
  simp only [linkHigh,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases big : 2 ≤ ∑ i ∈ A, N.src e i
  · let r := projection A (N.src e)
    let D : N.highClasses A := ⟨N.linkage A r,
      Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩,rfl⟩⟩
    have eq (C : N.highClasses A) : N.linkage A (highRoot C) = C.val :=
      (highWitness C).choose_spec.2.2
    rw [Finset.sum_eq_single D]
    · rw [eq D,ite_eq_left big,ite_eq_left ⟨memLinkage.mpr .refl,big⟩]
    · intro C _ ne
      refine ite_eq_right fun z => ne (Subtype.ext ?_)
      have l := memLinkage.mp z.1
      rw [← eq C]
      ext x
      rw [memLinkage,show D.val = N.linkage A r from rfl,memLinkage]
      exact ⟨fun t => (h.linkSymm l).trans t,fun t => l.trans t⟩
    simp
  simp [big]

end SpatialBarrier.Network

end

/-! ### ColumnAllocation -/

section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q : S → ℝ} {F : Finset (Finset A)}

def captured (D : Finset ↥(N.highClasses A)) (i : S) : Prop :=
  ∃ C ∈ D, unitCount i ∈ N.linkage A (highRoot C)

theorem Balanced.captureOnce (h : N.Balanced q) (D : Finset ↥(N.highClasses A))
    (i : S) (z : ℝ) [Decidable (captured D i)] :
    (∑ C ∈ D, if unitCount i ∈ N.linkage A (highRoot C) then z else 0) =
      if captured D i then z else 0 := by
  classical
  by_cases b : captured D i
  · rw [ite_eq_left b]
    obtain ⟨C,m,w⟩ := b
    rw [Finset.sum_eq_single_of_mem C m,ite_eq_left w]
    intro B _ ne
    refine ite_eq_right fun t => ne (Subtype.ext ?_)
    rw [← (highWitness B).choose_spec.2.2,← (highWitness C).choose_spec.2.2]
    have a := (memLinkage.mp t).trans (h.linkSymm (memLinkage.mp w))
    ext x
    rw [memLinkage,memLinkage]
    exact ⟨fun p => (h.linkSymm a).trans p,fun p => a.trans p⟩
  rw [ite_eq_right b]
  exact Finset.sum_eq_zero fun C m => ite_eq_right fun t => b ⟨C,m,t⟩

noncomputable def allocated (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (D : Finset ↥(N.highClasses A)) (u : S → ℝ) (j : S) : ℝ := by
  classical
  exact (∑ C : N.highClasses A, if C ∈ D then N.linkDrift A (highRoot C) u j
      else N.upperDrift A (highRoot C) u j) +
    ∑ i : donors A F, if captured D i.val then 0 else N.unitDrift A u j i.val

theorem Balanced.allocate (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (D : Finset ↥(N.highClasses A))
    (free : ∀ C ∈ D, ∀ x, N.linked A (highRoot C) x → 2 ≤ ∑ k ∈ A, x k →
      ∀ j, 0 < x j → ¬ N.Marked A j)
    (u : S → ℝ) (j : A) :
    N.allocated A F D u j.val = (∑ e ∈ N.highSources A, N.flux u e *
      ((N.dst e j.val : ℝ) - N.src e j.val)) +
      ∑ i : donors A F, N.unitDrift A u j.val i.val := by
  classical
  let f := fun (C : N.highClasses A) (i : donors A F) =>
    if unitCount i.val ∈ N.linkage A (highRoot C) then N.unitDrift A u j.val i.val else 0
  have step (C : N.highClasses A) :
      (if C ∈ D then N.linkDrift A (highRoot C) u j.val
        else N.upperDrift A (highRoot C) u j.val) = N.upperDrift A (highRoot C) u j.val +
          (if C ∈ D then ∑ i, f C i else 0) := by
    by_cases b : C ∈ D
    · rw [ite_eq_left b,ite_eq_left b]
      exact h.linkReassembly fam cut (highWitness C).choose_spec.1
        (highWitness C).choose_spec.2.1 (free C b) u j
    simp [b]
  unfold allocated
  simp_rw [step]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,add_assoc,h.highPartition]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [h.captureOnce]
  split <;> simp

end SpatialBarrier.Network

end

/-! ### DonorDriftExact -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {k : F}
    {p : E → ↥k.val} {u M : S → ℝ}

theorem exactDonorField (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (j : donors A F) :
    N.field u j.val =
      (∑ k : donors A F, N.donorMatrix A (donors A F) (N.singletonRates A u)
        (N.rateScale A M) n j.val k.val * u k.val) + N.extraInput A F u M n j +
      ∑ e ∈ N.highSources A, N.flux u e * ((N.dst e j.val : ℝ) - N.src e j.val) := by
  classical
  rw [extraInput,← add_assoc,← unaryColumn (fun i _ => up i) ub N n j]
  unfold field extraSources highSources
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases d : N.fromDonor A F e
  · obtain ⟨l,w⟩ := d
    rw [unaryOn (show N.fromDonor A F e from ⟨l,w⟩),donorSingle w,
      ite_eq_right (show ¬ (2:ℕ) ≤ 1 by decide),ite_eq_right (fun a => a.2.2 ⟨l,w⟩),add_zero,add_zero]
  rw [unaryOff d,zero_add]
  by_cases b : 2 ≤ ∑ i ∈ A, N.src e i
  · rw [ite_eq_left b,ite_eq_right (fun a => a.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)),zero_add]
  rw [ite_eq_right b,add_zero]
  by_cases h : touches A (N.src e)
  · have t : e ∈ N.extraSources A F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,
      fun a => b (Finset.mem_filter.mp a).2,d⟩
    obtain ⟨k,i,ik,w⟩ := extraSourceTerminal t
    have a := congrFun w j.val
    simp [projection,(Finset.mem_filter.mp j.property).1,unitCount,
      Ne.symm ((Finset.mem_filter.mp j.property).2 k i ik)] at a
    rw [ite_eq_left ⟨h,by simpa using! b,d⟩,a,Nat.cast_zero,sub_zero]
  have a : N.dst e j.val = 0 := by
    by_contra ne
    exact h ((cut e).mpr ⟨_,(Finset.mem_filter.mp j.property).1,ne⟩)
  have w : N.src e j.val = 0 := by
    by_contra ne
    exact h ⟨_,(Finset.mem_filter.mp j.property).1,ne⟩
  simp [h,a,w]

end SpatialBarrier.Network

end

/-! ### ResidualField -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {k : F}
    {p : E → ↥k.val} {u M : S → ℝ}


theorem Picks.residualField (pick : N.Picks A k.val p) (up : ∀ i, 0 < u i)
    (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) (i : ↥k.val) :
    (∑ j : donors A F, N.donorMatrix A (donors A F) (N.singletonRates A u)
        (N.rateScale A M) n i.val.val j.val * u j.val) +
      (∑ e ∈ N.highSources A, N.flux u e *
        ((N.dst e i.val.val : ℝ) - (N.src e i.val.val : ℝ))) ≤
        N.field u i.val.val - N.exchangeDrift A k.val p u i := by
  classical
  rw [← terminalColumn (fun j _ => up j) ub N n i,exchangeSum,le_sub_iff_add_le,
    highSources,Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib,field]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h : ∃ j : ↥k.val, projection A (N.src e) = unitCount j.val.val
  · have c := pick.pickEstimate up i e h
    obtain ⟨j,h⟩ := h
    have off : ¬ N.fromDonor A F e := by
      rintro ⟨l,w⟩
      have z := congrFun (h.symm.trans w) j.val.val
      simp [unitCount,(Finset.mem_filter.mp l.property).2 k j.val j.property] at z
    have one : ∑ x ∈ A, N.src e x = 1 := by
      rw [Finset.sum_congr rfl (show ∀ x ∈ A, N.src e x = unitCount j.val.val x
        from fun x a => by simpa [projection,a] using! congrFun h x)]
      simp [unitCount,Pi.single_apply,j.val.property]
    rw [intoOff off,one,ite_eq_right (show ¬ (2 : ℕ) ≤ 1 by decide),zero_add,zero_add]
    exact c
  have zero : N.pickFlow A k.val p u i e = 0 := by
    have t (j : ↥k.val) : N.singletonRates A u j.val.val e = 0 := by
      simp [singletonRates,show projection A (N.src e) ≠ unitCount j.val.val from fun b => h ⟨j,b⟩]
    simp [pickFlow,t]
  rw [zero,add_zero]
  by_cases d : N.fromDonor A F e
  · rw [intoOn d,donorSingle d.choose_spec,ite_eq_right (by decide),add_zero]
  rw [intoOff d,zero_add]
  split
  · exact le_rfl
  rename_i sm
  have w : N.src e i.val.val = 0 := by
    by_contra ne
    apply h
    refine ⟨i,lowUnit (A := A) (a := projection A (N.src e)) (j := i.val.val)
      (fun x a => by simp [projection,a]) ?_ ?_⟩
    · rwa [Finset.sum_congr rfl (show ∀ x ∈ A, projection A (N.src e) x = N.src e x
        from fun x a => by simp [projection,a])]
    simpa [projection,i.val.property] using! Nat.pos_of_ne_zero ne
  rw [w,Nat.cast_zero,sub_zero]
  exact mul_nonneg (N.fluxPos up e).le (by positivity)

end SpatialBarrier.Network

end

/-! ### PaidUnit -/

section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q u M : S → ℝ} {F : Finset (Finset A)}
    {k : F} {p : E → ↥k.val}
    (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (D : Finset ↥(N.highClasses A))
    (free : ∀ C ∈ D, ∀ x, N.linked A (highRoot C) x → 2 ≤ ∑ k ∈ A, x k →
      ∀ j, 0 < x j → ¬ N.Marked A j)
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)


noncomputable def paidUnit (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (i : S) (j : S) := N.faceMatrix A F u M n j i * u i

noncomputable def remainingField (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (D : Finset ↥(N.highClasses A)) (u M : S → ℝ) (n : ℕ) (j : S) : ℝ := by
  classical
  exact ∑ i : donors A F, if captured D i.val then 0 else N.paidUnit A F u M n i.val j

noncomputable def signedPart (N : Network S E) (A : Finset S) (D : Finset ↥(N.highClasses A))
    (u : S → ℝ) (j : S) : ℝ := by
  classical
  exact ∑ C : N.highClasses A, if C ∈ D then N.linkDrift A (highRoot C) u j
      else N.upperDrift A (highRoot C) u j

include cut free up ub in
theorem remainingIdentity (n : ℕ) (j : S) (F : Finset (Finset A)) :
    N.allocated A F D u j = N.signedPart A D u j + N.remainingField A F D u M n j +
      ∑ i : donors A F, if j = i.val then N.diagonalLoss A F u M n i else 0 := by
  classical
  unfold allocated signedPart remainingField
  rw [add_assoc,← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases b : captured D i.val
  · have off : ¬ N.controlledDonor A (donors A F) i.val := by
      obtain ⟨C,m,w⟩ := b
      exact fun t => (memLinkage.mp w).unmarked cut (free C m) t.2
    simp [b,diagonalLoss,toll,mixedShift,off]
  have r := N.physicalRouting A (donors A F) (fun i _ => up i) ub
  rw [ite_eq_right b,ite_eq_right b,paidUnit,faceMatrix,r.column n i.property,unitDrift,diagonalLoss]
  split <;> ring

end SpatialBarrier.Network

end

/-! ### AllocatedField -/

section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q u M : S → ℝ} {F : Finset (Finset A)}
    {k : F} {p : E → ↥k.val}
    (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (D : Finset ↥(N.highClasses A))
    (free : ∀ C ∈ D, ∀ x, N.linked A (highRoot C) x → 2 ≤ ∑ k ∈ A, x k →
      ∀ j, 0 < x j → ¬ N.Marked A j)
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)

include h fam cut free up ub

theorem Balanced.allocateTerminal (pick : N.Picks A k.val p) (i : ↥k.val) :
    N.allocated A F D u i.val.val ≤ N.field u i.val.val - N.exchangeDrift A k.val p u i := by
  rw [h.allocate fam cut D free u i.val,add_comm]
  have z := pick.residualField up ub 0 i
  rw [← terminalColumn (fun j _ => up j) ub N 0 i] at z
  unfold intoFlow at z
  rw [Finset.sum_comm] at z
  simpa only [unitDrift,arrowColumn,Finset.sum_mul] using! z

theorem Balanced.allocateDonor (j : donors A F) :
    N.field u j.val = N.allocated A F D u j.val +
      ∑ e ∈ N.extraSources A F, N.flux u e * (N.dst e j.val : ℝ) := by
  let a : A := ⟨j.val,(Finset.mem_filter.mp j.property).1⟩
  rw [exactDonorField cut up ub 0 j,extraInput,← add_assoc,
    ← unaryColumn (fun i _ => up i) ub N 0 j,h.allocate fam cut D free u a]
  unfold unaryFlow
  rw [Finset.sum_comm]
  simp only [unitDrift,arrowColumn,Finset.sum_mul,a]
  ring

end SpatialBarrier.Network

end

/-! ### SignedAllocation -/

section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q u M : S → ℝ} {F : Finset (Finset A)}
    {k : F} {p : E → ↥k.val}
    (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (D : Finset ↥(N.highClasses A))
    (free : ∀ C ∈ D, ∀ x, N.linked A (highRoot C) x → 2 ≤ ∑ k ∈ A, x k →
      ∀ j, 0 < x j → ¬ N.Marked A j)
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)

include h fam cut free up ub

theorem Balanced.signedTerminal (n : ℕ) (pick : N.Picks A k.val p) (i : ↥k.val) :
    N.signedPart A D u i.val.val + N.remainingField A F D u M n i.val.val ≤
      N.field u i.val.val - N.exchangeDrift A k.val p u i := by
  have z := h.allocateTerminal fam cut D free up ub pick i
  rw [remainingIdentity cut D free up ub n] at z
  have ne (j : donors A F) : i.val.val ≠ j.val :=
    (Finset.mem_filter.mp j.property).2 k i.val i.property
  simpa only [ne,ite_false,Finset.sum_const_zero,add_zero] using! z

theorem Balanced.signedDonor (n : ℕ) (j : donors A F) :
    N.field u j.val = N.signedPart A D u j.val + N.remainingField A F D u M n j.val +
      N.extraInput A F u M n j := by
  rw [h.allocateDonor fam cut D free up ub j,remainingIdentity cut D free up ub n,extraInput,
    add_assoc,Finset.sum_eq_single j,ite_eq_left rfl]
  · intro i _ ne
    exact ite_eq_right (fun t => ne (Subtype.ext t.symm))
  simp

end SpatialBarrier.Network

end

/-! ### EntryBounded -/

section

open Real Filter Topology Set Metric SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {U : Set X} {f : X → ℝ}

theorem interiorJet (k : IsCompact U) (a : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (R : ℝ) :
    ∃ M ≥ (0:ℝ), ∀ x ∈ interior U, ∀ v w : X, ‖v‖ ≤ R → ‖w‖ ≤ R →
      JetBound f x v w 1 M := by
  let K := U ×ˢ (closedBall (0:X) R ×ˢ closedBall (0:X) R)
  have compact : IsCompact K := k.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let cost := fun p : X × X × X => max (max |f p.1| |fderiv ℝ f p.1 p.2.1|)
    (max |fderiv ℝ f p.1 p.2.2| |fderiv ℝ (fderiv ℝ f) p.1 p.2.1 p.2.2|)
  have cc : ContinuousOn cost K := by
    intro p hp
    have c : ContDiffAt ℝ 1 (fderiv ℝ f) p.1 := (a _ hp.1).fderiv_right (by decide)
    have d : ContinuousAt (fun y : X × X × X => fderiv ℝ f y.1) p :=
      c.continuousAt.comp continuousAt_fst
    have e : ContinuousAt (fun y : X × X × X => fderiv ℝ (fderiv ℝ f) y.1) p :=
      (c.continuousAt_fderiv one_ne_zero).comp continuousAt_fst
    have l : ContinuousAt (fun y : X × X × X => y.2.1) p := by fun_prop
    have r : ContinuousAt (fun y : X × X × X => y.2.2) p := by fun_prop
    apply ContinuousAt.continuousWithinAt
    exact ((((a _ hp.1).continuousAt.comp continuousAt_fst).abs.max (d.clm_apply l).abs).max
      ((d.clm_apply r).abs.max ((e.clm_apply l).clm_apply r).abs))
  obtain ⟨M,b⟩ := compact.exists_bound_of_continuousOn cc
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro x h v w hv hw
  have y := b (x,v,w) ⟨interior_subset h,by simpa using! hv,by simpa using! hw⟩
  rw [Real.norm_eq_abs] at y
  have p := (le_abs_self _).trans (y.trans (le_abs_self _))
  simp only [cost,max_le_iff] at p
  refine ⟨?_,by simpa only [one_mul] using! p.1.1,by simpa only [one_mul] using! p.1.2,
    by simpa only [one_mul] using! p.2.1,by simpa only [one_mul] using! p.2.2⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
  exact a _ hy

theorem interiorFamily {J : Type*} [Fintype J] (k : IsCompact U) (F : J → X → ℝ)
    (a : ∀ j x, x ∈ U → ContDiffAt ℝ ∞ (F j) x) (R : ℝ) :
    ∃ M ≥ (0:ℝ), ∀ x ∈ interior U, ∀ v w : X, ‖v‖ ≤ R → ‖w‖ ≤ R →
      ∀ j, JetBound (F j) x v w 1 M := by
  choose m p h using fun j => interiorJet k (a j) R
  exact ⟨∑ i, m i,Finset.sum_nonneg fun j _ => p j,fun x hx v w g q j =>
    (h j x hx v w g q).enlarge (Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ j))⟩

end SpatialBarrier.Entry

end

/-! ### EntryArc -/

section

open Real Filter Topology SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v w : X} {f : X → ℝ} {V : ℝ}

theorem lineAt (f : X → ℝ) (x v : X) (t : ℝ)
    (h : DifferentiableAt ℝ f (x+t • v)) :
    HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f (x+t • v) v) t := by
  have a : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    simpa using! (((hasDerivAt_id' t).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt t a

theorem slotLine (h : JetBound f x v w 1 V) (p : 0 < f x) (vp : 1 ≤ V) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < f (x+t • v) ∧
      HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f (x+t • v) v) t ∧
      ContinuousAt (fun s : ℝ => fderiv ℝ f (x+s • v) v) t ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ f (x+s • v) w)
        (fderiv ℝ (fderiv ℝ f) (x+t • v) v w) t ∧
      JetBound f (x+t • v) v w 1 ((V+1)*V) ∧ f (x+t • v) < (V+1)*V := by
  have large : V < (V+1)*V := by nlinarith
  let y := fun t : ℝ => x + t • v
  have cy : Continuous y := by unfold y; fun_prop
  have a : Tendsto y (𝓝 0) (𝓝 x) := by simpa [y] using! cy.tendsto 0
  have m : ∀ᶠ z in 𝓝 x, JetBound f z v w 1 ((V+1)*V) ∧ f z < (V+1)*V ∧ 0 < f z := by
    have b := h.smooth.self_of_nhds
    have c : ContDiffAt ℝ 1 (fderiv ℝ f) x := b.fderiv_right (by decide)
    have cf := h.smooth.diff.continuousAt
    have d (w : X) : ContinuousAt (fun z => fderiv ℝ f z w) x :=
      c.continuousAt.clm_apply continuousAt_const
    have e : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ f) z v w) x :=
      ((c.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).clm_apply continuousAt_const
    have u₀ := h.smooth
    obtain ⟨_,f₀,v₀,w₀,r₀⟩ := h
    simp only [one_mul] at f₀ v₀ w₀ r₀
    filter_upwards [cf.abs.eventually (gt_mem_nhds (f₀.trans_lt large)),
      (d v).abs.eventually (gt_mem_nhds (v₀.trans_lt large)),
      (d w).abs.eventually (gt_mem_nhds (w₀.trans_lt large)),
      e.abs.eventually (gt_mem_nhds (r₀.trans_lt large)),cf.eventually (lt_mem_nhds p),
      (show ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z from u₀).eventually_nhds] with z a₁ a₂ a₃ a₄ a₅ u
    exact ⟨⟨u,by simpa only [one_mul] using! (le_of_lt a₁),by simpa only [one_mul] using! (le_of_lt a₂),
      by simpa only [one_mul] using! (le_of_lt a₃),by simpa only [one_mul] using! (le_of_lt a₄)⟩,
      (le_abs_self _).trans_lt a₁,a₅⟩
  filter_upwards [a.eventually m] with t u
  have ct : ContDiffAt ℝ 1 (fderiv ℝ f) (y t) := u.1.smooth.self_of_nhds.fderiv_right (by decide)
  have dr : HasDerivAt y v t := by simpa [y] using! (((hasDerivAt_id' t).smul_const v).const_add x)
  have r := (ct.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dr
  exact ⟨u.2.2,lineAt f x v t u.1.smooth.diff,
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp r.continuousAt,
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t r,u.1,u.2.1⟩

end SpatialBarrier.Entry

end

/-! ### ChartBridgePath -/

section

open Filter Topology Set Asymptotics
namespace SpatialBarrier

theorem chartPath {E F : Type*} [MetricSpace E] [MetricSpace F]
    {x : E} {f : E → F}
    (h : ∀ y : ℝ → E, y 0 = x → ContinuousAt y 0 → ContinuousAt (fun t => f (y t)) 0) :
    ContinuousAt f x := by
  by_contra z
  rw [Metric.continuousAt_iff] at z
  push Not at z
  obtain ⟨ε,ep,bad⟩ := z
  have a (t : ℝ) : ∃ u, dist u x ≤ |t| ∧ (t ≠ 0 → ε ≤ dist (f u) (f x)) := by
    by_cases v : t = 0
    · exact ⟨x,by simp [v],fun b => (b v).elim⟩
    obtain ⟨u,m,l⟩ := bad |t| (abs_pos.mpr v)
    exact ⟨u,m.le,fun _ => l⟩
  choose y m l using a
  have e : y 0 = x := dist_le_zero.mp (by simpa using! m 0)
  have c : ContinuousAt y 0 := by
    refine Metric.continuousAt_iff.mpr fun r rp => ⟨r,rp,fun t b => ?_⟩
    rw [e]
    exact (m t).trans_lt (by simpa [Real.dist_eq] using! b)
  obtain ⟨δ,dp,t⟩ := Metric.continuousAt_iff.mp (h y e c) ε ep
  have w := t (show dist (δ/2) (0:ℝ) < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  rw [e] at w
  exact (l (δ/2) (by positivity)).not_gt w

end SpatialBarrier

end

/-! ### ChartBridgeIncrement -/

section

open Filter Topology Set Asymptotics
namespace SpatialBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chartIncrement (f d : E → ℝ) (x e : E) (p : E →L[ℝ] ℝ)
    (v : E →L[ℝ] E) (bound : ∀ y, ‖p y‖ ≤ ‖y‖) (c : ContinuousAt d x)
    (part : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t : ℝ => f (y+t • e)) (d y) 0) :
    HasFDerivAt (fun h => f (x+v h+p h • e) - f (x+v h)) (d x • p) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε ep
  have a : ∀ᶠ y in 𝓝 x, ‖d y-d x‖ < ε :=
    (c.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (show ‖d x-d x‖ < ε by simpa using! ep))
  obtain ⟨δ,dp,good⟩ := Metric.eventually_nhds_iff.mp (part.and a)
  have small : ∀ᶠ h in 𝓝 (0:E), ‖v h‖+‖p h‖*‖e‖ < δ :=
    (show ContinuousAt (fun h => ‖v h‖+‖p h‖*‖e‖) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using! dp))
  filter_upwards [small] with h hh
  let z := fun t : ℝ => x+v h+(t*p h) • e
  have near (t) (ht : t ∈ Icc (0:ℝ) 1) : dist (z t) x < δ := by
    rw [dist_eq_norm,show z t - x = v h+(t*p h) • e by unfold z; abel]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) hh
    rw [norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ht.2) (norm_nonneg _)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r => f (z r)) (d (z t)*p h) t := by
    have b : HasDerivAt (fun r => (r-t)*p h) (p h) t := by
      simpa using! (((hasDerivAt_id' t).sub_const t).mul_const (p h))
    apply ((good (near t ht)).1.comp_of_eq t b (by simp)).congr_of_eventuallyEq
    filter_upwards with r
    simp only [Function.comp_apply,z,sub_mul,sub_smul]
    congr 1
    abel
  obtain ⟨r,hr,w⟩ := exists_hasDerivAt_eq_slope (fun t => f (z t))
    (fun t => d (z t)*p h) zero_lt_one (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have r0 := (good (near r (Ioo_subset_Icc_self hr))).2
  have g := mul_le_mul r0.le (bound h) (norm_nonneg (p h)) ep.le
  rw [← norm_mul,sub_mul,w] at g
  simpa [z,smul_eq_mul] using! g

end SpatialBarrier

end

/-! ### ChartBridgeBasis -/

section

open Filter Topology
namespace SpatialBarrier

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem chartBasis (f : E → ℝ) (d : I → E → ℝ) (e : I → E) (p : I → E →L[ℝ] ℝ)
    (bound : ∀ i y, ‖p i y‖ ≤ ‖y‖) (basis : ∀ y, ∑ i, p i y • e i = y)
    (a : E)
    (data : ∀ᶠ x in 𝓝 a, ∀ i, ContinuousAt (d i) x ∧
      HasDerivAt (fun t : ℝ => f (x+t • e i)) (d i x) 0) :
    ContDiffAt ℝ 1 f a := by
  classical
  obtain ⟨u,h,op,ha⟩ := eventually_nhds_iff.mp data
  refine contDiffAt_one_iff.mpr ⟨fun x => ∑ i, d i x • p i,u,op.mem_nhds ha,?_,?_⟩
  · intro x xm
    apply ContinuousAt.continuousWithinAt
    exact tendsto_finsetSum _ fun i _ => (h x xm i).1.smul continuousAt_const
  intro x xm
  have aux (s : Finset I) :
      HasFDerivAt (fun h => f (x+∑ i ∈ s, p i h • e i)) (∑ i ∈ s, d i x • p i) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using! (hasFDerivAt_const (𝕜 := ℝ) (f x) (0:E))
    | @insert i s hi ih =>
      let v := ∑ j ∈ s, (p j).smulRight (e j)
      have a := chartIncrement f (d i) x (e i) (p i) v (bound i)
        (h x xm i).1 ((op.eventually_mem xm).mono fun _ m => (h _ m i).2)
      rw [Finset.sum_insert hi]
      apply (a.add ih).congr_of_eventuallyEq
      filter_upwards with h
      simp only [Pi.add_apply, v, sum_apply, ContinuousLinearMap.smulRight_apply,
        sub_add_cancel, Finset.sum_insert hi]
      rw [add_comm (p i h • _),add_assoc]
  have h := aux Finset.univ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  simpa only [basis,zero_add,add_zero] using! h

end SpatialBarrier

end

/-! ### ChartBridgeTriple -/

section

open Filter Topology
namespace SpatialBarrier

abbrev ChartTriple (n : ℕ) (ι : Type*) := (Fin n → ℝ) × (ι → ℝ) × (ι → ℝ)

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem chartTriple (f : ChartTriple n ι → ℝ)
    (r : Fin n → ChartTriple n ι → ℝ) (s w : ι → ChartTriple n ι → ℝ)
    (a : ChartTriple n ι)
    (sel : ∀ᶠ x in 𝓝 a, ∀ i, ContinuousAt (r i) x ∧ HasDerivAt
      (fun t : ℝ => f (x+t • (Pi.single i 1,0,0))) (r i x) 0)
    (don : ∀ᶠ x in 𝓝 a, ∀ i, ContinuousAt (s i) x ∧ HasDerivAt
      (fun t : ℝ => f (x+t • (0,Pi.single i 1,0))) (s i x) 0)
    (wei : ∀ᶠ x in 𝓝 a, ∀ i, ContinuousAt (w i) x ∧ HasDerivAt
      (fun t : ℝ => f (x+t • (0,0,Pi.single i 1))) (w i x) 0) :
    ContDiffAt ℝ 1 f a := by
  let E := ChartTriple n ι
  let e : Fin n ⊕ ι ⊕ ι → E := Sum.elim (fun i => (Pi.single i 1,0,0))
    (Sum.elim (fun i => (0,Pi.single i 1,0)) (fun i => (0,0,Pi.single i 1)))
  let p : Fin n ⊕ ι ⊕ ι → E →L[ℝ] ℝ := Sum.elim
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst _ _ _))
    (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst _ _ _).comp
      (ContinuousLinearMap.snd _ _ _)))
      (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd _ _ _).comp
      (ContinuousLinearMap.snd _ _ _))))
  refine chartBasis f (Sum.elim r (Sum.elim s w)) e p ?_ ?_ a ?_
  · intro i y
    rcases i with i|i|i
    · exact (norm_le_pi_norm y.1 i).trans (norm_fst_le y)
    · exact (norm_le_pi_norm y.2.1 i).trans ((norm_fst_le y.2).trans (norm_snd_le y))
    · exact (norm_le_pi_norm y.2.2 i).trans ((norm_snd_le y.2).trans (norm_snd_le y))
  · intro y
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    ext j <;> simp [p,e,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  filter_upwards [sel,don,wei] with x h k l i
  rcases i with i|i|i
  · exact h i
  · exact k i
  exact l i

end SpatialBarrier

end

/-! ### ChartBridgeOpen -/

section

open Filter Topology Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι]
    {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

def interiorChart (x : ChartTriple n ι) :=
  x.1 ∈ positiveCone (Fin n) ∧ (∀ i, 0 < x.2.1 i) ∧ (∀ i, 0 < x.2.2 i) ∧
  0 < ∑ i, x.1 i ∧ 2*(∑ i, x.1 i) < 1 ∧ 1 < -log (∑ i, x.1 i)

theorem chartNear {x : ChartTriple n ι} (h : interiorChart x) :
    ∀ᶠ y in 𝓝 x, interiorChart y := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have u : ∀ᶠ y : ChartTriple n ι in 𝓝 x, y.1 ∈ positiveCone (Fin n) :=
    eventually_all.mpr fun i =>
      (show ContinuousAt (fun y : ChartTriple n ι => y.1 i) x by fun_prop).eventually
        (lt_mem_nhds (a i))
  have v : ∀ᶠ y : ChartTriple n ι in 𝓝 x, ∀ i, 0 < y.2.1 i :=
    eventually_all.mpr fun i =>
      (show ContinuousAt (fun y : ChartTriple n ι => y.2.1 i) x by fun_prop).eventually
        (lt_mem_nhds (b i))
  have w : ∀ᶠ y : ChartTriple n ι in 𝓝 x, ∀ i, 0 < y.2.2 i :=
    eventually_all.mpr fun i =>
      (show ContinuousAt (fun y : ChartTriple n ι => y.2.2 i) x by fun_prop).eventually
        (lt_mem_nhds (c i))
  have m : ContinuousAt (fun y : ChartTriple n ι => ∑ i, y.1 i) x := by fun_prop
  exact u.and (v.and (w.and ((m.eventually (lt_mem_nhds d)).and
    (((continuousAt_const.mul m).eventually (gt_mem_nhds e)).and
      ((m.log d.ne').neg.eventually (lt_mem_nhds f))))))

variable (S : ScaleData n ι)

noncomputable def chartValue (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (x : ChartTriple n ι) :=
  S.freeValue G I (∑ k, x.1 k) x.1 x.2.1 x.2.2

noncomputable def chartWeight (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (v : ι → ℝ) (x : ChartTriple n ι) :=
  S.freeDrift G I (∑ k, x.1 k) x.1 x.2.1 x.2.2 v

noncomputable def chartInput [DecidableEq ι] (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (k : Fin n) (z : ℝ) (v : ι → ℝ) (x : ChartTriple n ι) :=
  S.freePart G I (∑ j, x.1 j) x.1 x.2.1 x.2.2 k z v

theorem chartWeightContinuous (g : ValidPrice G L D H M) (I : Finset (Fin n))
    {x : ChartTriple n ι} (h : interiorChart x) (i : ι) [DecidableEq ι] :
    ContinuousAt (S.chartWeight G I (Pi.single i 1)) x := by
  apply chartPath
  intro y e c
  subst x
  have b := c.eventually (chartNear h)
  have a : ContinuousAt (fun t => ∑ k, (y t).1 k) 0 := by fun_prop
  exact S.freeDriftPath I g h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 zero_le_one (S.slot i)
    a c.fst c.snd.fst c.snd.snd (continuousAt_const (y := (Pi.single i 1 : ι → ℝ))) (b.mono fun _ q => q.1)
    (b.mono fun _ q j => (q.2.1 j).le) h.2.2.1
    (Eventually.of_forall fun _ j => by by_cases r : j = i <;> simp [r])
    (Eventually.of_forall fun _ j a => by simp [show j ≠ i from fun m => a (congrArg S.slot m)])

theorem chartInputContinuous [DecidableEq ι] (g : ValidPrice G L D H M) (I : Finset (Fin n))
    {x : ChartTriple n ι} (h : interiorChart x) (k : Fin n) (z : ℝ) (v : ι → ℝ) :
    ContinuousAt (S.chartInput G I k z v) x := by
  apply chartPath
  intro y e c
  subst x
  have b := c.eventually (chartNear h)
  have a : ContinuousAt (fun t => ∑ j, (y t).1 j) 0 := by fun_prop
  have w : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 ≤ (y t).2.2 i := b.mono fun _ q j => (q.2.2.1 j).le
  have m := S.freeSlicePath I g h.2.2.2.1 (by linarith only [h.2.2.2.2.1]) k
    a c.fst c.snd.fst c.snd.snd (continuousAt_const (y := z)) (continuousAt_const (y := v))
    h.1 h.2.1 w
  have r := S.freeScalePath I g h.2.2.2.1 a c.fst c.snd.fst c.snd.snd h.2.1
    (b.mono fun _ q => q.1) w
  exact m.add ((continuousAt_const (y := z)).mul r)

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChartBridgeValue -/

section

open Filter Topology Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem chartChord (g : ValidPrice G L D H M) (I : Finset (Fin n))
    {x : ChartTriple n ι} (h : interiorChart x) (k : Fin n) (z : ℝ) (v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => S.chartValue G I (x+t • (z • Pi.single k 1,v,0)))
      (S.chartInput G I k z v x) 0 := by
  let A : ScaleData n ι := {S with x := x.1,b := x.2.1,w := x.2.2,pos := h.1,bp := fun j => (h.2.1 j).le,wp := fun j => (h.2.2.1 j).le}
  have a := A.chordDerivative I g h.2.2.2.1 (by linarith only [h.2.2.2.2.1])
    k z v x.2.2 h.2.1 A.wp
  apply a.congr_of_eventuallyEq
  filter_upwards with t
  have eq : ∑ j, (x.1+t • (z • (Pi.single k 1 : Fin n → ℝ))) j =
      (∑ j, x.1 j)+t*z := by
    simp [smul_smul,Finset.sum_add_distrib,Pi.single_apply,mul_ite]
  change S.freeValue G I (∑ j, (x.1+t • (z • (Pi.single k 1 : Fin n → ℝ))) j)
    (x.1+t • (z • (Pi.single k 1 : Fin n → ℝ))) (x.2.1+t • v)
    (x.2.2+t • (0 : ι → ℝ)) = _
  rw [eq,smul_smul,smul_zero,add_zero]
  rfl

theorem chartContDiff (g : ValidPrice G L D H M) (I : Finset (Fin n))
    {x : ChartTriple n ι} (h : interiorChart x) : ContDiffAt ℝ 1 (S.chartValue G I) x := by
  refine chartTriple (S.chartValue G I) (fun k => S.chartInput G I k 1 0)
    (fun i => S.chartInput G I (S.slot i) 0 (Pi.single i 1))
    (fun i => S.chartWeight G I (Pi.single i 1)) x ?_ ?_ ?_
  · filter_upwards [chartNear h] with y m k
    exact ⟨S.chartInputContinuous g I m k 1 0,by simpa only [one_smul] using! S.chartChord g I m k 1 0⟩
  · filter_upwards [chartNear h] with y m i
    exact ⟨S.chartInputContinuous g I m (S.slot i) 0 (Pi.single i 1),by simpa only [zero_smul] using! S.chartChord g I m (S.slot i) 0 (Pi.single i 1)⟩
  filter_upwards [chartNear h] with y m i
  refine ⟨S.chartWeightContinuous g I m i,?_⟩
  let A : ScaleData n ι := {S with x := y.1,b := y.2.1,w := y.2.2,pos := m.1,bp := fun j => (m.2.1 j).le,wp := fun j => (m.2.2.1 j).le}
  have z := A.freeDriftEq I g m.2.2.2.1 m.2.2.2.2.1.le m.2.2.2.2.2.le zero_le_one
    y.2.2 (Pi.single i 1) m.2.2.1 (fun j => by by_cases e : j = i <;> simp [e])
  have r := z.1
  rw [← z.2] at r
  apply r.congr_of_eventuallyEq
  filter_upwards with t
  change S.freeValue G I (∑ j, (y.1+t • (0 : Fin n → ℝ)) j)
    (y.1+t • (0 : Fin n → ℝ)) (y.2.1+t • (0 : ι → ℝ))
    (y.2.2+t • (Pi.single i 1 : ι → ℝ)) = _
  simp only [smul_zero,add_zero]
  rfl

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChartBridgeKernel -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M δ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SmoothFields (P : E → Profile n ι) (x : E) : Prop where
  sel : ContDiffAt ℝ 1 (fun y => (P y).x) x
  donor : ∀ i, ContDiffAt ℝ 1 (fun y => (P y).b i) x
  weight : ∀ i, ContDiffAt ℝ 1 (fun y => (P y).w i) x
  prob : ∀ i, ContDiffAt ℝ 1 (fun y => (P y).p i) x
  cut : ContDiffAt ℝ 1 (fun y => (P y).χ) x

theorem kernelContDiffAt (g : ValidPrice G L D H M) (I : Finset (Fin n)) (hd : 0 < δ)
    {P : E → Profile n ι} {x : E} (sm : SmoothFields P x) (q : (P x).Positive)
    (tp : 0 < (P x).total) (tu : 2*(P x).total < 1) (late : 1 < -log (P x).total)
    (pos : 0 < (P x).mean S G I) :
    ContDiffAt ℝ 1 (fun y => (P y).kernel S G I δ) x := by
  have a (i) : ContDiffAt ℝ 1 (fun y => (P y).amount S G I i) x := by
    let f : E → ChartTriple n (ι i) := fun y => ((P y).x,(P y).b i,(P y).w i)
    have h : ContDiffAt ℝ 1 f x := sm.sel.prodMk ((sm.donor i).prodMk (sm.weight i))
    have m : ScaleData.interiorChart (f x) := ⟨q.xp,q.bp i,q.wp i,tp,tu,late⟩
    change ContDiffAt ℝ 1 ((S i).chartValue G I ∘ f) x
    exact ((S i).chartContDiff g I m).comp x h
  have m : ContDiffAt ℝ 1 (fun y => (P y).mean S G I) x := by
    unfold mean
    have z := sm.prob
    fun_prop
  have s := m.sqrt pos.ne'
  have k := (m.add (contDiffAt_const (c := δ))).sqrt
    (show (P x).mean S G I+δ ≠ 0 from (add_pos pos hd).ne')
  have l := (s.add k).log (show √((P x).mean S G I)+√((P x).mean S G I+δ) ≠ 0 by positivity)
  exact sm.cut.mul ((contDiffAt_const (c := log δ)).sub ((contDiffAt_const (c := (2:ℝ))).mul l))

theorem kernelCompactSmooth (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ∀ (P : E → Profile n ι) (δ : ℝ), 0 < δ →
      HasCompactSupport (fun x => (P x).χ) →
      (∀ x ∈ tsupport (fun y => (P y).χ), SmoothFields P x ∧ (P x).Positive ∧
        (∀ i j, (P x).w i j ≤ (S i).w j) ∧ (∀ i, 0 ≤ (P x).p i) ∧
        (∑ i, (P x).p i) = 1 ∧ (P x).total < ε) →
      ContDiff ℝ 1 (fun x => (P x).kernel S G I δ) ∧
      HasCompactSupport (fun x => (P x).kernel S G I δ) := by
  have j := eventually_all.mpr fun i => ScaleData.eventuallyThreshold (S i) g I
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,ep,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (j.and (b.and (logDominates (fun _ => (2:ℝ)) continuousAt_const)))
  refine ⟨ε,ep,?_⟩
  intro P d dp h f
  have sub : tsupport (fun x => (P x).kernel S G I d) ⊆ tsupport (fun y => (P y).χ) := by
    refine closure_mono fun x a z => a ?_
    simp [kernel,z]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    IsCompact.of_isClosed_subset h (isClosed_tsupport _) sub⟩
  by_cases hx : x ∈ tsupport (fun y => (P y).χ)
  · obtain ⟨sm,q,c,r,n,a⟩ := f x hx
    have p : 0 < (P x).total := (q.xp k).trans_le
      (Finset.single_le_sum (fun i _ => (q.xp i).le) (Finset.mem_univ k))
    obtain ⟨l,u,z⟩ := m (show (P x).total ∈ Ioo 0 ε from ⟨p,a⟩)
    have t : 0 < -log (P x).total := by linarith
    refine kernelContDiffAt S g I dp sm q p (by linarith) (by linarith) ?_
    have lower i : (P x).total*(-log (P x).total)/2 ≤ (P x).amount S G I i := by
      let A := (P x).atPoint S q i
      have v := ((P x).cover S q c i).threshold g.lp g.dp hp (l i)
      have y : GoodSlice (A.selectedStep G I (P x).total k) (P x).total ((P x).x k) (A.curveMax D) :=
        v.good g (kp i) _ q.xp rfl _ A.bp k
      have a := y.1.1.1
      rw [A.stepZero] at a
      exact a
    have q' := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (lower i) (r i)
    rw [← Finset.sum_mul,n,one_mul] at q'
    exact lt_of_lt_of_le (by positivity) q'
  have z : (fun y => (P y).kernel S G I d) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport (fun y => (P y).χ)).isOpen_compl.mem_nhds hx] with y hy
    exact Classical.byContradiction fun u => hy (sub (subset_tsupport _ u))
  exact contDiffAt_const.congr_of_eventuallyEq z

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeJet -/

section

open Filter Topology Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M δ : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem shiftPair {f : ℝ × E → ℝ} {x : E} (h : ContDiffAt ℝ 1 f (0,x)) (v : E)
    {t : ℕ → ℝ} (t0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun l => f (t l,x)) atTop (𝓝 (f (0,x))) ∧
    Tendsto (fun l => fderiv ℝ (fun y => f (t l,y)) x v) atTop
      (𝓝 (fderiv ℝ (fun y => f (0,y)) x v)) := by
  have a : Tendsto (fun l => (t l,x)) atTop (𝓝 (0,x)) := t0.prodMk_nhds tendsto_const_nhds
  refine ⟨h.continuousAt.tendsto.comp a,?_⟩
  let w := ContinuousLinearMap.inr ℝ ℝ E v
  have eq (u : ℝ) (d : DifferentiableAt ℝ f (u,x)) :
      fderiv ℝ (fun y => f (u,y)) x v = fderiv ℝ f (u,x) w := by
    have e := d.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) u x)
    exact DFunLike.congr_fun e.fderiv v
  rw [eq 0 (h.differentiableAt one_ne_zero)]
  have c := (ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (fderiv ℝ f (0,x))
  apply (c.comp ((h.continuousAt_fderiv one_ne_zero).tendsto.comp a)).congr'
  filter_upwards [a.eventually (h.eventually (by decide))] with l b
  exact (eq _ (b.differentiableAt one_ne_zero)).symm

theorem shiftJet (g : ValidPrice G L D H M) (I : Finset (Fin n)) (hd : 0 < δ)
    {P : ℝ × E → Profile n ι} {x : E} (v : E) {t : ℕ → ℝ} (t0 : Tendsto t atTop (𝓝 0))
    (sm : SmoothFields P (0,x)) (q : (P (0,x)).Positive)
    (tp : 0 < (P (0,x)).total) (tu : 2*(P (0,x)).total < 1) (late : 1 < -log (P (0,x)).total)
    (pos : 0 < (P (0,x)).mean S G I) :
    Tendsto (fun l => (P (t l,x)).kernel S G I δ) atTop (𝓝 ((P (0,x)).kernel S G I δ)) ∧
    Tendsto (fun l => fderiv ℝ (fun y => (P (t l,y)).kernel S G I δ) x v) atTop
      (𝓝 (fderiv ℝ (fun y => (P (0,y)).kernel S G I δ) x v)) :=
  shiftPair (kernelContDiffAt S g I hd sm q tp tu late pos) v t0

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeZero -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem chartPositiveContinuous (g : ValidPrice G L D H M) (I : Finset (Fin n))
    {x : ChartTriple n ι} (h : 0 < ∑ i, x.1 i) : ContinuousAt (S.chartValue G I) x := by
  apply chartPath
  intro y e c
  subst x
  have u : ContinuousAt (fun t => ∑ i, (y t).1 i) 0 := by fun_prop
  exact S.freeValuePath I g h u c.fst c.snd.fst c.snd.snd

theorem chartZero (gz : G 0 = 0) (I : Finset (Fin n)) (b w : ι → ℝ) (h : ∀ i, 0 ≤ b i) :
    S.chartValue G I (0,b,w) = 0 := by
  have a (i) : min (b i) 0 = 0 := min_eq_right (h i)
  simp [chartValue,freeValue,freePrice,freeAverage,jumpPoint,sizeAt,basePart,
    shortCap,fullCap,jumpSize,a,gz]

theorem chartInteriorRange [DecidableEq ι] (g : ValidPrice G L D H M)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i, 0 < S.K i) :
    ∃ ε > (0:ℝ), ∀ (x : Fin n → ℝ) (b w : ι → ℝ), x ∈ positiveCone (Fin n) →
      (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ S.w i) →
      (∑ i, x i) < ε → S.chartValue G I (x,b,w) ∈
        Icc ((∑ i, x i)*(-log (∑ i, x i))/2) (11*(∑ i, x i)*(-log (∑ i, x i))) := by
  obtain ⟨ε,ep,u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (S.eventuallyThreshold g I)
  refine ⟨ε,ep,?_⟩
  intro x b w p q r c a
  let A : ScaleData n ι := {S with x := x,b := b,w := w,pos := p,bp := q,wp := r}
  have t : 0 < ∑ i, x i := (p k).trans_le
    (Finset.single_le_sum (fun i _ => (p i).le) (Finset.mem_univ k))
  have h : S.Covers A := ⟨rfl,rfl,rfl,rfl,c⟩
  have z := h.threshold g.lp g.dp hp (u (show (∑ i, x i) ∈ Ioo 0 ε from ⟨t,a⟩))
  have y : GoodSlice (A.selectedStep G I (∑ i, x i) k) (∑ i, x i) (x k) (A.curveMax D) :=
    z.good g kp _ p rfl _ q k
  have m := y.1.1
  rw [A.stepZero] at m
  exact m

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChartBridgeBoundary -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem chartClosedRange (g : ValidPrice G L D H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i, 0 < S.K i) :
    ∃ ε > (0:ℝ), ∀ (x : Fin n → ℝ) (b w : ι → ℝ), (∀ i, 0 ≤ x i) →
      (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ S.w i) →
      (∑ i, x i) < ε → S.chartValue G I (x,b,w) ∈
        Icc ((∑ i, x i)*(-log (∑ i, x i))/2) (11*(∑ i, x i)*(-log (∑ i, x i))) := by
  obtain ⟨ε,a,r⟩ := S.chartInteriorRange g I k hp kp
  refine ⟨ε,a,?_⟩
  intro x b w p q u c e
  rcases (Finset.sum_nonneg (s := Finset.univ) fun i _ => p i).eq_or_lt with z|z
  · have v : x = 0 := funext fun i => le_antisymm
      ((Finset.single_le_sum (fun j _ => p j) (Finset.mem_univ i)).trans z.ge) (p i)
    rw [v,S.chartZero gz I b w q]
    simp
  let y : ℝ → Fin n → ℝ := fun t i => x i+t
  have y0 : y 0 = x := by simp [y]
  let m := fun t => ∑ i, y t i
  have h : ContinuousAt m 0 := by unfold m y; fun_prop
  have h0 : m 0 = ∑ i, x i := by simp [m,y0]
  have f : ContinuousAt (fun t => S.chartValue G I (y t,b,w)) 0 := by
    have j : ContinuousAt (fun t => (y t,b,w)) 0 := by unfold y; fun_prop
    exact (S.chartPositiveContinuous g I (x := (y 0,b,w)) (by simpa [y0] using! z)).comp (f := fun t => (y t,b,w)) (x := 0) j
  have l : ContinuousAt (fun t => m t*(-log (m t))) 0 :=
    h.mul (h.log (by rw [h0]; exact z.ne')).neg
  have t : ∀ᶠ d in 𝓝[>] (0:ℝ), S.chartValue G I (y d,b,w) ∈
      Icc (m d*(-log (m d))/2) (11*(m d*(-log (m d)))) := by
    filter_upwards [self_mem_nhdsWithin,
      (h.eventually (gt_mem_nhds (show m 0 < ε by rwa [h0]))).filter_mono nhdsWithin_le_nhds]
      with d hd he
    rw [← mul_assoc]
    exact r _ b w (fun i => add_pos_of_nonneg_of_pos (p i) hd) q u c he
  have fl := f.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ll := l.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have low := le_of_tendsto_of_tendsto (ll.div_const 2) fl (t.mono fun _ m => m.1)
  have up := le_of_tendsto_of_tendsto fl (ll.const_mul 11) (t.mono fun _ m => m.2)
  simpa only [mem_Icc,h0,y0,← mul_assoc] using! And.intro low up

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChartBridgeMean -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

structure ClosedInputs (P : Profile n ι) : Prop where
  xp : ∀ k, 0 ≤ P.x k
  bp : ∀ i j, 0 ≤ P.b i j
  wp : ∀ i j, 0 ≤ P.w i j
  cover : ∀ i j, P.w i j ≤ (S i).w j
  prob : ∀ i, 0 ≤ P.p i
  mass : ∑ i, P.p i = 1

theorem meanClosedRange [∀ i, DecidableEq (ι i)] (g : ValidPrice G L D H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ε ≤ 1 ∧ ∀ (P : Profile n ι), ClosedInputs S P → P.total < ε →
      P.mean S G I ∈ Icc (P.total*(-log P.total)/2) (11*P.total*(-log P.total)) := by
  choose a ap b using fun i => (S i).chartClosedRange g gz I k hp (kp i)
  obtain ⟨δ,dp,u⟩ := commonSmall a ap
  refine ⟨min δ 1,lt_min dp one_pos,min_le_right _ _,?_⟩
  intro P d m
  have z (i) : P.amount S G I i ∈ Icc (P.total*(-log P.total)/2) (11*P.total*(-log P.total)) :=
    b i P.x (P.b i) (P.w i) d.xp (d.bp i) (d.wp i) (d.cover i)
      ((m.trans_le (min_le_left _ _)).trans (u i))
  have lo := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (z i).1 (d.prob i)
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (z i).2 (d.prob i)
  rw [← Finset.sum_mul,d.mass,one_mul] at lo hi
  exact ⟨lo,hi⟩

variable {E : Type*} [TopologicalSpace E] {s : Set E}
    {P : E → Profile n ι} {x : E}

structure ContinuousFields (P : E → Profile n ι) (s : Set E) (x : E) : Prop where
  sel : ContinuousWithinAt (fun y => (P y).x) s x
  donor : ∀ i, ContinuousWithinAt (fun y => (P y).b i) s x
  weight : ∀ i, ContinuousWithinAt (fun y => (P y).w i) s x
  prob : ∀ i, ContinuousWithinAt (fun y => (P y).p i) s x

theorem meanAtPositiveTotal (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (c : ContinuousFields P s x) (z : 0 < (P x).total) :
    ContinuousWithinAt (fun y => (P y).mean S G I) s x := by
  have a (i) : ContinuousWithinAt (fun y => (P y).amount S G I i) s x := by
    let f : E → ChartTriple n (ι i) := fun y => ((P y).x,(P y).b i,(P y).w i)
    have h : ContinuousWithinAt f s x := c.sel.prodMk ((c.donor i).prodMk (c.weight i))
    change ContinuousWithinAt ((S i).chartValue G I ∘ f) s x
    exact ((S i).chartPositiveContinuous g I (x := f x) z).comp_continuousWithinAt h
  unfold mean
  exact tendsto_finsetSum _ fun i _ => ((c.prob i).mul (a i)).tendsto

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeSelection -/

section

namespace SpatialBarrier.Network
open SpatialBarrier.Frame

structure Selection {S E : Type*} (N : Network S E) (A : Finset S)
    (F : Finset (Finset A)) {n : ℕ} (e : Fin n ≃ ↥F) {β : Type*}
    (ι : (Fin n → β) → Type*) where
  pick : ∀ k : F, E → k.val
  root : ∀ k : F, k.val
  cap : S → ℝ
  level : ℕ
  T : ∀ a, ScaleData n (ι a)
  donor : ∀ a, ι a → S
  patch : β → (S → ℝ) → ℝ
  cut : (S → ℝ) → ℝ

namespace Selection
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

noncomputable def prob (j : Fin n) (x : S → ℝ) :=
  N.groupWeight A (e j).val (D.pick (e j)) (D.root (e j)) x

noncomputable def raw (l : ∀ j, (e j).val) (u : Fin n → S → ℝ) : Profile n ι where
  x j := u j (l j).val.val / D.prob j (u j) (l j)
  b a i := u ((D.T a).slot i) (D.donor a i)
  w a i := N.faceYield A F (u ((D.T a).slot i)) D.cap D.level
    (D.donor a i) (e ((D.T a).slot i))
  p a := ∏ j, D.patch (a j) (u j)
  χ := ∏ j, D.cut (u j) * D.prob j (u j) (l j)

theorem patchMass [Fintype β] (l : ∀ j, (e j).val) (u : Fin n → S → ℝ)
    (h : ∀ j, ∑ b, D.patch b (u j) = 1) :
    ∑ a, (D.raw l u).p a = 1 := by
  change ∑ a : Fin n → β, ∏ j, D.patch (a j) (u j) = 1
  rw [← Fintype.prod_sum (fun j b => D.patch b (u j))]
  simp only [h,Finset.prod_const_one]

theorem diagonalFields (z : S → ℝ) :
    ∃ (b w : ∀ a, ι a → ℝ) (m : (Fin n → β) → ℝ), ∀ l,
      (D.raw l (fun _ => z)).b = b ∧ (D.raw l (fun _ => z)).w = w ∧
        (D.raw l (fun _ => z)).p = m :=
  ⟨fun a i => z (D.donor a i),
   fun a i => N.faceYield A F z D.cap D.level (D.donor a i) (e ((D.T a).slot i)),
   fun a => ∏ j, D.patch (a j) z,fun _ => ⟨rfl,rfl,rfl⟩⟩

end Selection
end SpatialBarrier.Network

end

/-! ### ChartBridgeRegular -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable [Fintype β] {U : Set (S → ℝ)}

structure Regular (U : Set (S → ℝ)) : Prop where
  share : ∀ j, ∀ x ∈ U, ∀ i, 0 < D.prob j x i ∧ D.prob j x i ≤ 1
  stationary : ∀ j, ∀ x ∈ U, ∑ i, D.prob j x i = 1
  speed : ∀ j, ∀ x ∈ U, ContDiffAt ℝ ∞ (D.prob j) x
  yield : ∀ a i, ∀ x ∈ U, 0 < N.faceYield A F x D.cap D.level (D.donor a i) (e ((D.T a).slot i)) ∧
    N.faceYield A F x D.cap D.level (D.donor a i) (e ((D.T a).slot i)) ≤ (D.T a).w i
  motion : ∀ x ∈ U, ContDiffAt ℝ ∞ (fun y => N.faceYield A F y D.cap D.level) x
  patch : ∀ x ∈ U, (∀ b, 0 ≤ D.patch b x) ∧ (∑ b, D.patch b x = 1) ∧
    ∀ b, ContDiffAt ℝ ∞ (D.patch b) x
  cut : ∀ x ∈ U, 0 ≤ D.cut x ∧ D.cut x ≤ 1 ∧ ContDiffAt ℝ ∞ D.cut x

variable {D}
theorem Regular.closed (r : D.Regular U) (l : ∀ j, (e j).val)
    {u : Fin n → S → ℝ} (hu : ∀ j, u j ∈ U) (p : 0 ≤ u) :
    Profile.ClosedInputs D.T (D.raw l u) := by
  exact ⟨fun j => div_nonneg (p j _) (r.share j _ (hu j) _).1.le,
    fun _ _ => p _ _,fun a i => (r.yield a i _ (hu _)).1.le,
    fun a i => (r.yield a i _ (hu _)).2,fun a => Finset.prod_nonneg (s := Finset.univ)
      (fun j _ => (r.patch _ (hu j)).1 (a j)),D.patchMass l u (fun j => (r.patch _ (hu j)).2.1)⟩

theorem Regular.positive (r : D.Regular U) (l : ∀ j, (e j).val)
    {u : Fin n → S → ℝ} (hu : ∀ j, u j ∈ U) (p : ∀ j i, 0 < u j i) :
    (D.raw l u).Positive := by
  exact ⟨fun j => div_pos (p j _) (r.share j _ (hu j) _).1,
    fun _ _ => p _ _,fun a i => (r.yield a i _ (hu _)).1⟩

theorem Regular.bound (r : D.Regular U) (l : ∀ j, (e j).val)
    {u : Fin n → S → ℝ} (hu : ∀ j, u j ∈ U) :
    |(D.raw l u).χ| ≤ 1 := by
  have lower (j) := mul_nonneg (r.cut _ (hu j)).1 (r.share j _ (hu j) (l j)).1.le
  rw [abs_of_nonneg (show 0 ≤ (D.raw l u).χ from Finset.prod_nonneg (s := Finset.univ) fun j _ => lower j)]
  exact Finset.prod_le_one₀ (s := Finset.univ) (fun j _ => lower j) fun j _ =>
    (mul_le_of_le_one_left (r.share j _ (hu j) (l j)).1.le (r.cut _ (hu j)).2.1).trans
      (r.share j _ (hu j) (l j)).2

end SpatialBarrier.Network.Selection

end

/-! ### ChartBridgeFields -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable [Fintype β] [∀ a, Fintype (ι a)] {U : Set (S → ℝ)} {D}

theorem Regular.smooth (r : D.Regular U) (l : ∀ j, (e j).val)
    {u : Fin n → S → ℝ} (hu : ∀ j, u j ∈ U) :
    Profile.SmoothFields (D.raw l) u := by
  have c (j : Fin n) : ContDiffAt ℝ 1 (fun v : Fin n → S → ℝ => v j) u := by fun_prop
  have t (j) : ContDiffAt ℝ 1 (fun v : Fin n → S → ℝ => D.prob j (v j) (l j)) u :=
    by
      have y : ContDiffAt ℝ 1 (D.prob j) (u j) := (r.speed j _ (hu j)).of_le (by simp)
      exact contDiffAt_pi.mp (y.comp u (c j)) (l j)
  constructor
  · apply contDiffAt_pi.mpr
    intro j
    exact (contDiffAt_pi.mp (c j) (l j).val.val).div (t j) (r.share j _ (hu j) _).1.ne'
  · intro a
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (c ((D.T a).slot i)) (D.donor a i)
  · intro a
    apply contDiffAt_pi.mpr
    intro i
    let j := (D.T a).slot i
    have y := (r.motion _ (hu j)).comp u (show ContDiffAt ℝ ∞
      (fun v : Fin n → S → ℝ => v j) u by fun_prop)
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp y (D.donor a i)) (e j)).of_le (by simp)
  · intro a
    exact contDiffAt_prod (t := Finset.univ) (f := fun j (v : Fin n → S → ℝ) => D.patch (a j) (v j)) fun j _ =>
      (((r.patch _ (hu j)).2.2 (a j)).of_le (by simp)).comp u (c j)
  exact contDiffAt_prod (t := Finset.univ) (f := fun j (v : Fin n → S → ℝ) => D.cut (v j)*D.prob j (v j) (l j)) fun j _ =>
    (((r.cut _ (hu j)).2.2.of_le (by simp)).comp u (c j)).mul (t j)

theorem Regular.continuous (r : D.Regular U) (l : ∀ j, (e j).val)
    {u : Fin n → S → ℝ} (hu : ∀ j, u j ∈ U) (s : Set (Fin n → S → ℝ)) :
    Profile.ContinuousFields (D.raw l) s u ∧
      ContinuousWithinAt (fun v => (D.raw l v).χ) s u := by
  have c := r.smooth l hu
  exact ⟨⟨c.sel.continuousAt.continuousWithinAt,
    fun a => (c.donor a).continuousAt.continuousWithinAt,
    fun a => (c.weight a).continuousAt.continuousWithinAt,
    fun a => (c.prob a).continuousAt.continuousWithinAt⟩,
    c.cut.continuousAt.continuousWithinAt⟩

end SpatialBarrier.Network.Selection

end

/-! ### ChartBridgeReweight -/

section

open Filter Topology Set
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} {ι : J → Type*}
    {k : Fin n} {V T ε ρ : ℝ} {X Z : ℝ → Profile n ι} {Q : Profile n ι}

noncomputable def recut (P : Profile n ι) (w : ℝ) : Profile n ι := {P with χ := w*P.χ}

theorem Tangent.recut {w : ℝ → ℝ} (h : Tangent k V X Q)
    (a : ∀ᶠ r in 𝓝 (0:ℝ), w r = 1) :
    Tangent k V (fun r => (X r).recut (w r)) Q := by
  refine ⟨h.step,h.dx,h.donor,h.weight,h.dw,h.dp,h.dc.congr_of_eventuallyEq ?_⟩
  filter_upwards [a] with r e
  simp [Profile.recut,e]

variable [Fintype J] {S : ∀ i, ScaleData n (ι i)}

def Geometry.recut {w : ℝ → ℝ} (h : Geometry S k V T X Z Q)
    (a : ∀ᶠ r in 𝓝 (0:ℝ), w r = 1) :
    Geometry S k V T (fun r => (X r).recut (w r)) Z Q where
  A := h.A
  diff := h.diff
  center := h.center
  ep := h.ep
  ec := h.ec
  line := h.line
  lower := h.lower
  pos := ⟨h.pos.xp,h.pos.bp,h.pos.wp⟩
  same := h.same
  along := h.along.recut a
  speed := h.speed
  transverse := h.transverse
  accel := h.accel
  rates := h.rates
  mp := h.mp
  root := h.root
  near := h.near
  out := h.out
  other := h.other
  cover := h.cover
  arc := h.arc
  prob := h.prob
  norm := h.norm
  probD := h.probD
  probB := h.probB
  cutD := h.cutD
  cut := by simpa only [Profile.recut,a.self_of_nhds,one_mul] using! h.cut
  cutA := by simpa only [Profile.recut,a.self_of_nhds,one_mul] using! h.cutA
  cutB := h.cutB

theorem Chart.recut {P : ℝ → ℝ → Profile n ι} {w : ℝ → ℝ → ℝ} {r : ℝ}
    (h : Chart S k V T ε ρ P) (le : r ≤ ρ)
    (a : ∀ u ∈ Icc 0 r, ∀ v ∈ Icc 0 r, (∀ᶠ t in 𝓝 (0:ℝ), w (u+t) v = 1) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), w u (v+t) = 1) :
    Chart S k V T ε r (fun u v => (P u v).recut (w u v)) := by
  have sub : Icc 0 r ⊆ Icc 0 ρ := fun _ h => ⟨h.1,h.2.trans le⟩
  rcases h with h|⟨Z,f⟩
  · exact Or.inl fun u b v c => by simp [Profile.recut,h u (sub b) v (sub c)]
  refine Or.inr ⟨Z,?_⟩
  intro u b v c
  obtain ⟨sm,t,Q,⟨g⟩⟩ := f u (sub b) v (sub c)
  exact ⟨sm,t.recut (a u b v c).2,Q,⟨g.recut (a u b v c).1⟩⟩

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeGuard -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.Profile

variable {A U : Type*} [Fintype A] [Fintype U] {τ : ℝ}

def strip (τ : ℝ) (x : A → U → ℝ) := ∀ i j, -τ < x i j

noncomputable def stripCut (τ : ℝ) (x : A → U → ℝ) :=
  ∏ i, ∏ j, smoothTransition ((4*x i j+2*τ)/τ)

theorem stripSmooth (τ : ℝ) :
    ContDiff ℝ 1 (stripCut (A := A) (U := U) τ) := by
  have c (i : A) (j : U) : ContDiff ℝ 1 (fun x : A → U → ℝ => (4*x i j+2*τ)/τ) := by
    have v : ContDiff ℝ 1 (fun x : A → U → ℝ => x i j) :=
      contDiff_pi.mp (contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := A → U → ℝ)) i) j
    exact ((contDiff_const.mul v).add contDiff_const).div_const τ
  unfold stripCut
  refine contDiff_prod (f := fun i (x : A → U → ℝ) => ∏ j, smoothTransition ((4*x i j+2*τ)/τ)) ?_
  intro i _
  refine contDiff_prod (f := fun j (x : A → U → ℝ) => smoothTransition ((4*x i j+2*τ)/τ)) ?_
  intro j _
  exact smoothTransition.contDiff.comp (c i j)

theorem stripNear {x : A → U → ℝ} (h : strip τ x) : ∀ᶠ y in 𝓝 x, strip τ y := by
  exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((continuous_apply j).comp (continuous_apply i : Continuous (fun y : A → U → ℝ => y i))).continuousAt.eventually
      (lt_mem_nhds (h i j))

theorem stripOne {x : A → U → ℝ} (a : 0 < τ) (h : strip (τ/4) x) : stripCut τ x = 1 := by
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
    smoothTransition.one_of_one_le ?_
  exact (le_div_iff₀ a).mpr (by linarith only [h i j])

theorem stripSupport {x : A → U → ℝ} (a : 0 < τ)
    (h : x ∈ tsupport (stripCut (A := A) (U := U) τ)) : strip τ x := by
  intro i j
  have sub : Function.support (stripCut (A := A) (U := U) τ) ⊆
      {y : A → U → ℝ | -(τ/2) ≤ y i j} := by
    intro y b
    change -(τ/2) ≤ y i j
    by_contra! w
    refine b (Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_univ j) (smoothTransition.zero_of_nonpos ?_)))
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) a.le)
  have cl : IsClosed {y : A → U → ℝ | -(τ/2) ≤ y i j} :=
    isClosed_le continuous_const
      ((continuous_apply j).comp (continuous_apply i : Continuous (fun y : A → U → ℝ => y i)))
  have z : -(τ/2) ≤ x i j := closure_minimal sub cl h
  linarith

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeInterior -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} {ι : J → Type*}
    {A U : Type*} [Fintype A] [Fintype U] {τ : ℝ}

noncomputable def guarded (P : (A → U → ℝ) → Profile n ι) (τ : ℝ) (x : A → U → ℝ) :=
  (P x).recut (stripCut τ x)

theorem guardedNear (P : (A → U → ℝ) → Profile n ι)
    {x : A → U → ℝ} (a : 0 < τ) (h : ∀ i j, 0 ≤ x i j) :
    guarded P τ =ᶠ[𝓝 x] P := by
  filter_upwards [stripNear (x := x) (τ := τ/4) (fun i j => by linarith only [a,h i j])] with y hy
  simp [guarded,recut,stripOne a hy]

variable [Fintype J] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem guardedKernel (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ∀ (P : (A → U → ℝ) → Profile n ι) (τ δ : ℝ), 0 < τ → 0 < δ →
      HasCompactSupport (fun x => (P x).χ) →
      (∀ x ∈ tsupport (fun y => (P y).χ), strip τ x → SmoothFields P x ∧ (P x).Positive ∧
        (∀ i j, (P x).w i j ≤ (S i).w j) ∧ (∀ i, 0 ≤ (P x).p i) ∧
        (∑ i, (P x).p i) = 1 ∧ (P x).total < ε) →
      ContDiff ℝ 1 (fun x => (guarded P τ x).kernel S G I δ) ∧
      HasCompactSupport (fun x => (guarded P τ x).kernel S G I δ) := by
  obtain ⟨ε,ep,law⟩ := kernelCompactSmooth (E := A → U → ℝ) S g I k hp kp
  refine ⟨ε,ep,?_⟩
  intro P t d tp dp h f
  have k' : HasCompactSupport (fun x => (guarded P t x).χ) :=
    HasCompactSupport.mul_left (f := stripCut (A := A) (U := U) t) h
  refine law _ _ dp k' ?_
  intro x hx
  have b : x ∈ tsupport (fun y => (P y).χ) :=
    closure_mono (t := Function.support (fun y => (P y).χ)) (s := Function.support (fun y => (guarded P t y).χ))
      (fun y m z => m (by simp [guarded,recut,z])) hx
  have r : x ∈ tsupport (stripCut (A := A) (U := U) t) :=
    closure_mono (t := Function.support (stripCut (A := A) (U := U) t)) (s := Function.support (fun y => (guarded P t y).χ))
      (fun y m z => m (by simp [guarded,recut,z])) hx
  obtain ⟨s,q,c,l,a,z⟩ := f x b (stripSupport tp r)
  exact ⟨⟨s.sel,s.donor,s.weight,s.prob,(stripSmooth t).contDiffAt.mul s.cut⟩,
    ⟨q.xp,q.bp,q.wp⟩,c,l,a,z⟩

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeRectangle -/

section

open Filter Topology Set
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*}
    {A U : Type*} [Fintype A] [Fintype U] {τ V T ε r : ℝ}
    {k : Fin n} {S : ∀ i, ScaleData n (ι i)}

theorem guardedRectangle {P : (A → U → ℝ) → Profile n ι}
    (L : ℝ → ℝ → A → U → ℝ)
    (c : Continuous (fun q : ℝ × ℝ => L q.1 q.2)) (h : ∀ i j, 0 ≤ L 0 0 i j)
    (tp : 0 < τ) (b : r ≤ τ/8)
    (chart : ∃ ρ > (0:ℝ), ∀ y : A → U → ℝ, ‖y‖ ≤ r →
      Chart S k V T ε ρ (fun u v => P (L u v-y))) :
    ∃ ρ > (0:ℝ), ∀ y : A → U → ℝ, ‖y‖ ≤ r →
      Chart S k V T ε ρ (fun u v => guarded P τ (L u v-y)) := by
  obtain ⟨ρ,rp,g⟩ := chart
  have op : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0), strip (τ/8) (L q.1 q.2) :=
    (c.continuousAt (x := (0,0))).eventually
      (stripNear (x := L 0 0) (τ := τ/8) fun i j => by linarith only [h i j,tp])
  obtain ⟨δ,dp,sub⟩ := Metric.eventually_nhds_iff.mp op
  refine ⟨min ρ (δ/2),lt_min rp (by positivity),?_⟩
  intro y m
  refine (g y m).recut (w := fun u v => stripCut τ (L u v-y)) (min_le_left _ _) ?_
  intro u hu v hv
  have d : dist (u,v) ((0:ℝ),0) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
      abs_of_nonneg hu.1,abs_of_nonneg hv.1]
    exact max_lt ((hu.2.trans (min_le_right _ _)).trans_lt (by linarith))
      ((hv.2.trans (min_le_right _ _)).trans_lt (by linarith))
  have near : ∀ᶠ q : ℝ × ℝ in 𝓝 (u,v), stripCut τ (L q.1 q.2-y) = 1 := by
    have a : strip (τ/4) (L u v-y) := by
      intro i j
      have l : y i j ≤ τ/8 := (le_abs_self _).trans
        ((norm_le_pi_norm (y i) j).trans ((norm_le_pi_norm y i).trans (m.trans b)))
      change -(τ/4) < L u v i j-y i j
      linarith only [show -(τ/8) < L u v i j from sub d i j,l]
    exact ((c.sub (continuous_const (y := y))).continuousAt.eventually
      (stripNear a)).mono fun _ e => stripOne tp e
  have a : Tendsto (fun t : ℝ => (u+t,v)) (𝓝 0) (𝓝 (u,v)) := by
    simpa using! (show Continuous (fun t : ℝ => (u+t,v)) by fun_prop).tendsto 0
  have z : Tendsto (fun t : ℝ => (u,v+t)) (𝓝 0) (𝓝 (u,v)) := by
    simpa using! (show Continuous (fun t : ℝ => (u,v+t)) by fun_prop).tendsto 0
  exact ⟨a.eventually near,z.eventually near⟩

end SpatialBarrier.Frame.Profile

end

