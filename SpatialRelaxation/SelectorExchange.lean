module

/- Adapted from spatial-global-attractor, Spatial/Part11.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import SpatialRelaxation.SelectorTree
public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.SelectorMoves
public import SpatialRelaxation.SelectorDemand
public import SpatialRelaxation.SelectorPolicy
public import SpatialRelaxation.SelectorGain
public import SpatialRelaxation.SelectorRouting

@[expose] public section

/-! ### HighSeparation -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ}

theorem Balanced.highSeparation (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {B : ℝ} (bp : 0 ≤ B) :
    ∃ ε C : ℝ, 0 < ε ∧ B ≤ C ∧ ∀ (u : S → ℝ) (T J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → T ≤ ε → N.dissipation u q ≤ J →
      ∀ a : S → ℕ, 2 ≤ ∑ i ∈ A, a i → C*J*T < monomial (missingPart A u) a →
      ∀ i ∈ A, 0 < a i → B*J < u i ∧ ¬ N.Marked A i := by
  classical
  let D := A.filter (N.Marked A)
  choose e K ep kp b using fun i : D => markedBound h.1 lp mp
    (Finset.mem_filter.mp i.property).1 (Finset.mem_filter.mp i.property).2
  obtain ⟨ε,t,d⟩ := Frame.commonSmall e ep
  let C := B + ∑ i, K i
  have bc : B ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => kp i)
  refine ⟨min ε 1,C,lt_min t one_pos,bc,?_⟩
  intro u T J up l m tube sm paid a high z i hi y
  have jp := (N.entropyPositive h.1 up).trans paid
  have tp := (up i).trans_le (tube i hi)
  have big : C*J < u i := (mul_lt_mul_iff_left₀ tp).mp
    (z.trans_le (spareFactor up (fun j r => (tube j r).trans (sm.trans (min_le_right _ _)))
      tube high hi y))
  refine ⟨(mul_le_mul_of_nonneg_right bc jp).trans_lt big,fun mark => ?_⟩
  let j : D := ⟨i,Finset.mem_filter.mpr ⟨hi,mark⟩⟩
  have k : K j ≤ C := (Finset.single_le_sum (fun i _ => kp i) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left bp)
  exact big.not_ge ((b j u up l m (fun a r => (tube a r).trans
    ((sm.trans (min_le_left _ _)).trans (d j).le))).trans
      (mul_le_mul k paid (N.entropyPositive h.1 up) (bp.trans bc)))

end SpatialBarrier.Network

end

/-! ### AmbientLeaf -/

section

namespace SpatialBarrier.Network

variable {S : Type*} [DecidableEq S] {A : Finset S} {F : Finset (Finset A)}

def ambientCounts (Y : A → F → ℕ) (i : S) : F → ℕ :=
  if h : i ∈ A then Y ⟨i,h⟩ else 0

theorem ambientLeaf {E : A → Finset A → Prop} (fam : terminalFamily E F)
    {Y : A → F → ℕ} (leaf : ∀ i (k : F), i ∈ k.val → Y i = Pi.single k 1)
    (f : F → ℝ) (i : S) (b : i ∉ donors A F) :
    terminalBill A F f i = yieldPrice f (ambientCounts Y i) := by
  classical
  by_cases a : i ∈ A
  · have z : ∃ k : F, ∃ j ∈ k.val, Subtype.val j = i := by
      by_contra! w
      exact b (Finset.mem_filter.mpr ⟨a,w⟩)
    obtain ⟨k,j,m,rfl⟩ := z
    simp [terminalBill,tagOne fam j k m,ambientCounts,j.property,leaf j k m,
      yieldPrice,Pi.single_apply,ite_mul,mul_ite]
  have z (k : F) : tag A F i k = 0 := by
    unfold tag
    apply ite_eq_right
    rintro ⟨j,_,rfl⟩
    exact a j.property
  simp [terminalBill,z,yieldPrice,ambientCounts,a]

theorem leafLinear (D : (F → ℝ) →L[ℝ] ℝ) (a : F → ℕ) :
    yieldPrice (fun k => D (Pi.single k 1)) a = D (fun k => (a k : ℝ)) := by
  have z : (fun k => (a k : ℝ)) = ∑ k, (a k : ℝ) • (Pi.single k (1:ℝ) : F → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [z,map_sum]
  unfold yieldPrice
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]

end SpatialBarrier.Network

end

/-! ### CompletionRatio -/

section

open Real
namespace SpatialBarrier.Network

variable {C D u x y : ℝ}

theorem TwoWay.absorb (a : TwoWay C D u x) (cp : 1 ≤ C)
    (dp : 0 ≤ D) (big : 2*C*D ≤ u) : u ≤ 2*C*x ∧ x ≤ 2*C*u := by
  have t : D ≤ u := (le_mul_of_one_le_left dp (by linarith : 1 ≤ 2*C)).trans big
  exact ⟨by linarith only [a.1,big],
    by linarith only [a.2,mul_le_mul_of_nonneg_left t (zero_le_one.trans cp)]⟩

theorem TwoWay.ratio (a : TwoWay C D u x) (b : TwoWay C D u y)
    (cp : 1 ≤ C) (dp : 0 ≤ D) (big : 2*C*D ≤ u) (xp : 0 < x) (yp : 0 < y) :
    |log x-log y| ≤ 2*log (2*C) := by
  have p : 0 < 2*C := by linarith
  have side (v w : ℝ) (vp : 0 < v) (wp : 0 < w)
      (h : TwoWay C D u v) (l : TwoWay C D u w) : log v-log w ≤ 2*log (2*C) := by
    have z := (h.absorb cp dp big).2.trans
      (mul_le_mul_of_nonneg_left (l.absorb cp dp big).1 p.le)
    have r := log_le_log vp z
    rw [log_mul p.ne' (mul_pos p wp).ne',log_mul p.ne' wp.ne'] at r
    linarith only [r]
  exact abs_le.mpr ⟨by linarith only [side y x yp xp b a],side x y xp yp a b⟩

variable {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
    {E : S → (S → ℕ) → Prop} {t : S → G → Prop}

theorem completionRatio {Y : S → G → ℕ} (h : ∀ i, Completion E t i (Y i))
    {i : S} {a : S → ℕ} (e : E i a) {K : ℝ} (kp : 0 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (v : S → ℝ) (z : G → ℝ) (J : ℝ),
    (∀ j, 0 < v j) → (∀ j, v j ≤ 1) → (∀ k, 0 < z k) → (∀ k, z k ≤ 1) → 0 ≤ J →
    (∀ j k, t j k → TwoWay K J (v j) (z k)) →
    (∀ j b, E j b → TwoWay K J (v j) (monomial v b)) →
    2*B*J ≤ v i →
    |log (monomial z (expandCounts Y a))-log (monomial z (Y i))| ≤ 2*log (2*B) := by
  have g : Completion E t i (expandCounts Y a) := .node e (fun j _ => h j)
  obtain ⟨c,cp,f⟩ := g.cost kp
  obtain ⟨d,rp,b⟩ := (h i).cost kp
  let B := 1+c+d
  have bp : 1 ≤ B := by unfold B; linarith
  refine ⟨B,bp,?_⟩
  intro v z J p s q u jp term edge big
  have pos (w : G → ℕ) : 0 < monomial z w := Finset.prod_pos fun j _ => pow_pos (q j) _
  have inc (w : G → ℕ) (r : ℝ) (le : r ≤ B) (a : TwoWay r J (v i) (monomial z w)) :
      TwoWay B J (v i) (monomial z w) :=
    ⟨a.1.trans (mul_le_mul_of_nonneg_right le (add_nonneg (pos _).le jp)),
      a.2.trans (mul_le_mul_of_nonneg_right le (add_nonneg (p _).le jp))⟩
  exact TwoWay.ratio (inc _ c (by unfold B; linarith) (f v z J p s q u jp term edge))
    (inc _ d (by unfold B; linarith) (b v z J p s q u jp term edge)) bp jp big (pos _) (pos _)

end SpatialBarrier.Network

end

/-! ### AmbientExpansion -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A : Finset S} {F : Finset (Finset A)}

theorem ambientExpansion (Y : A → F → ℕ) (a : S → ℕ) :
    expandCounts (ambientCounts Y) (projection A a) = expandCounts Y (restrictedCounts A a) := by
  funext k
  unfold expandCounts
  rw [← Finset.sum_subset (Finset.subset_univ A)
    (f := fun j => projection A a j * ambientCounts Y j k)
    (fun j _ h => by simp [projection,h])]
  refine Eq.trans ?_ ((Finset.sum_attach A (fun j => a j * ambientCounts Y j k)).symm.trans ?_)
  · exact Finset.sum_congr rfl fun j h => by simp [projection,h]
  exact Finset.sum_congr rfl fun j _ => by simp [ambientCounts,j.property,restrictedCounts]

omit [Fintype S] in
theorem donorDeparture {j : S} (d : j ∈ donors A F) {e : E}
    (w : projection A (N.src e) = unitCount j) :
    donorSteps (N.departure A) F ⟨j,(Finset.mem_filter.mp d).1⟩
      (restrictedCounts A (N.dst e)) := by
  refine ⟨⟨e,restrictUnit w,rfl⟩,?_⟩
  intro k b a
  exact (Finset.mem_filter.mp d).2 ⟨k,b⟩ _ a rfl

end SpatialBarrier.Network

end

/-! ### RatioUniform -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}

theorem ratioUniform {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a)) {K : ℝ} (kp : 0 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (v : A → ℝ) (x : F → ℝ) (J : ℝ),
      (∀ j, 0 < v j) → (∀ j, v j ≤ 1) → (∀ k, 0 < x k) → (∀ k, x k ≤ 1) → 0 ≤ J →
      (∀ j (k : F), j ∈ k.val → TwoWay K J (v j) (x k)) →
      (∀ j a, donorSteps (N.departure A) F j a → TwoWay K J (v j) (monomial v a)) →
      ∀ i ∈ donors A F, ∀ e, projection A (N.src e) = unitCount i →
        (∀ a : A, a.val = i → 2*B*J ≤ v a) →
        |log (monomial x (expandCounts (ambientCounts Y) (projection A (N.dst e)))) -
          log (monomial x (ambientCounts Y i))| ≤ 2*log (2*B) := by
  classical
  let I := {z : S × E // z.1 ∈ donors A F ∧ projection A (N.src z.2) = unitCount z.1}
  choose b low price using fun z : I =>
    completionRatio c (donorDeparture (N := N) (e := z.val.2) z.property.1 z.property.2) kp
  have nn (z) : 0 ≤ b z := zero_le_one.trans (low z)
  let B := 1 + ∑ z, b z
  refine ⟨B,le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => nn z),?_⟩
  intro v x J vp vs xp xs jp term edge i d e t big
  let z : I := ⟨(i,e),d,t⟩
  have w : b z ≤ B := (Finset.single_le_sum (fun l _ => nn l) (Finset.mem_univ z)).trans
    (le_add_of_nonneg_left zero_le_one)
  have l := mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2)
  have h := price z v x J vp vs xp xs jp term edge
    ((mul_le_mul_of_nonneg_right l jp).trans (big _ rfl))
  rw [ambientExpansion,show ambientCounts Y i = Y ⟨i,(Finset.mem_filter.mp d).1⟩ from
    dite_eq_left (Finset.mem_filter.mp d).1]
  exact h.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by have := low z; linarith) l) (by norm_num))

end SpatialBarrier.Network

end

/-! ### ExpansionThreshold -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A D : Finset S} {i : S}

theorem routeThreshold (N : Network S E) (A D : Finset S) (i : S) {K B : ℝ}
    (kp : 0 ≤ K) (bp : 0 ≤ B) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (u : S → ℝ) (J : ℝ),
      (∀ k, 0 < u k) → (∀ k ∈ A, u k ≤ 1) → 0 ≤ J →
      (∀ e, monomial (missingPart A u) (N.src e) ≤
        K*(monomial (missingPart A u) (N.dst e)+J)) →
      i ∈ A → H*J < u i → ∀ j ∈ A, ReflTransGen (N.route A D) i j → B*J ≤ u j := by
  classical
  let I := {j // ReflTransGen (N.route A D) i j}
  choose C cp f using fun j : I => expansionCost (transferPath (routeTransfer j.property)) kp
  let L := ∑ j, C j
  have t : 0 ≤ L := Finset.sum_nonneg fun j _ => cp j
  refine ⟨1+L*(B+1),le_add_of_nonneg_right (by positivity),?_⟩
  intro u J up sm jp edge m big j b path
  let a : I := ⟨j,path⟩
  have h := f a u J up sm jp edge
  change monomial (missingPart A u) (unitCount i) ≤
    C a * (monomial (missingPart A u) (unitCount j) + J) at h
  rw [missingUnit u m,missingUnit u b] at h
  by_contra! x
  have y := h.trans ((mul_le_mul_of_nonneg_left (add_le_add x.le le_rfl) (cp a)).trans
    (mul_le_mul_of_nonneg_right (show C a ≤ L from
      Finset.single_le_sum (fun k _ => cp k) (Finset.mem_univ a)) (by positivity)))
  linarith only [big,y,jp]

end SpatialBarrier.Network

end

/-! ### FaceTie -/

section

open Real Relation SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem faceTie {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (x : F → ℝ) (xp : ∀ k, 0 < x k) (D : (F → ℝ) →L[ℝ] ℝ)
    (B : ℝ) (i : S) (hi : i ∈ donors A F) (free : ¬ N.Marked A i)
    (near : ∀ j ∈ donors A F, ReflTransGen (N.route A (donors A F)) i j →
      ∀ e, projection A (N.src e) = unitCount j →
      |log (monomial x (expandCounts (ambientCounts Y) (projection A (N.dst e)))) -
        log (monomial x (ambientCounts Y j))| ≤ B)
    (sel : ∀ j e,
      let v := exponentGap (expandCounts (ambientCounts Y) (projection A (N.dst e))) (ambientCounts Y j)
      let w := exponentGap (ambientCounts Y j) (expandCounts (ambientCounts Y) (projection A (N.dst e)))
      (0 < D (castDirection v) → B < logScore x v) ∧
      (0 < D (castDirection w) → B < logScore x w)) :
    (∑ k, N.faceYield A F u M n i k * D (Pi.single k 1)) =
      D (fun k => (ambientCounts Y i k : ℝ)) := by
  let T := donors A F
  let U := {j | ReflTransGen (N.route A T) i j}
  let f := fun k => D (Pi.single k 1)
  let V := N.donorPrice A T u M n (terminalBill A F f)
  let L := N.donorPrice A T u M n (fun _ => 1)
  have h := N.physicalRouting A T p ub
  rw [← yieldBill c p ub n f i hi]
  refine canonicalYield (fun e => projection A (N.dst e)) (ambientCounts Y) U x xp D B V L
    (pricePositive c p ub n) ?_ sel i (.refl)
  intro j m
  have r : ReflTransGen (N.route A T) i j := m
  by_cases b : j ∈ T
  · have a : ¬ N.Marked A j := fun z => free (z.predecessor (routeTransfer r))
    refine Or.inr ⟨N.singletonRates A u j,h.pos j b,?_,?_,?_⟩
    · have zero : terminalBill A F f j = 0 := by simp [terminalBill,tagOff j b]
      exact (pricedBranch c p ub n _ j b a).trans (by rw [zero,neg_zero])
    · exact (pricedBranch c p ub n (fun _ => 1) j b a).trans_lt (by norm_num)
    intro e t
    have src := (h.support j b e).mp t
    exact ⟨fun k y => r.tail (.inr ⟨b,e,src,y⟩),near j b r e src⟩
  exact Or.inl ((pricedLeaf c p ub n _ j b).trans
    ((ambientLeaf fam leaf f j b).trans (leafLinear D _)))

end SpatialBarrier.Network

end

/-! ### LargeTie -/

section

open Real Relation SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ}

def GapTest (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (Y : A → F → ℕ) (x : F → ℝ) (D : (F → ℝ) →L[ℝ] ℝ) (B : ℝ) :=
  ∀ j e,
    let v := exponentGap (expandCounts (ambientCounts Y) (projection A (N.dst e))) (ambientCounts Y j)
    let w := exponentGap (ambientCounts Y j) (expandCounts (ambientCounts Y) (projection A (N.dst e)))
    (0 < D (castDirection v) → B < logScore x v) ∧
    (0 < D (castDirection w) → B < logScore x w)

theorem largeTie {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (qp : ∀ i, 0 < q i) (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (i : S) (hi : i ∈ donors A F) {K : ℝ} (kp : 0 ≤ K) :
    ∃ B ε H : ℝ, 0 < ε ∧ 1 ≤ H ∧ ∀ (u : S → ℝ) (x : F → ℝ) (J : ℝ),
      (∀ j, 0 < u j) → (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
      (∀ j ∈ A, u j ≤ ε) → (∀ k, 0 < x k) → (∀ k, x k ≤ 1) →
      N.dissipation u q ≤ J → H*J < u i →
      (∀ j (k : F), j ∈ k.val → TwoWay K J (u j.val) (x k)) →
      (∀ j a, donorSteps (N.departure A) F j a →
        TwoWay K J (u j.val) (monomial (fun l : A => u l.val) a)) →
      ∀ (D : (F → ℝ) →L[ℝ] ℝ), N.GapTest A F Y x D B →
      ∀ (w : S → ℝ), (∀ j, j ∉ A → 0 < w j) → (∀ j, j ∉ A → w j ≤ M j) →
      ∀ n, (∑ k, N.faceYield A F w M n i k * D (Pi.single k 1)) =
        D (fun k => (ambientCounts Y i k : ℝ)) := by
  have a := (Finset.mem_filter.mp hi).1
  by_cases z : N.Marked A i
  · obtain ⟨ε,C,t,r,g⟩ := markedBound qp lp mp a z
    refine ⟨0,ε,1+C,t,le_add_of_nonneg_right r,?_⟩
    intro u x J up l m sm _ _ d big
    exact (big.not_ge ((g u up l m sm).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) d (N.entropyPositive qp up)
        (by positivity)))).elim
  obtain ⟨B,bp,ratio⟩ := ratioUniform c kp
  obtain ⟨C,cp,edge⟩ := N.boxArrows qp lp mp
  obtain ⟨H,hp,floor⟩ := N.routeThreshold A (donors A F) i cp
    (show 0 ≤ 2*B by linarith)
  refine ⟨2*log (2*B),1,H,one_pos,hp,?_⟩
  intro u x J up l m sm xp xs d big term step D sel w wp wb n
  have jp := (N.entropyPositive qp up).trans d
  have y := floor u J up sm jp (fun e => (edge u up l m e).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl d) cp)) a big
  refine faceTie fam c leaf wp wb n x xp D _ i hi z ?_ sel
  intro j b r e src
  refine ratio (fun k => u k.val) x J (fun k => up k.val) (fun k => sm _ k.property) xp xs jp
    term step j b e src ?_
  rintro k rfl
  exact y _ k.property r

end SpatialBarrier.Network

end

/-! ### FaceEstimate -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ}

theorem Balanced.faceEstimate (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (ne : A.Nonempty) (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    {V : ℝ} (vp : 1 ≤ V) :
    ∃ F : Finset (Finset A), F.Nonempty ∧ terminalFamily (departureSupport (N.departure A)) F ∧
      ∃ Y : A → F → ℕ, (∀ i, Completion (donorSteps (N.departure A) F)
        (fun j (k : F) => j ∈ k.val) i (Y i)) ∧
      (∀ i (k : F), i ∈ k.val → Y i = Pi.single k 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S → ℝ) (x : F → ℝ) (T J : ℝ),
        (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
        (∀ i ∈ A, u i ≤ T) → (∀ k, 0 < x k) → (∀ k, x k ≤ T) →
        0 ≤ T → T ≤ 1 → N.dissipation u q ≤ J →
        (∀ k : F, ∃ i ∈ k.val, TwoWay V J (u i.val) (x k)) →
        (∀ i : A, TwoWay C J (u i.val) (monomial x (Y i))) ∧
        ∀ a : S → ℕ, 2 ≤ ∑ i ∈ A, a i → TwoWay (productFactor (restrictedCounts A a) C)
          (T*J) (monomial (missingPart A u) a) (monomial x (expandCounts Y (restrictedCounts A a))) := by
  classical
  obtain ⟨F,fn,fam,Y,y,leaf,_⟩ := N.facePacking A ne cut
  obtain ⟨d,dp,b⟩ := h.boxDeparture lp mp
  let X := Σ k : F, ↥k.val × ↥k.val
  choose c cp z using fun r : X => h.terminalCompare lp mp (fam.1 _ r.1.property) r.2.1 r.2.2
  let H := ∑ r, c r
  have hp : 0 ≤ H := Finset.sum_nonneg fun r _ => cp r
  let K := (1+H)*(1+V)+d
  have v := zero_le_one.trans vp
  have kp : 0 ≤ K := by unfold K; positivity
  obtain ⟨C,p,a⟩ := Completion.uniform y (fun _ _ e => N.departureNonzero A cut _ _ e.1) kp
  refine ⟨F,fn,fam,Y,y,leaf,C,p,?_⟩
  intro u x T J up l m ut xp xt tp tu paid rep
  have jp := (N.entropyPositive h.1 up).trans paid
  have sm (i) (hi : i ∈ A) := (ut i hi).trans tu
  have step (k : F) (i j : k.val) : u i.val.val ≤ H*(u j.val.val+J) := by
    let r : X := ⟨k,i,j⟩
    have e : c r ≤ H := Finset.single_le_sum (fun l _ => cp l) (Finset.mem_univ r)
    exact (z r u up l m sm).trans (mul_le_mul e (add_le_add le_rfl paid)
      (add_nonneg (up _).le (N.entropyPositive h.1 up)) hp)
  have term (i : A) (k : F) (hi : i ∈ k.val) : TwoWay K J (u i.val) (x k) := by
    obtain ⟨j,hj,r⟩ := rep k
    have t : TwoWay H J (u i.val) (u j.val) :=
      ⟨step k ⟨i,hi⟩ ⟨j,hj⟩,step k ⟨j,hj⟩ ⟨i,hi⟩⟩
    have e := t.trans r hp v jp (up _).le (xp _).le
    exact ⟨e.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dp) (add_nonneg (xp _).le jp)),
      e.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dp) (add_nonneg (up _).le jp))⟩
  have edge (i : A) (w : A → ℕ) (e : donorSteps (N.departure A) F i w) :
      TwoWay K J (u i.val) (monomial (fun j : A => u j.val) w) := by
    have r := b u up l m sm i w e.1
    have f : d ≤ K := le_add_of_nonneg_left (by positivity : 0 ≤ (1+H)*(1+V))
    have s := N.entropyPositive h.1 up
    have w' := monomialPos (u := fun j : A => u j.val) (fun j => up _) w
    exact ⟨r.1.trans (mul_le_mul f (add_le_add le_rfl paid) (add_nonneg w'.le s) kp),
      r.2.trans (mul_le_mul f (add_le_add le_rfl paid) (add_nonneg (up _).le s) kp)⟩
  have r := a (fun i => u i.val) x J T (fun i => up _) (fun i => ut _ i.property) xp xt jp tp tu term edge
  refine ⟨r.1,fun w high => ?_⟩
  rw [← restrictedMass]
  exact r.2 _ (high.trans_eq (Finset.sum_attach A w).symm)

end SpatialBarrier.Network

end

/-! ### FaceInputs -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ} {F : Finset (Finset A)}

theorem Balanced.faceInputs (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    {V : ℝ} (vp : 1 ≤ V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : S → ℝ) (x : F → ℝ) (J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → (∀ k, 0 < x k) → N.dissipation u q ≤ J →
      (∀ k : F, ∃ i ∈ k.val, TwoWay V J (u i.val) (x k)) →
      (∀ j (k : F), j ∈ k.val → TwoWay K J (u j.val) (x k)) ∧
      (∀ j a, donorSteps (N.departure A) F j a →
        TwoWay K J (u j.val) (monomial (fun l : A => u l.val) a)) := by
  classical
  obtain ⟨d,dp,b⟩ := h.boxDeparture lp mp
  let X := Σ k : F, ↥k.val × ↥k.val
  choose c cp z using fun r : X => h.terminalCompare lp mp (fam.1 _ r.1.property) r.2.1 r.2.2
  let H := ∑ r, c r
  have hp : 0 ≤ H := Finset.sum_nonneg fun r _ => cp r
  let K := (1+H)*(1+V)+d
  have v := zero_le_one.trans vp
  have kp : 0 ≤ K := by unfold K; positivity
  refine ⟨K,kp,?_⟩
  intro u x J up l m sm xp paid rep
  have jp := (N.entropyPositive h.1 up).trans paid
  have step (k : F) (i j : k.val) : u i.val.val ≤ H*(u j.val.val+J) := by
    let r : X := ⟨k,i,j⟩
    have e : c r ≤ H := Finset.single_le_sum (fun l _ => cp l) (Finset.mem_univ r)
    exact (z r u up l m sm).trans (mul_le_mul e (add_le_add le_rfl paid)
      (add_nonneg (up _).le (N.entropyPositive h.1 up)) hp)
  have term (i : A) (k : F) (hi : i ∈ k.val) : TwoWay K J (u i.val) (x k) := by
    obtain ⟨j,hj,r⟩ := rep k
    have t : TwoWay H J (u i.val) (u j.val) :=
      ⟨step k ⟨i,hi⟩ ⟨j,hj⟩,step k ⟨j,hj⟩ ⟨i,hi⟩⟩
    have e := t.trans r hp v jp (up _).le (xp _).le
    exact ⟨e.1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dp) (add_nonneg (xp _).le jp)),
      e.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dp) (add_nonneg (up _).le jp))⟩
  have edge (i : A) (w : A → ℕ) (e : donorSteps (N.departure A) F i w) :
      TwoWay K J (u i.val) (monomial (fun j : A => u j.val) w) := by
    have r := b u up l m sm i w e.1
    have f : d ≤ K := le_add_of_nonneg_left (by positivity : 0 ≤ (1+H)*(1+V))
    have s := N.entropyPositive h.1 up
    have w' := monomialPos (u := fun j : A => u j.val) (fun j => up _) w
    exact ⟨r.1.trans (mul_le_mul f (add_le_add le_rfl paid) (add_nonneg w'.le s) kp),
      r.2.trans (mul_le_mul f (add_le_add le_rfl paid) (add_nonneg (up _).le s) kp)⟩
  exact ⟨term,edge⟩

end SpatialBarrier.Network

end

/-! ### ResidentTie -/

section

open Real Filter Topology
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ}

theorem Balanced.residentTie (h : N.Balanced q) {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (i : S) (hi : i ∈ donors A F) {V : ℝ} (vp : 1 ≤ V) :
    ∃ B ε H : ℝ, 0 < ε ∧ 1 ≤ H ∧ ∀ (u : S → ℝ) (x : F → ℝ) (J : ℝ),
      (∀ j, 0 < u j) → (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
      (∀ j ∈ A, u j ≤ ε) → (∀ k, 0 < x k) → (∀ k, x k ≤ 1) →
      N.dissipation u q ≤ J → H*J < u i →
      (∀ k : F, ∃ j ∈ k.val, TwoWay V J (u j.val) (x k)) →
      ∀ (D : (F → ℝ) →L[ℝ] ℝ), N.GapTest A F Y x D B →
      ∀ (w : S → ℝ), (∀ j, j ∉ A → 0 < w j) → (∀ j, j ∉ A → w j < M j) →
      ∀ n, HasFDerivAt (fun y => ∑ k, N.faceYield A F y M n i k * D (Pi.single k 1))
        (0 : (S → ℝ) →L[ℝ] ℝ) w := by
  obtain ⟨K,kp,z⟩ := h.faceInputs lp mp fam vp
  obtain ⟨B,ε,H,ep,hp,t⟩ := largeTie fam c leaf h.1 lp mp i hi kp
  refine ⟨B,min ε 1,H,lt_min ep one_pos,hp,?_⟩
  intro u x J up l m sm xp xs d big rep D sel w wp wb n
  obtain ⟨a,b⟩ := z u x J up l m (fun j e => (sm j e).trans (min_le_right _ _)) xp d rep
  have f := t u x J up l m (fun j e => (sm j e).trans (min_le_left _ _)) xp xs d big a b D sel
  have q : ∀ᶠ y in 𝓝 w, ∀ j, j ∉ A → 0 < y j ∧ y j ≤ M j := by
    refine eventually_all.mpr fun j => ?_
    by_cases v : j ∈ A
    · exact Eventually.of_forall fun _ t => (t v).elim
    have e := (continuous_apply j : Continuous (fun a : S → ℝ => a j)).continuousAt (x := w)
    filter_upwards [e.eventually (Ioo_mem_nhds (wp j v) (wb j v))] with y z
    exact fun _ => ⟨z.1,z.2.le⟩
  refine (hasFDerivAt_const (𝕜 := ℝ) (D (fun k => (ambientCounts Y i k : ℝ))) w).congr_of_eventuallyEq ?_
  filter_upwards [q] with y r
  exact f y (fun j e => (r j e).1) (fun j e => (r j e).2) n

end SpatialBarrier.Network

end

/-! ### TraceHighPrices -/

section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ}

noncomputable def heightPrice (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (D : (F → ℝ) →L[ℝ] ℝ) :=
  N.donorPrice A (donors A F) u M n (terminalBill A F (fun k => D (Pi.single k 1)))

theorem Balanced.highPrices (h : N.Balanced q) {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {V : ℝ} (vp : 1 ≤ V) :
    ∃ B ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (u : S → ℝ) (x : F → ℝ) (T J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → T ≤ ε → (∀ k, 0 < x k) → (∀ k, x k ≤ 1) →
      N.dissipation u q ≤ J → (∀ k : F, ∃ i ∈ k.val, TwoWay V J (u i.val) (x k)) →
      ∀ (D : (F → ℝ) →L[ℝ] ℝ), N.GapTest A F Y x D B →
      ∀ a : S → ℕ, 2 ≤ ∑ i ∈ A, a i → C*J*T < monomial (missingPart A u) a →
      ∀ i ∈ A, 0 < a i → ¬ N.Marked A i ∧ ∀ n,
        N.heightPrice A F u M n D i = D (fun k => (ambientCounts Y i k : ℝ)) := by
  classical
  obtain ⟨K,kp,z⟩ := h.faceInputs lp mp fam vp
  let R := donors A F
  choose b e d ep dp law using fun i : R => largeTie fam c leaf h.1 lp mp i.val i.property kp
  obtain ⟨ε,t,w⟩ := Frame.commonSmall e ep
  let H := 1 + ∑ i, d i
  have dn (i) := zero_le_one.trans (dp i)
  have hp : 1 ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => dn i)
  obtain ⟨δ,C,δp,cl,sep⟩ := h.highSeparation lp mp (zero_le_one.trans hp)
  refine ⟨∑ i, |b i|,min δ (min ε 1),C,lt_min δp (lt_min t one_pos),hp.trans cl,?_⟩
  intro u x T J up l m tube sm xp xs paid rep D gap a high big i hi y
  obtain ⟨bound,free⟩ := sep u T J up l m tube (sm.trans (min_le_left _ _)) paid a high big i hi y
  refine ⟨free,fun n => ?_⟩
  let f := fun k => D (Pi.single k 1)
  have p (j) (o : j ∉ A) := (lp j o).trans_le (l j o)
  by_cases r : i ∈ R
  · let j : R := ⟨i,r⟩
    have bj : b j ≤ ∑ i, |b i| := (le_abs_self _).trans
      (Finset.single_le_sum (fun a _ => abs_nonneg (b a)) (Finset.mem_univ j))
    have dj : d j ≤ H := (Finset.single_le_sum (fun a _ => dn a) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
    have q' : N.GapTest A F Y x D (b j) := fun x e =>
      ⟨fun s => bj.trans_lt ((gap x e).1 s),fun s => bj.trans_lt ((gap x e).2 s)⟩
    have te := sm.trans (min_le_right _ _)
    obtain ⟨term,step⟩ := z u x J up l m
      (fun k o => (tube k o).trans (te.trans (min_le_right _ _))) xp paid rep
    refine (yieldBill c p m n f i r).trans ?_
    exact law j u x J up l m
      (fun k o => (tube k o).trans ((te.trans (min_le_left _ _)).trans (w j).le)) xp xs paid
      ((mul_le_mul_of_nonneg_right dj ((N.entropyPositive h.1 up).trans paid)).trans_lt bound)
      term step D q' u p m n
  exact (pricedLeaf c p m n (terminalBill A F f) i r).trans ((ambientLeaf fam leaf f i r).trans (leafLinear D _))

end SpatialBarrier.Network

end

/-! ### TraceHighBound -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ}

theorem Balanced.linkComparison (h : N.Balanced q) {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {V : ℝ} (vp : 1 ≤ V) (P : Finset (S → ℕ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (u : S → ℝ) (x : F → ℝ) (T J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ 1 → (∀ k, 0 < x k) → (∀ k, x k ≤ T) →
      N.dissipation u q ≤ J → (∀ k : F, ∃ i ∈ k.val, TwoWay V J (u i.val) (x k)) →
      ∀ a ∈ P, (∀ i, i ∉ A → a i = 0) → 2 ≤ ∑ i ∈ A, a i →
        TwoWay K (T*J) (monomial (missingPart A u) a)
          (monomial x (expandCounts (ambientCounts Y) a)) := by
  classical
  obtain ⟨B,bp,z⟩ := h.faceInputs lp mp fam vp
  obtain ⟨C,cp,f⟩ := Completion.uniform c (fun _ _ e => N.departureNonzero A cut _ _ e.1) bp
  let R := fun a => productFactor (restrictedCounts A a) C
  have rp (a) : 0 ≤ R a := productFactorPos _ cp
  let K := 1 + ∑ a ∈ P, R a
  refine ⟨K,le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => rp a),?_⟩
  intro u x T J up l m tube tp tu xp xt paid rep a ha supp high
  obtain ⟨term,step⟩ := z u x J up l m (fun i b => (tube i b).trans tu) xp paid rep
  have jp := (N.entropyPositive h.1 up).trans paid
  have w := (f (fun i : A => u i.val) x J T (fun i => up i.val)
    (fun i => tube _ i.property) xp xt jp tp tu term step).2
    (restrictedCounts A a) (high.trans_eq (Finset.sum_attach A a).symm)
  have d : R a ≤ K := (Finset.single_le_sum (fun b _ => rp b) ha).trans
    (le_add_of_nonneg_left zero_le_one)
  have proj : projection A a = a := by
    funext i
    by_cases b : i ∈ A
    · exact ite_eq_left b
    exact (ite_eq_right b).trans (supp i b).symm
  have eq := ambientExpansion Y a
  rw [proj] at eq
  rw [eq,← restrictedMass]
  have y := monomialPos xp (expandCounts Y (restrictedCounts A a))
  have v := monomialPos (u := fun j : A => u j.val) (fun i => up _) (restrictedCounts A a)
  exact ⟨w.1.trans (mul_le_mul_of_nonneg_right d (add_nonneg y.le (mul_nonneg tp jp))),
    w.2.trans (mul_le_mul_of_nonneg_right d (add_nonneg v.le (mul_nonneg tp jp)))⟩

theorem TwoWay.linkBounds {a b K W p z : ℝ} (h : TwoWay K z a b)
    (kp : 1 ≤ K) (zp : 0 ≤ z) (big : 2*K*z ≤ a)
    (pp : 0 < p) (pu : p ≤ 1) (floor : 1 ≤ W*p) :
    (1/(2*K))*b ≤ a/p ∧ a/p ≤ (2*K*W)*b := by
  have c : 0 < 2*K := by linarith
  have ap := (mul_nonneg c.le zp).trans big
  obtain ⟨u,v⟩ := h.absorb kp zp big
  constructor
  · have s := div_le_div_of_nonneg_left ap pp pu
    rw [div_one] at s
    rw [one_div,inv_mul_le_iff₀ c]
    exact v.trans (mul_le_mul_of_nonneg_left s c.le)
  rw [div_le_iff₀ pp]
  refine u.trans ((le_mul_of_one_le_right (ap.trans u) floor).trans_eq ?_)
  ring

end SpatialBarrier.Network

end

/-! ### TraceHighCore -/

section

open SpatialBarrier.Frame Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

noncomputable def linkGap (Y : A → F → ℕ) (a b : S → ℕ) :=
  exponentGap (expandCounts (ambientCounts Y) a) (expandCounts (ambientCounts Y) b)

def LinkTest (P : Finset (S → ℕ)) (Y : A → F → ℕ) (x : F → ℝ)
    (D : (F → ℝ) →L[ℝ] ℝ) (B : ℝ) :=
  ∀ a ∈ P, ∀ b ∈ P, 0 < D (castDirection (linkGap Y a b)) → B < logScore x (linkGap Y a b)

noncomputable def linkPair (N : Network S E) (A : Finset S) (r : S → ℕ)
    (u : S → ℝ) (z : S → ℝ) :=
  ∑ e ∈ N.linkHigh A r, N.flux u e *
    (charge (projection A (N.dst e)) z - charge (projection A (N.src e)) z)

def LinkCore (N : Network S E) (A : Finset S) (r : S → ℕ)
    {F : Finset (Finset A)} (Y : A → F → ℕ) (M : S → ℝ) (U : Set (S → ℝ)) (K : ℝ) :=
    ∃ B : ℝ, ∀ u ∈ U, (∀ i, i ∉ A → u i ≤ M i) →
      ∀ (x : F → ℝ) (D : (F → ℝ) →L[ℝ] ℝ) (n : ℕ) (z : ℝ), 0 ≤ z → (∀ k, 0 < x k) →
      LinkTest (N.linkage A r) Y x D B →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i →
        (2*K*z ≤ monomial (missingPart A u) a) ∧
        TwoWay K z (monomial (missingPart A u) a) (monomial x (expandCounts (ambientCounts Y) a)) ∧
        ∀ i ∈ A, 0 < a i → ¬ N.Marked A i ∧
          N.heightPrice A F u M n D i = D (fun k => (ambientCounts Y i k : ℝ))) →
      0 ≤ N.linkPair A r u (N.heightPrice A F u M n D)

theorem Balanced.linkCore (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    {K : ℝ} (kp : 1 ≤ K) :
    N.LinkCore A r Y M U K := by
  classical
  let P := fun a : N.linkage A r => 2 ≤ ∑ i ∈ A, a.val i
  let V := {a // P a}
  let I := {a // ¬P a}
  let f : V ⊕ I ≃ ↥(N.linkage A r) := Equiv.sumCompl P
  let v : V := ⟨⟨r,memLinkage.mpr .refl⟩,high⟩
  have upper (i : V) : 2 ≤ ∑ k ∈ A, linkPoint f (.inl i) k := i.property
  have lower (i : I) : ¬ 2 ≤ ∑ k ∈ A, linkPoint f (.inr i) k := i.property
  obtain ⟨W,wp,law⟩ := h.linkUniform f U compact pos
  have cp : 0 < 2*K := by linarith
  have wt := zero_lt_one.trans_le wp
  refine ⟨log ((2*K*W)/(1/(2*K))),?_⟩
  intro u b ub x D n z zp xp sel data
  obtain ⟨pr,_,bal,prob⟩ := law u b
  let H := fun a => charge a (N.heightPrice A F u M n D)
  let w := fun i : V => expandCounts (ambientCounts Y) (linkPoint f (.inl i))
  let a := fun i : V => monomial (missingPart A u) (linkPoint f (.inl i))
  have out (y) (m : y ∈ N.linkage A r) (j) (p : 0 < y j) : j ∈ A := by
    by_contra o
    exact p.ne' ((memLinkage.mp m).support s j o)
  have free (y) (t : N.linked A r y) (d : 2 ≤ ∑ i ∈ A, y i) (j) (p : 0 < y j) :=
    ((data y (memLinkage.mpr t) d).2.2 j (out _ (memLinkage.mpr t) _ p) p).1
  unfold linkPair
  rw [← linkFlux f upper lower u H]
  refine harmonicSelector (h.linkStrong f (pos u b)) v pr (fun i => (prob i).1) bal
    a (H ∘ linkPoint f) ?_ w x xp D ?_ (one_div_pos.mpr cp) (mul_pos cp wt) le_rfl ?_ ?_
  · intro i
    obtain ⟨j,m,t,e⟩ := h.lowDonor fam cut s high free
      (memLinkage.mp (f (.inr i)).property) (lower i)
    exact linkHarmonic c (pos u b) ub n _ f _ j m t e
  · intro i
    have m := (f (.inl i)).property
    exact expansionCharge (ambientCounts Y) (linkPoint f (.inl i)) _ D
      (fun j p => ((data _ m (upper i)).2.2 j (out _ m j p) p).2)
  · intro i
    obtain ⟨d,t,_⟩ := data _ (f (.inl i)).property (upper i)
    obtain ⟨p,l,g⟩ := prob (.inl i)
    exact t.linkBounds kp zp d p l g
  intro i j
  exact sel _ (f (.inl i)).property _ (f (.inl j)).property

end SpatialBarrier.Network

end

/-! ### TraceHighField -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ} {Y : A → F → ℕ}

noncomputable def linkCoeff (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (k : F) (i : S) :=
  if i ∈ donors A F then N.faceYield A F u M n i k else tag A F i k

noncomputable def linkField (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M : S → ℝ) (n : ℕ) (k : F) :=
  N.linkPair A r u (N.linkCoeff A F u M n k)

theorem linkPairLinear (N : Network S E) (A : Finset S) (r : S → ℕ)
    (u : S → ℝ) (F : Finset (Finset A)) (v : F → ℝ) (z : F → S → ℝ) :
    N.linkPair A r u (fun i => ∑ k, v k * z k i) =
      ∑ k, v k * N.linkPair A r u (z k) := by
  have t (a : S → ℕ) : charge a (fun i => ∑ k, v k * z k i) =
      ∑ k, v k * charge a (z k) := by
    simp only [charge,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [linkPair,t,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sub,mul_left_comm]

theorem linkPairField
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (r : S → ℕ) (n : ℕ) (D : (F → ℝ) →L[ℝ] ℝ) :
    N.linkPair A r u (N.heightPrice A F u M n D) =
      ∑ k, D (Pi.single k 1) * N.linkField A r F u M n k := by
  classical
  let g := fun k => D (Pi.single k 1)
  have eq : N.heightPrice A F u M n D =
      fun i => ∑ k, g k * N.linkCoeff A F u M n k i := by
    funext i
    change N.donorPrice A (donors A F) u M n (terminalBill A F g) i = _
    by_cases b : i ∈ donors A F
    · rw [yieldBill c p ub n g i b]
      exact Finset.sum_congr rfl fun k _ => by rw [linkCoeff,ite_eq_left b,mul_comm]
    rw [pricedLeaf c p ub n _ i b,terminalBill]
    exact Finset.sum_congr rfl fun k _ => by rw [linkCoeff,ite_eq_right b,mul_comm]
  rw [eq]
  exact N.linkPairLinear A r u F g _

theorem linkFieldPhysical (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M : S → ℝ) (n : ℕ) (k : F) :
    N.linkField A r F u M n k =
      ∑ i ∈ A, N.linkCoeff A F u M n k i *
        ∑ e ∈ N.linkHigh A r, N.flux u e * ((N.dst e i : ℝ) - N.src e i) := by
  simp only [linkField,linkPair,charge,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ A) ?_).symm ?_
  · intro i _ out
    simp [projection,out]
  refine Finset.sum_congr rfl fun i m => Finset.sum_congr rfl fun e _ => ?_
  simp only [projection,ite_eq_left m]
  ring

end SpatialBarrier.Network

end

/-! ### TraceHighFull -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

noncomputable def linkExtend (N : Network S E) (A : Finset S) (r : S → ℕ)
    (z : S → ℝ) (x : S → ℕ) : ℝ := by
  classical
  exact if projection A x ∈ N.linkage A r then charge (projection A x) z else 0

theorem Balanced.linkClosed (h : N.Balanced q) (A : Finset S) (r : S → ℕ) (e : E) :
    projection A (N.src e) ∈ N.linkage A r ↔ projection A (N.dst e) ∈ N.linkage A r := by
  rw [memLinkage,memLinkage]
  have s : N.linked A (projection A (N.src e)) (projection A (N.dst e)) :=
    .single ⟨e,rfl,rfl⟩
  exact ⟨fun a => a.trans s,fun b => b.trans (h.linkSymm s)⟩

theorem Balanced.fullPair (h : N.Balanced q) (u z : S → ℝ)
    (harm : ∀ i : N.linkage A r, ¬ 2 ≤ ∑ k ∈ A, i.val k →
      rateChange (N.linkRates A (fun x : N.linkage A r => x.val) u)
        (fun x => charge x.val z) i = 0) :
    N.linkPair A r u z = ∑ e, N.flux u e *
      (N.linkExtend A r z (N.dst e) - N.linkExtend A r z (N.src e)) := by
  classical
  let P := fun a : N.linkage A r => 2 ≤ ∑ i ∈ A, a.val i
  let V := {a // P a}
  let I := {a // ¬P a}
  let f : V ⊕ I ≃ ↥(N.linkage A r) := Equiv.sumCompl P
  let H := fun x => charge x z
  have upper (i : V) : 2 ≤ ∑ k ∈ A, linkPoint f (.inl i) k := i.property
  have lower (i : I) : ¬ 2 ≤ ∑ k ∈ A, linkPoint f (.inr i) k := i.property
  let J := N.linkRates A (linkPoint f) u
  let b := fun i => monomial (missingPart A u) (linkPoint f i) *
    rateChange J (H ∘ linkPoint f) i
  have low (i : I) : b (.inr i) = 0 := by
    have t := harm (f (.inr i)) (lower i)
    have y : rateChange J (H ∘ linkPoint f) (.inr i) = 0 := by
      refine Eq.trans ?_ t
      exact f.sum_comp (fun j => N.linkRates A Subtype.val u j (f (.inr i)) *
        (H j.val - H (f (.inr i)).val))
    simp only [b,y,mul_zero]
  have eq : ∑ j, b j = N.linkPair A r u z := by
    rw [Fintype.sum_sum_type]
    simp only [low,Finset.sum_const_zero,add_zero]
    exact linkFlux f upper lower u H
  rw [← eq]
  unfold b J
  simp_rw [linkChange,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases a : projection A (N.src e) ∈ N.linkage A r
  · obtain ⟨j,t⟩ := f.surjective ⟨_,a⟩
    have d : linkPoint f j = projection A (N.src e) := congrArg Subtype.val t
    rw [Finset.sum_eq_single j]
    · rw [d,ite_eq_left rfl,projectMass]
      simp only [linkExtend,ite_eq_left a,ite_eq_left ((h.linkClosed A r e).mp a),H,flux]
      rw [← splitMass A u (N.src e)]
      ring
    · intro k _ nk
      have w : projection A (N.src e) ≠ linkPoint f k :=
        fun y => nk (f.injective (Subtype.ext (y.symm.trans d.symm)))
      rw [ite_eq_right w,mul_zero]
    simp
  have t : projection A (N.dst e) ∉ N.linkage A r := fun y => a ((h.linkClosed A r e).mpr y)
  simp only [linkExtend,ite_eq_right a,ite_eq_right t,sub_zero,mul_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  have z' : projection A (N.src e) ≠ linkPoint f j := fun w => a (w.symm ▸ (f j).property)
  rw [ite_eq_right z',mul_zero]

end SpatialBarrier.Network

end

/-! ### TraceHighSquare -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.fullField (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) (k : F) :
    N.linkField A r F u M n k =
      ∑ e, N.flux u e * (N.linkExtend A r (N.linkCoeff A F u M n k) (N.dst e) -
        N.linkExtend A r (N.linkCoeff A F u M n k) (N.src e)) := by
  classical
  apply h.fullPair
  intro i sm
  obtain ⟨a,b,z,eq⟩ := h.lowDonor fam cut s high free (memLinkage.mp i.property) sm
  let g := fun j : F => if j = k then (1:ℝ) else 0
  have e : terminalBill A F g = fun y => tag A F y k := by
    ext y
    simp [terminalBill,g,mul_ite]
  have w : N.linkCoeff A F u M n k =
      N.donorPrice A (donors A F) u M n (terminalBill A F g) := by
    rw [e]
    funext j
    by_cases m : j ∈ donors A F
    · rw [linkCoeff,ite_eq_left m,physicalYield c p ub n k j m]
    rw [linkCoeff,ite_eq_right m,pricedLeaf c p ub n _ j m]
  rw [w]
  exact linkHarmonic c p ub n g (Equiv.refl _) i a b z eq

theorem Balanced.linkFieldSquare (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) (k : F)
    {R : ℝ} (rp : 0 ≤ R)
    (small : ∀ e, N.linked A r (projection A (N.src e)) →
      monomial (u/q) (N.src e) ≤ R ∧ monomial (u/q) (N.dst e) ≤ R) :
    (N.linkField A r F u M n k)^2 ≤
      (∑ e, N.flux q e * (N.linkExtend A r (N.linkCoeff A F u M n k) (N.dst e))^2) *
        (4*R*N.dissipation u q) := by
  classical
  let y := N.linkExtend A r (N.linkCoeff A F u M n k)
  have a (j) : 0 < (u/q) j := div_pos (up j) (h.1 j)
  have t (e) (b : y (N.dst e) ≠ 0) : N.linked A r (projection A (N.src e)) := by
    apply memLinkage.mp
    apply (h.linkClosed A r e).mpr
    by_contra z
    exact b (ite_eq_right z)
  have z := localLinkageError N.src N.dst (N.flux q) (fun e => (N.fluxPos h.1 e).le)
    h.2 (monomial (u/q)) y R (fun _ => monomialPos a _) (fun _ => monomialPos a _)
    rp (fun e b => small e (t e b))
  rw [h.fullField fam c cut s high free (fun i _ => up i) ub n k]
  simpa only [N.fluxScale u q h.1,dissipation,y] using! z

end SpatialBarrier.Network

end

/-! ### TraceHighWitness -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem linkCoeffReach
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (i : S) (nz : N.linkCoeff A F u M n k i ≠ 0) :
    ∀ j ∈ k.val, ReflTransGen (N.Transfer A) i j.val := by
  classical
  have path : N.reachesGroup A F i k := by
    by_cases b : i ∈ donors A F
    · rw [linkCoeff,ite_eq_left b] at nz
      exact Classical.byContradiction fun no => nz ((yieldSupport c p ub n b k).2 no)
    rw [linkCoeff,ite_eq_right b] at nz
    have t : ∃ a ∈ k.val, Subtype.val a = i := by
      by_contra h
      exact nz (ite_eq_right h)
    obtain ⟨a,m,rfl⟩ := t
    exact ⟨a,m,.refl⟩
  obtain ⟨a,m,d⟩ := path
  exact fun j b => (routeTransfer d).trans
    (terminalTransfer (fam.1 _ k.property) a j m b)

theorem Balanced.linkWitness (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (nz : N.linkField A r F u M n k ≠ 0) :
    ∃ a ∈ N.linkage A r, 2 ≤ ∑ j ∈ A, a j ∧
      ∃ i ∈ A, 0 < a i ∧ ∀ j ∈ k.val, ReflTransGen (N.Transfer A) i j.val := by
  classical
  by_contra no
  let P := fun a : N.linkage A r => 2 ≤ ∑ i ∈ A, a.val i
  let V := {a // P a}
  let I := {a // ¬P a}
  let f : V ⊕ I ≃ ↥(N.linkage A r) := Equiv.sumCompl P
  let v : V := ⟨⟨r,memLinkage.mpr .refl⟩,high⟩
  have upper (i : V) : 2 ≤ ∑ j ∈ A, linkPoint f (.inl i) j := i.property
  have lower (i : I) : ¬ 2 ≤ ∑ j ∈ A, linkPoint f (.inr i) j := i.property
  let H := fun a => charge a (N.linkCoeff A F u M n k)
  let J := N.linkRates A (linkPoint f) u
  have zero : H ∘ linkPoint f = 0 := by
    apply ((h.linkStrong f p).boundaryBijective v).1
    rw [map_zero]
    funext i
    cases i with
    | inl i =>
      change H (linkPoint f (.inl i)) = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases Nat.eq_zero_or_pos (linkPoint f (.inl i) j) with a|a
      · simp [a]
      have m := (f (.inl i)).property
      have t : j ∈ A := by
        by_contra o
        exact a.ne' ((memLinkage.mp m).support s j o)
      have z : N.linkCoeff A F u M n k j = 0 := by
        by_contra ne
        exact no ⟨_,m,upper i,j,t,a,linkCoeffReach fam c p ub n k j ne⟩
      rw [z,mul_zero]
    | inr i =>
      change -rateChange J (H ∘ linkPoint f) (.inr i) = 0
      apply neg_eq_zero.mpr
      obtain ⟨j,b,d,eq⟩ := h.lowDonor fam cut s high free
        (memLinkage.mp (f (.inr i)).property) (lower i)
      let g := fun y : F => if y = k then (1:ℝ) else 0
      have e : terminalBill A F g = fun y => tag A F y k := by
        ext y
        simp [terminalBill,g,mul_ite]
      have w : N.linkCoeff A F u M n k =
          N.donorPrice A (donors A F) u M n (terminalBill A F g) := by
        rw [e]
        funext l
        by_cases m : l ∈ donors A F
        · rw [linkCoeff,ite_eq_left m,physicalYield c p ub n k l m]
        rw [linkCoeff,ite_eq_right m,pricedLeaf c p ub n _ l m]
      unfold H
      rw [w]
      exact linkHarmonic c p ub n g f _ j b d eq
  apply nz
  unfold linkField linkPair
  rw [← linkFlux f upper lower u H,zero]
  simp [rateChange]

end SpatialBarrier.Network

end

/-! ### TraceHighFloor -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem transferUniform (N : Network S E) (qp : ∀ i, 0 < q i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (u : S → ℝ) (J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → N.dissipation u q ≤ J →
      ∀ i ∈ A, ∀ j ∈ A, ReflTransGen (N.Transfer A) i j → u i ≤ K*(u j+J) := by
  classical
  let X := {v : S × S // ReflTransGen (N.Transfer A) v.1 v.2}
  choose B bp g using fun v : X => N.boxExpansion qp lp mp (transferPath v.property)
  let K := 1 + ∑ v, B v
  have kp : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => bp v)
  refine ⟨K,kp,?_⟩
  intro u J up l m sm paid i a j b path
  let v : X := ⟨(i,j),path⟩
  have t : monomial (missingPart A u) (unitCount i) ≤
      B v * (monomial (missingPart A u) (unitCount j) + N.dissipation u q) := g v u up l m sm
  rw [missingUnit u a,missingUnit u b] at t
  have d : B v ≤ K := (Finset.single_le_sum (fun y _ => bp y) (Finset.mem_univ v)).trans
    (le_add_of_nonneg_left zero_le_one)
  exact t.trans (mul_le_mul d (add_le_add le_rfl paid)
    (add_nonneg (up j).le (N.entropyPositive qp up)) (zero_le_one.trans kp))

theorem Balanced.linkFloor (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {V : ℝ} (vp : 1 ≤ V) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (u : S → ℝ) (T J Z H : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ ε → N.dissipation u q ≤ J → 0 ≤ H →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T < monomial (missingPart A u) a ∧
        Z ≤ H * monomial (missingPart A u) a) →
      ∀ (k : F) (x : ℝ), 0 < x → (∃ j ∈ k.val, TwoWay V J (u j.val) x) →
      ∀ (w : S → ℝ), (∀ i, i ∉ A → 0 < w i) → (∀ i, i ∉ A → w i ≤ M i) →
      ∀ n, N.linkField A r F w M n k ≠ 0 → Z ≤ H * (C*T*x) := by
  obtain ⟨K,kp,t⟩ := N.transferUniform h.1 lp mp
  let B := 2*K*(V+1)
  have bp : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) kp) (le_add_of_nonneg_left (zero_le_one.trans vp))
  obtain ⟨ε,C,ep,bc,g⟩ := h.highSeparation lp mp (zero_le_one.trans bp)
  refine ⟨min ε 1,C,lt_min ep one_pos,bp.trans bc,?_⟩
  intro u T J Z H up l m tube tp sm paid hp large k x xp rep w p ub n nz
  have free (a) (b : N.linked A r a) (d : 2 ≤ ∑ i ∈ A, a i) (i) (y : 0 < a i) : ¬ N.Marked A i := by
    have a' : i ∈ A := by
      by_contra out
      exact y.ne' (b.support s i out)
    exact (g u T J up l m tube (sm.trans (min_le_left _ _)) paid a d
      (large a (memLinkage.mpr b) d).1 i a' y).2
  obtain ⟨a,b,d,i,hi,y,path⟩ := h.linkWitness fam c cut s high free p ub n k nz
  obtain ⟨j,bj,wj⟩ := rep
  obtain ⟨big,z⟩ := large a b d
  have small (l) (a : l ∈ A) := (tube l a).trans (sm.trans (min_le_right _ _))
  have e := t u J up l m small paid i hi j.val j.property (path j bj)
  have f := spareFactor up small tube d hi y
  have g' : u i ≤ K*(V+1)*(x+J) := by
    linarith only [e,mul_le_mul_of_nonneg_left wj.1 (zero_le_one.trans kp),mul_nonneg
      (zero_le_one.trans kp) xp.le]
  have y' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bc
    ((N.entropyPositive h.1 up).trans paid)) tp).trans big.le
  refine z.trans (mul_le_mul_of_nonneg_left ?_ hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bc tp) xp.le)
  unfold B at y' ⊢
  linarith only [f,y',mul_le_mul_of_nonneg_right g' tp]

end SpatialBarrier.Network

end

/-! ### ProductOscillation -/

section

namespace SpatialBarrier

theorem productOscillation {ι : Type*} (t : Finset ι) (x y : ι → ℝ) {D H : ℝ}
    (hp : 0 ≤ H) (dp : 0 ≤ D) (xp : ∀ i, |x i| ≤ H) (yp : ∀ i, |y i| ≤ H)
    (dist : ∀ i, |x i-y i| ≤ D) :
    |(∏ i ∈ t, x i)-(∏ i ∈ t, y i)| ≤ (t.card : ℝ)*D*H^(t.card-1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have v : |∏ i ∈ t, y i| ≤ H^t.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => yp i)).trans_eq
        (Finset.prod_const _)
    have u := mul_le_mul (xp a) ih (abs_nonneg _) hp
    have w := mul_le_mul (dist a) v (abs_nonneg _) dp
    rw [← abs_mul,mul_sub] at u
    rw [← abs_mul,sub_mul] at w
    refine (abs_sub_le _ (x a*∏ i ∈ t, y i) _).trans ((add_le_add u w).trans_eq ?_)
    cases t.card with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ]
      ring

end SpatialBarrier

end

/-! ### MissingSlots -/

section

open Real
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S]

abbrev MissingSlots (A : Finset S) (a : S → ℕ) := Σ i : A, Fin (a i.val)

omit [Fintype S] in
theorem slotCount (A : Finset S) (a : S → ℕ) :
    Fintype.card (MissingSlots A a) = ∑ i ∈ A, a i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach A a

theorem slotMass (A : Finset S) (a : S → ℕ) (u : S → ℝ) (p : ∀ i ∈ A, 0 ≤ u i) :
    √(monomial (missingPart A u) a) = ∏ i : MissingSlots A a, √(u i.1.val) := by
  classical
  have e : monomial (missingPart A u) a = ∏ i ∈ A, (u i)^a i := by
    unfold monomial
    rw [← Finset.prod_subset (Finset.subset_univ A) (f := fun i => (missingPart A u i)^a i)
      (fun i _ h => by simp [missingPart,h])]
    exact Finset.prod_congr rfl fun i hi => by simp [missingPart,hi]
  rw [e,sqrt_eq_iff_eq_sq (Finset.prod_nonneg fun i hi => pow_nonneg (p i hi) _)
    (Finset.prod_nonneg fun _ _ => sqrt_nonneg _),← Finset.prod_pow,Fintype.prod_sigma]
  rw [← Finset.prod_attach A (fun i => (u i)^a i)]
  exact Finset.prod_congr (s₁ := A.attach) rfl fun i _ => by
    simp [sq_sqrt (p i.val i.property)]

theorem slotOscillation (A : Finset S) (a : S → ℕ) (x y : S → ℝ) {T J : ℝ}
    (xp : ∀ i ∈ A, 0 ≤ x i) (yp : ∀ i ∈ A, 0 ≤ y i)
    (xt : ∀ i ∈ A, x i ≤ T) (yt : ∀ i ∈ A, y i ≤ T)
    (dist : ∀ i ∈ A, |√(x i)-√(y i)| ≤ √J)
    (high : 2 ≤ ∑ i ∈ A, a i) (tu : T ≤ 1) :
    |√(monomial (missingPart A x) a)-√(monomial (missingPart A y) a)| ≤
      ((∑ i ∈ A, a i : ℕ) : ℝ)*√J*√T := by
  rw [slotMass A a x xp,slotMass A a y yp]
  refine (productOscillation Finset.univ _ _ (sqrt_nonneg T) (sqrt_nonneg J)
    (fun i => by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_sqrt (xt _ i.1.property))
    (fun i => by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_sqrt (yt _ i.1.property))
    (fun i => dist _ i.1.property)).trans ?_
  rw [Finset.card_univ,slotCount]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (sqrt_nonneg T)
    (by simpa using! sqrt_le_sqrt tu) (by omega)) (by positivity)

end SpatialBarrier.Network

end

/-! ### SampleLink -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ}

omit [Fintype S] [Fintype E] in
theorem linkProduction {a b : S → ℕ} (r : N.linked A a b) :
    ReflTransGen (N.Production A) a b := by
  unfold linked at r
  refine ReflTransGen.mono ?_ _ _ r
  rintro x y ⟨e,rfl,rfl⟩
  exact ⟨e,0,fun j h => by simp [projection,h],fun j h => by simp [projection,h]⟩

theorem Balanced.linkBox (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) (a : S → ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : S → ℝ) (J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → N.dissipation u q ≤ J → ∀ b, N.linked A a b →
      TwoWay C J (monomial (missingPart A u) a) (monomial (missingPart A u) b) := by
  classical
  let T := N.linkage A a
  have path (b : T) := memLinkage.mp b.property
  choose r rp f using fun b : T => N.boxExpansion h.1 lp mp (linkProduction (path b))
  choose s sp g using fun b : T => N.boxExpansion h.1 lp mp (linkProduction (h.linkSymm (path b)))
  let C := 1 + ∑ b, (r b+s b)
  have nn (b) := add_nonneg (rp b) (sp b)
  have cp : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => nn b)
  refine ⟨C,cp,?_⟩
  intro u J up l m sm paid b t
  let j : T := ⟨b,memLinkage.mpr t⟩
  have z : r j + s j ≤ C := (Finset.single_le_sum (fun k _ => nn k)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have p (w) : 0 ≤ monomial (missingPart A u) w := by
    apply (monomialPos _ w).le
    intro i
    unfold missingPart
    split
    · exact up i
    exact one_pos
  have dp := N.entropyPositive h.1 up
  exact ⟨(f j u up l m sm).trans (mul_le_mul ((le_add_of_nonneg_right (sp j)).trans z)
    (add_le_add le_rfl paid) (add_nonneg (p _) dp) (zero_le_one.trans cp)),
    (g j u up l m sm).trans (mul_le_mul ((le_add_of_nonneg_left (rp j)).trans z)
    (add_le_add le_rfl paid) (add_nonneg (p _) dp) (zero_le_one.trans cp))⟩

end SpatialBarrier.Network

end

/-! ### RootLink -/

section

open Real
namespace SpatialBarrier.Network

theorem rootLink {x y D J : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (jp : 0 ≤ J)
    (d : |√x-√y| ≤ D*√J) :
    TwoWay (2*(1+D^2)) J x y := by
  have b := sq_le_sq.mpr (d.trans (le_abs_self _))
  rw [mul_pow,sq_sqrt jp] at b
  have a := sq_nonneg (√x-2*√y)
  have c := sq_nonneg (√y-2*√x)
  constructor
  · nlinarith only [a,b,sq_sqrt xp,sq_sqrt yp,jp,mul_nonneg (sq_nonneg D) yp]
  nlinarith only [c,b,sq_sqrt xp,sq_sqrt yp,jp,mul_nonneg (sq_nonneg D) xp]

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ}

theorem Balanced.sampleLink (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (a : S → ℕ) (high : 2 ≤ ∑ i ∈ A, a i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : S → ℝ) (J : ℝ),
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, i ∉ A → L i ≤ y i) →
      (∀ i, i ∉ A → y i ≤ M i) → (∀ i ∈ A, x i ≤ 1) → (∀ i ∈ A, y i ≤ 1) →
      N.dissipation y q ≤ J → (∀ i ∈ A, |√(x i)-√(y i)| ≤ √J) →
      ∀ b, N.linked A a b → TwoWay C J (monomial (missingPart A x) a)
        (monomial (missingPart A y) b) := by
  obtain ⟨K,kp,r⟩ := h.linkBox lp mp a
  let D : ℝ := ((∑ i ∈ A, a i : ℕ) : ℝ)
  have dp : 0 ≤ 2*(1+D^2) := by positivity
  refine ⟨(1+2*(1+D^2))*(1+K),one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right dp) (le_add_of_nonneg_right (zero_le_one.trans kp)),?_⟩
  intro x y J xp yp l m xs ys paid d b t
  have z := slotOscillation A a x y (fun i _ => (xp i).le) (fun i _ => (yp i).le)
    xs ys d high le_rfl
  rw [sqrt_one,mul_one] at z
  have p (u : S → ℝ) (up : ∀ i, 0 < u i) (v) : 0 ≤ monomial (missingPart A u) v := by
    apply (monomialPos _ v).le
    intro i
    unfold missingPart
    split
    · exact up i
    exact one_pos
  have jp := (N.entropyPositive h.1 yp).trans paid
  exact (rootLink (p x xp a) (p y yp a) jp z).trans (r y J yp l m ys paid b t)
    dp (zero_le_one.trans kp) jp (p x xp a) (p y yp b)

end SpatialBarrier.Network

end

/-! ### ProxyTotal -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ}

theorem Balanced.proxyTotal (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (u : S → ℝ) (h : ℝ) (k : F) (v : S → ℝ),
      (∀ j, 0 < u j) → (∀ j, 0 < v j) → (∀ j, j ∉ A → L j ≤ v j) →
      (∀ j, j ∉ A → v j ≤ M j) → (∀ j ∈ A, v j ≤ ε) →
      N.dissipation v q ≤ h → (∀ j ∈ A, |√(v j)-√(u j)| ≤ √h) →
      (∀ i ∈ k.val, groupTotal A k.val v ≤ C*(u i.val+h)) ∧
      ((∃ j ∈ k.val, N.Marked A j.val) → groupTotal A k.val v ≤ C*h) := by
  classical
  let W := {k : F // ∃ j ∈ k.val, N.Marked A j.val}
  choose e d ep dp marked using fun k : W =>
    g.markedTotal (fam.1 _ k.val.property) k.property lp mp
  obtain ⟨ε,t,w⟩ := Frame.commonSmall e ep
  obtain ⟨K,kp,f⟩ := N.transferUniform g.1 lp mp
  let C := 1 + ∑ k : W, d k
  let H := ∑ k : F, (Fintype.card k.val : ℝ)*(5*K)
  have kn := zero_le_one.trans kp
  have cl : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => dp k)
  refine ⟨min 1 ε,max C H,lt_min one_pos t,cl.trans (le_max_left _ _),?_⟩
  intro u h k v up vp l m sm paid dist
  have hp := (N.entropyPositive g.1 vp).trans paid
  constructor
  · intro i b
    have z := rootLink (vp i.val).le (up i.val).le hp (D := 1)
      (by simpa using! dist _ i.property)
    have r : v i.val + h ≤ 5*(u i.val+h) := by linarith only [z.1,up i.val]
    have p (j : k.val) : v j.val.val ≤ 5*K*(u i.val+h) := by
      have a := f v h vp l m (fun x y => (sm x y).trans (min_le_left _ _)) paid
        j.val.val j.val.property i.val i.property
        (terminalTransfer (fam.1 _ k.property) j.val i j.property b)
      exact a.trans ((mul_le_mul_of_nonneg_left r kn).trans_eq (by ring))
    have d' : (Fintype.card k.val : ℝ)*(5*K) ≤ H :=
      Finset.single_le_sum (f := fun k : F => (Fintype.card k.val : ℝ)*(5*K))
        (fun _ _ => by positivity) (Finset.mem_univ k)
    refine (Finset.sum_le_sum (fun j _ => p j)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (d'.trans (le_max_right _ _)) (add_nonneg (up _).le hp)
  intro y
  let j : W := ⟨k,y⟩
  have b : d j ≤ C := (Finset.single_le_sum (fun i _ => dp i) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)
  exact (marked j v vp l m (fun i a => (sm i a).trans
    ((min_le_right _ _).trans (w j).le))).trans
      (mul_le_mul (b.trans (le_max_left _ _)) paid (N.entropyPositive g.1 vp)
        (zero_le_one.trans (cl.trans (le_max_left _ _))))

end SpatialBarrier.Network

end

/-! ### ProxyShare -/

section

open Real Filter Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {m : ℕ}

noncomputable def proxyBill (A : Finset S) (F : Finset (Finset A))
    (e : Fin m ≃ ↥F) (I : Finset (Fin m)) (Z : F → ℝ) (h s : ℝ) :=
  terminalBill A F (fun k => localPrice I (e.symm k) (Z k+h) s)

theorem Balanced.proxyShare {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (cut : ∀ j, touches A (N.src j) ↔ touches A (N.dst j))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {U : Set (S → ℝ)} (compact : IsCompact U) (p : ∀ u ∈ U, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ U, ∀ i, i ∉ A → u i ≤ M i)
    (e : Fin m ≃ ↥F) (I : Finset (Fin m))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) → e.symm k ∈ I) :
    ∀ᶠ n : ℕ in atTop, ∃ ε ρ C : ℝ, 0 < ε ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ C ∧
    ∀ u ∈ U, ∀ (r : S → ℕ) (Z : F → ℝ) (R h T s : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) →
      0 < R → R ≤ h → (∀ i ∈ A, u i+h ≤ T) → 0 ≤ T → T ≤ 1 →
      N.dissipation u q ≤ h → T*h ≤ 3*R → 0 < s → s ≤ 1 → s*h ≤ R →
      2 ≤ ∑ j ∈ A, r j →
      (∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j → monomial (missingPart A u) a ≤ R) →
      (∀ k, 0 ≤ Z k) → (∀ k, Z k+h ≤ 1) →
      (∀ k : F, ∃ v : S → ℝ, Z k = groupTotal A k.val v ∧
        (∀ j, 0 < v j) ∧ (∀ j, j ∉ A → L j ≤ v j) ∧ (∀ j, j ∉ A → v j ≤ M j) ∧
        (∀ j ∈ A, v j ≤ ε) ∧ N.dissipation v q ≤ h ∧ (∀ j ∈ A, |√(v j)-√(u j)| ≤ √h)) →
      N.ShareBaseline A (donors A F) (fun i => -log (missingPart A (N.linkMass A r u R h) i))
        (N.donorPrice A (donors A F) u M n (proxyBill A F e I Z h s)) ρ C := by
  classical
  obtain ⟨ε,B,ep,bp,y⟩ := g.proxyTotal fam lp mp
  obtain ⟨K,kp,d⟩ := g.linkProxy (F := F) cut lp mp
  filter_upwards [uniformSurplus c compact p ub] with n z
  obtain ⟨ρ,rp,ru,w⟩ := z
  obtain ⟨C,cp,f⟩ := w (log (max K (B+1))) (log_nonneg (kp.trans (le_max_left _ _)))
  refine ⟨ε,ρ,C,ep,rp,ru,cp,?_⟩
  intro u t r Z R h T s up l a b tube tp tu paid th sp su sh high mass zp small rep
  have hp := a.trans_le b
  have m (k : F) :=
    show (∀ i ∈ k.val, Z k ≤ B*(u i.val+h)) ∧
        ((∃ j ∈ k.val, N.Marked A j.val) → Z k ≤ B*h) by
      obtain ⟨v,vk,vp,vl,vu,vs,vc,vr⟩ := rep k
      rw [vk]
      exact y u h k v up vp vl vu vs vc vr
  have pp (k : F) : 0 ≤ localPrice I (e.symm k) (Z k+h) s := by
    have o := log_nonpos (add_nonneg (zp k) hp.le) (small k)
    unfold localPrice
    split <;> linarith only [o,log_nonpos sp.le su]
  obtain ⟨nn,off⟩ := billLaw (A := A) (F := F) _ pp
  exact f u t _ _ nn off (d r u _ R h T (B+1) up l (ub u t) a b tube tp tu paid th mass
    (g.terminalBaseline fam high e I mark u Z up zp hp sp su sh (zero_le_one.trans bp)
      (fun k => (m k).1) (fun k => (m k).2)))

end SpatialBarrier.Network

end

/-! ### ProxyPayment -/

section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}
    {d : ℕ}

noncomputable def billPrice (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (e : Fin d ≃ ↥F) (I : Finset (Fin d)) (Z : F → ℝ) (h s : ℝ) :=
  N.donorPrice A (donors A F) u M n (proxyBill A F e I Z h s)

noncomputable def incomingBill (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (X : F → ℝ) (T m : ℝ) (a : S → ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i : donors A F => 0 < a i.val),
    m * Correction.reachableFees (N.faceInverse A F u M n) X
      (fun j => N.faceYield A F u M n j.val) T i m

theorem proxyPayment {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (up : ∀ j, 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (e : Fin d ≃ ↥F) (I : Finset (Fin d)) (X Z : F → ℝ)
    {m R s h L K ρ T : ℝ} (mp : 0 < m) (mr : m ≤ R) (sp : 0 < s) (su : s ≤ 1)
    (hp : 0 < h) (sh : s*h ≤ R) (lp : 0 < L) (rp : 0 ≤ ρ) (kp : 0 ≤ K)
    (xp : ∀ k, 0 ≤ X k) (xz : ∀ k, X k ≤ Z k) (bound : ∀ k, Z k+h ≤ L*(X k+h))
    (late : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k)*(log L-log s) ≤ T)
    (size : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k) ≤ K)
    {a r y : S → ℕ} {C U G H W : ℝ} (b : N.linked A r a)
    (rh : R ≤ h) (xt : ∀ i ∈ A, u i+h ≤ U) (tp : 0 ≤ U) (tu : U ≤ 1)
    (supp : ∀ i, i ∉ A → a i = 0) (th : U*h ≤ 3*R)
    (mass : 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A u) a ≤ R)
    (z : N.ShareBaseline A (donors A F) (N.linkPrice A r u R h)
      (N.billPrice A F u M n e I Z h s) ρ C)
    (gp : 0 ≤ G) (slack : (∑ k, (a k : ℝ))*C + log 4 + log (productFactor a 1) ≤ W)
    (target : -log R + ρ*G ≤ charge a (N.billPrice A F u M n e I Z h s)+W)
    (source : m*(charge y (N.billPrice A F u M n e I Z h s)+log R) ≤ H) :
    ρ*(m*G + N.incomingBill A F u M n X T m a) ≤
      (1+(Fintype.card (donors A F) : ℝ)^2)*(m*(charge a (N.billPrice A F u M n e I Z h s) -
        charge y (N.billPrice A F u M n e I Z h s))+m*W+H+ρ*(K*R)) := by
  let p := fun k : F => localPrice I (e.symm k) (Z k+h) s
  have pb (k) : -log (L*(X k+h)) ≤ p k := by
    have v := log_le_log (add_pos_of_nonneg_of_pos ((xp k).trans (xz k)) hp) (bound k)
    unfold p localPrice
    split <;> linarith only [v,log_nonpos sp.le su]
  unfold incomingBill
  refine reactionPayment _ _ mp.le (mp.le.trans mr) kp rp gp target source ?_
  intro i t
  have g := linkForcing c (fun j _ => up j) ub n i X p mp mr sp su hp sh lp rp xp pb late size
    b (Finset.mem_filter.mp t).2 up rh xt tp tu supp th mass z
  refine g.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl slack) le_rfl) mp.le) le_rfl

end SpatialBarrier.Network

end

/-! ### TerminalPair -/

section

open Real MeasureTheory
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ValidPrice.terminalPair (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (S : ScaleData n ι) (k : Fin n) (I : Finset (Fin n)) (C B d t m : ℝ),
      0 ≤ C → 0 < d → 0 < t → t ≤ 1 → 0 ≤ m → 0 ≤ B →
      (∑ j, S.w j)*B ≤ 2*C+1 → (∀ j, 2*S.x j ≤ ρ) → S.x k ≤ C*d →
      (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 → (∀ j, S.x j ≤ t) →
      (∀ j, S.b j ≤ S.K j*t*S.x (S.slot j)/2+B*d/2) →
      let F := S.selectedBase G I k t
      let p := localPrice I k d t
      m*(p-L-(2*C+1)-A*(2*C+1)) ≤ m*F ∧
      ∀ R : ℝ, m*d ≤ S.x k*(C*m+R) →
        m*F ≤ m*(p+L+2+C)+R+(m/S.x k)*(∑ i, 2*S.w i*S.reserve G I i t) := by
  obtain ⟨ρ,A,rp,ap,h⟩ := g.terminalProxy (ι := ι)
  refine ⟨ρ,A,rp,ap,?_⟩
  intro S k I C B d t m cp dp tp tu mp bp w small xk load xt act F p
  obtain ⟨l,u,o⟩ := h S k C B d t cp dp tp bp w small xk load act
  unfold F p ScaleData.selectedBase localPrice
  constructor
  · apply mul_le_mul_of_nonneg_left _ mp
    linarith
  intro R b
  rw [min_eq_left ((xt k).trans tu)] at u
  have z := ScaleData.lossProxy mp dp (S.pos k) u b
  have res := S.terminalReserve I k tp tu (fun i => xt _) g.smooth g.ray g.support
  have q := mul_le_mul_of_nonneg_left res (div_nonneg mp (S.pos k).le)
  rw [← mul_assoc,div_mul_cancel₀ _ (S.pos k).ne'] at q
  change m*(S.ownMean G k t-S.terminalMean G k t) ≤ _ at q
  linarith only [z,q]

end SpatialBarrier.Frame

end

/-! ### CombinedBudget -/

section

namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H M t : ℝ}

omit [DecidableEq ι] in
theorem reserveNonnegative (g : ValidPrice G L D H M) (tp : 0 < t) (tu : t ≤ 1)
    (I : Finset (Fin n)) (i : ι) : 0 ≤ S.reserve G I i t := by
  have z := S.demandMono tp tu g.smooth g.ray g.support I i
  simpa [reserve] using! reservePositivePart _ z (S.b i) 0

theorem combinedBudget {J : Type*} [Fintype J] {α : J → Type*} [∀ j, Fintype (α j)]
    (g : ValidPrice G L D H M) (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin n))
    (e : (Σ j, α j) ≃ ι) (k : J → Fin n) (B K P : J → ℝ)
    (l T h : ∀ j, α j → ℝ) (A : ∀ j, α j → α j → ℝ)
    (rows : ∀ j i, S.InRow (e ⟨j,i⟩) (k j) (B j) (K j) (P j) (l j i))
    (off : ∀ j i u, i ≠ u → 0 ≤ A j i u)
    (out : ∀ j i, ∑ u, A j i u*l j u = -h j i)
    (col : ∀ j u, ∑ i, S.w (e ⟨j,i⟩)*A j i u = -T j u)
    (bp : ∀ i, 0 < S.b i) (c : ℝ) (pay : ∀ j i, c*l j i ≤ h j i) :
    c*(∑ i, S.w i*S.reserve G I i t) ≤
      ∑ j, ((∑ i, deriv (S.donorStep G I t (e ⟨j,i⟩)) 0 * ∑ u, A j i u*S.b (e ⟨j,u⟩)) +
        ∑ u, T j u*pricePrimitive (S.demand G I (e ⟨j,u⟩) t) (S.b (e ⟨j,u⟩))) := by
  rw [← Equiv.sum_comp e (fun i => S.w i*S.reserve G I i t),Fintype.sum_sigma,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have z (v) := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  refine le_trans ?_ (S.rowBudget I (fun i => e ⟨j,i⟩) (l j) (T j) (h j) (A j)
    (rows j) (off j) (out j) (col j) tp tu (fun i => bp _) g.smooth g.ray g.support z)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := e ⟨j,i⟩
  have a := S.reserveNonnegative g tp tu I u
  have p := S.wp u
  have q := (le_div_iff₀ (rows j i).1).mpr (pay j i)
  calc
    _ = S.w u*S.reserve G I u t*c := by ring
    _ ≤ S.w u*S.reserve G I u t*(h j i/l j i) := mul_le_mul_of_nonneg_left q (mul_nonneg p a)
    _ = _ := by unfold u; ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### FundedGain -/

section

namespace SpatialBarrier

variable {E ι : Type*} [Fintype E] [Fintype ι]

theorem fundedGain (R : ι → ℝ) (terminal production : E → ℝ)
    (donor target : E → ι → ℝ) (cost : E → ℝ) (bill : E → ι → ℝ)
    {c linear : ℝ} (rp : ∀ i, 0 ≤ R i) (budget : c*(∑ i, R i) ≤ linear)
    (enough : ∀ i, ∑ e, (cost e+bill e i) ≤ c)
    (term : ∀ e, production e ≤ terminal e+cost e*(∑ i, R i))
    (input : ∀ e i, target e i ≤ donor e i+bill e i*R i) :
    (∑ e, (production e+∑ i, target e i)) ≤
      (∑ e, (terminal e+∑ i, donor e i))+linear := by
  have pay : (∑ e, ∑ i, (cost e+bill e i)*R i) ≤ linear := by
    rw [Finset.sum_comm]
    refine le_trans ?_ budget
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (enough i) (rp i)
  refine le_trans ?_ (add_le_add le_rfl pay)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => input e i)
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h ⊢
  linarith [term e]

theorem pricedGain {p F U V A B R a b : ℝ} (ap : 0 ≤ a) (bp : 0 ≤ b)
    (gain : p-U-A*R ≤ F) (loss : b ≠ 0 → F ≤ p+V+B*R)
    : (a-b)*p-a*U-b*V ≤ (a-b)*F+(a*A+b*B)*R := by
  have h : b*F ≤ b*(p+V+B*R) := by
    by_cases e : b = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (loss e) bp
  linarith only [h,mul_le_mul_of_nonneg_left gain ap]

end SpatialBarrier

end

/-! ### ProxyGain -/

section

namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def proxyValue (p m a b U V R : ℝ) :=
  (a-b)*(m*p)-a*(m*U)-b*(m*V+R)

theorem ValidPrice.donorGain (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (S : ScaleData n ι) (i : ι) (I : Finset (Fin n)) (C B d t q m : ℝ),
      0 ≤ C → 0 < d → 0 < t → t ≤ 1 → 0 < q → 0 ≤ m →
      q*m ≤ S.B i*t^2 → q*m ≤ d*(S.P i*t) → 0 < S.b i →
      0 ≤ B → (∑ j, S.w j)*B ≤ 2*C+1 → (∀ k, 2*S.x k+d ≤ ρ) →
      S.x (S.slot i) ≤ C*d → (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 →
      (∀ j, S.b j ≤ S.K j*t*S.x (S.slot j)/2+B*d/2) →
      ∀ a b R : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ R → d ≤ 1 →
      S.K i*(2*t) ≤ 1 → S.P i*(2*t) ≤ 1 →
      (b ≠ 0 → ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v ≤ (S.x (S.slot i)+S.b i)/2 ∧ m*d ≤ v*(C*m+R)) →
      S.w i*proxyValue (localPrice I (S.slot i) d t) m a b (L+(2*C+1)+A*(2*C+1)) (L+2+C) R ≤
        (a-b)*(m*deriv (S.donorStep G I t i) 0)+(a/q)*(S.w i*S.reserve G I i t) := by
  obtain ⟨ρ,A,rp,ap,h⟩ := g.donorPair (ι := ι)
  refine ⟨ρ,A,rp,ap,?_⟩
  intro S i I C B d t q m cp dp tp tu qp mp cap load bp z w small xk c act a b R pa pb pr du ka pu spare
  obtain ⟨u,v⟩ := h S i I C B d t q m cp dp tp tu qp mp cap load bp z w small xk c act
  let p := localPrice I (S.slot i) d t
  let F := m*deriv (S.donorStep G I t i) 0
  have gu : S.w i*(m*p)-S.w i*(m*(L+(2*C+1)+A*(2*C+1)))-
      (1/q)*(S.w i*S.reserve G I i t) ≤ F := by
    refine le_trans (le_of_eq ?_) u
    unfold p
    ring
  have gl (e : b ≠ 0) : F ≤ S.w i*(m*p)+S.w i*(m*(L+2+C)+R)+0*(S.w i*S.reserve G I i t) := by
    obtain ⟨l,lp,lu,low,r⟩ := spare e
    exact (v l R lp lu pr du ka pu low r).trans_eq (by unfold p; ring)
  have r := pricedGain pa pb gu gl
  change S.w i*proxyValue p m a b _ _ _ ≤ (a-b)*F+_
  unfold proxyValue
  convert! r using 1 <;> ring

theorem ValidPrice.terminalGain (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (S : ScaleData n ι) (k : Fin n) (I : Finset (Fin n)) (C B d t m : ℝ),
      0 ≤ C → 0 < d → 0 < t → t ≤ 1 → 0 ≤ m → 0 ≤ B →
      (∑ j, S.w j)*B ≤ 2*C+1 → (∀ j, 2*S.x j ≤ ρ) → S.x k ≤ C*d →
      (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 → (∀ j, S.x j ≤ t) →
      (∀ j, S.b j ≤ S.K j*t*S.x (S.slot j)/2+B*d/2) →
      ∀ a b R : ℝ, 0 ≤ a → 0 ≤ b → (b ≠ 0 → m*d ≤ S.x k*(C*m+R)) →
      proxyValue (localPrice I k d t) m a b (L+(2*C+1)+A*(2*C+1)) (L+2+C) R ≤
        (a-b)*(m*S.selectedBase G I k t)+(2*b*(m/S.x k))*(∑ i, S.w i*S.reserve G I i t) := by
  obtain ⟨ρ,A,rp,ap,h⟩ := g.terminalPair (ι := ι)
  refine ⟨ρ,A,rp,ap,?_⟩
  intro S k I C B d t m cp dp tp tu mp bp w small xk load xt act a b R pa pb spare
  obtain ⟨u,v⟩ := h S k I C B d t m cp dp tp tu mp bp w small xk load xt act
  let p := localPrice I k d t
  let F := m*S.selectedBase G I k t
  let Z := ∑ i, S.w i*S.reserve G I i t
  have gu : m*p-m*(L+(2*C+1)+A*(2*C+1))-0*Z ≤ F := by
    refine le_trans (le_of_eq ?_) u
    unfold p
    ring
  have gl (e : b ≠ 0) : F ≤ m*p+(m*(L+2+C)+R)+(2*(m/S.x k))*Z := by
    refine (v R (spare e)).trans_eq ?_
    have eq : (∑ i, 2*S.w i*S.reserve G I i t) = 2*Z := by
      unfold Z
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [eq]
    unfold p
    ring
  have r := pricedGain pa pb gu gl
  change proxyValue p m a b _ _ _ ≤ (a-b)*F+_*Z
  unfold proxyValue
  linarith only [r]

end SpatialBarrier.Frame

end

/-! ### HighComparison -/

section

namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]
    {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

/-- One high arrow at a fixed assignment of samples to groups.
The source monomial can differ across the assigned samples. -/
structure HighArrow (n : ℕ) (ι : Type*) where
  m : Fin n → ℝ
  d : Fin n → ℝ
  gain : Fin n → ℝ
  loss : Fin n → ℝ
  input : ι → ℝ
  output : ι → ℝ
  R : ℝ

variable (S : ScaleData n ι)

structure WithinProxy (e : HighArrow n ι) (C B t q ρ : ℝ) : Prop where
  mp : ∀ k, 0 ≤ e.m k
  dp : ∀ k, 0 < e.d k
  du : ∀ k, e.d k ≤ 1
  rp : 0 ≤ e.R
  near : ∀ k j, 2*S.x j+e.d k ≤ ρ
  compare : ∀ k, S.x k ≤ C*e.d k
  active : ∀ k j, S.b j ≤ S.K j*t*S.x (S.slot j)/2+B*e.d k/2
  cap : ∀ i, q*e.m (S.slot i) ≤ S.B i*t^2
  probe : ∀ i, q*e.m (S.slot i) ≤ e.d (S.slot i)*(S.P i*t)
  tp : ∀ k, 0 ≤ e.gain k ∧ 0 ≤ e.loss k
  bp : ∀ i, 0 ≤ e.input i ∧ 0 ≤ e.output i
  terminal : ∀ k, e.loss k ≠ 0 → e.m k*e.d k ≤ S.x k*(C*e.m k+e.R)
  donor : ∀ i, e.output i ≠ 0 → ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ v ≤ (S.x (S.slot i)+S.b i)/2 ∧
    e.m (S.slot i)*e.d (S.slot i) ≤ v*(C*e.m (S.slot i)+e.R)

noncomputable def terminalBill (e : HighArrow n ι) :=
  ∑ k, 2*e.loss k*(e.m k/S.x k)

noncomputable def physicalGain (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ)
    (e : HighArrow n ι) :=
  (∑ k, (e.gain k-e.loss k)*(e.m k*S.selectedBase G I k t)) +
  ∑ i, (e.input i-e.output i)*(e.m (S.slot i)*deriv (S.donorStep G I t i) 0)

noncomputable def pricedArrow (I : Finset (Fin n)) (t U W Z : ℝ) (e : HighArrow n ι) :=
  (∑ k, proxyValue (localPrice I k (e.d k) t) (e.m k) (e.gain k) (e.loss k) U Z e.R) +
  ∑ i, S.w i*proxyValue (localPrice I (S.slot i) (e.d (S.slot i)) t)
    (e.m (S.slot i)) (e.input i) (e.output i) W Z e.R

theorem highComparison (g : ValidPrice G L D H M) :
    ∃ ρ A F : ℝ, 0 < ρ ∧ 0 ≤ A ∧ 0 ≤ F ∧
      ∀ (S : ScaleData n ι) (I : Finset (Fin n)) (C B t q c linear : ℝ) (u : E → HighArrow n ι),
      0 ≤ C → 0 ≤ B → 0 < t → t ≤ 1 → 0 < q →
      (∑ i, S.w i)*B ≤ 2*C+1 → (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 →
      (∀ j, S.x j ≤ t) → (∀ i, 0 < S.b i) →
      (∀ i, S.K i*(2*t) ≤ 1) → (∀ i, S.P i*(2*t) ≤ 1) →
      (∀ e, S.WithinProxy (u e) C B t q ρ) →
      (∀ i, ∑ e, (S.terminalBill (u e)+(u e).input i/q) ≤ c) →
      c*(∑ i, S.w i*S.reserve G I i t) ≤ linear →
      (∑ e, S.pricedArrow I t (L+(2*C+1)+A*(2*C+1)) (L+(2*C+1)+F*(2*C+1)) (L+2+C) (u e)) ≤
        (∑ e, S.physicalGain G I t (u e))+linear := by
  obtain ⟨r,A,rp,ap,f⟩ := g.terminalGain (ι := ι)
  obtain ⟨s,F,sp,fp,h⟩ := g.donorGain (ι := ι)
  refine ⟨min r s,A,F,lt_min rp sp,ap,fp,?_⟩
  intro S I C B t q c linear u cp bp tp tu qp w load xt sb ka pa good pay budget
  unfold pricedArrow physicalGain
  refine fundedGain (fun i => S.w i*S.reserve G I i t) _ _ _ _ (fun e => S.terminalBill (u e))
    (fun e i => (u e).input i/q) (fun i => mul_nonneg (S.wp _) (S.reserveNonnegative g tp tu I i))
    budget pay ?_ ?_
  · intro e
    have a := good e
    unfold terminalBill
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    exact f S k I C B ((u e).d k) t ((u e).m k) cp (a.dp _) tp tu (a.mp _) bp w
      (fun j => (le_add_of_nonneg_right (a.dp k).le).trans ((a.near k j).trans (min_le_left _ _)))
      (a.compare k) load xt (a.active k) _ _ _ (a.tp k).1 (a.tp k).2 (a.terminal k)
  intro e i
  have a := good e
  let k := S.slot i
  exact h S i I C B ((u e).d k) t q ((u e).m k) cp (a.dp k) tp tu qp (a.mp k)
    (a.cap i) (a.probe i) (sb i) bp w (fun j => (a.near k j).trans (min_le_right _ _))
    (a.compare k) load (a.active k) _ _ _ (a.bp i).1 (a.bp i).2 a.rp (a.du k) (ka i) (pa i)
    (a.donor i)

end SpatialBarrier.Frame.ScaleData

end

/-! ### GroupProxy -/

section

open Real
namespace SpatialBarrier

theorem groupProxy {x y z J E T K : ℝ} (xp : 0 ≤ x) (zp : 0 ≤ z)
    (jp : 0 ≤ J) (ep : 0 ≤ E) (tp : 0 < T) (kp : 0 ≤ K)
    (u : (√x-√y)^2 ≤ K*J) (v : (√z-√y)^2 ≤ K*J) :
    z+J+E/T ≤ (8*K+4)*(x+J+E/T) ∧ x ≤ (8*K+4)*(z+J+E/T) := by
  have h : (√z-√x)^2 ≤ 4*K*J := by nlinarith [sq_nonneg (√x+√z-2*√y)]
  have a : z ≤ 2*x+8*K*J := by nlinarith [sq_sqrt zp,sq_sqrt xp,sq_nonneg (√z-2*√x)]
  have b : x ≤ 2*z+8*K*J := by nlinarith [sq_sqrt zp,sq_sqrt xp,sq_nonneg (√x-2*√z)]
  have q := div_nonneg ep tp.le
  constructor <;> nlinarith [mul_nonneg kp xp,mul_nonneg kp zp,mul_nonneg kp q]

namespace Network

variable {S : Type*} [Fintype S] [DecidableEq S] {A : Finset S} {u : S → ℝ}
    {a : S → ℕ} {i : S} {T J E K y z : ℝ}
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Frame.ScaleData n ι)
    {t L D : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem highDonorLoss (hu : ∀ j, 0 < u j) (small : ∀ j ∈ A, u j ≤ 1)
    (tube : ∀ j ∈ A, u j ≤ T) (high : 2 ≤ ∑ j ∈ A, a j) (hi : i ∈ A) (p : 0 < a i)
    (jp : 0 ≤ J) (ep : 0 ≤ E) (tp : 0 < T) (kp : 0 ≤ K) (zp : 0 < z)
    (l : ι) (I : Finset (Fin n)) (don : P.b l = u i) (tiny : P.x (P.slot l) ≤ 1)
    (root : (√(P.x (P.slot l))-√y)^2 ≤ K*J) (var : (√z-√y)^2 ≤ K*J)
    (du : z+J+E/T ≤ 1) (time : 0 < t) (tu : t ≤ 1)
    (ka : P.K l*(2*t) ≤ 1) (pa : P.P l*(2*t) ≤ 1) (g : Frame.RayControl G L D) (lp : 0 ≤ L) :
    monomial (missingPart A u) a * P.donorBase G I l t ≤
      P.w l*(monomial (missingPart A u) a *
        (-log (z+J+E/T)+(if P.slot l ∈ I then 4*(-log t) else 0)+L+2+2*(8*K+4))
        +2*(2*(8*K+4))*(T*J+E)) := by
  let v := (P.x (P.slot l)+P.b l)/2
  have xp := P.pos (P.slot l)
  have bp := P.bp l
  have vp : 0 < v := by unfold v; positivity
  have vu : v ≤ 1 := by unfold v; linarith [small i hi]
  have mp := monomialPos (u := missingPart A u) (fun j => by
    by_cases e : j ∈ A <;> simp [missingPart,e,hu j]) a
  have cp : 0 ≤ 2*(8*K+4) := by positivity
  refine P.donorLoss time tu l I ka pa g mp.le (by positivity) du vp vu lp cp (by positivity) le_rfl ?_
  refine spareCharge tp mp.le cp jp ep ((spareFactor hu small tube high hi p).trans
    (mul_le_mul_of_nonneg_right ?_ tp.le)) ?_
  · unfold v
    linarith
  have b := (groupProxy xp.le zp.le jp ep tp kp root var).1
  refine b.trans ?_
  unfold v
  nlinarith [mul_nonneg kp bp,mul_nonneg kp jp,mul_nonneg kp (div_nonneg ep tp.le),div_nonneg ep tp.le]

end Network
end SpatialBarrier

end

/-! ### SampledArrow -/

section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] {n : ℕ} (N : Network S E) (P : ScaleData n ι)
    (A : Finset S) (u : Fin n → S → ℝ) (i : Fin n → S) (p : Fin n → ℝ) (o : ι → S)

noncomputable def sampledArrow (e : E) (d : Fin n → ℝ) (R : ℝ) : ScaleData.HighArrow n ι where
  m k := monomial (missingPart A (u k)) (N.src e)
  d := d
  gain k := N.flux (residentPart A (u k)) e * N.dst e (i k) / p k
  loss k := N.flux (residentPart A (u k)) e * N.src e (i k) / p k
  input j := N.flux (residentPart A (u (P.slot j))) e * N.dst e (o j)
  output j := N.flux (residentPart A (u (P.slot j))) e * N.src e (o j)
  R := R

theorem factorFlux (e : E) (x : S → ℝ) :
    N.flux (residentPart A x) e * monomial (missingPart A x) (N.src e) = N.flux x e := by
  unfold flux
  rw [mul_assoc,splitMass]

variable [Fintype ι] [DecidableEq ι]

theorem sampledPhysical (e : E) (d : Fin n → ℝ) (R : ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ) :
    P.physicalGain G I t (N.sampledArrow P A u i p o e d R) =
      (∑ k, N.flux (u k) e*((N.dst e (i k) : ℝ)-N.src e (i k))/p k * P.selectedBase G I k t) +
      ∑ j, N.flux (u (P.slot j)) e*((N.dst e (o j) : ℝ)-N.src e (o j))*
        deriv (P.donorStep G I t j) 0 := by
  unfold ScaleData.physicalGain
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sampledArrow]
    rw [← N.factorFlux A e (u k)]
    ring
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sampledArrow]
  rw [← N.factorFlux A e (u (P.slot j))]
  ring

end SpatialBarrier.Network

end

/-! ### ResidentPayment -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] {N : Network S E}
    {A : Finset S} {u L M : S → ℝ}

theorem residentMono (N : Network S E) (e : E)
    (lp : ∀ i, i ∉ A → 0 < L i) (b : ∀ i, i ∉ A → L i ≤ u i) :
    N.flux (residentPart A L) e ≤ N.flux (residentPart A u) e := by
  classical
  apply mul_le_mul_of_nonneg_left _ (N.positive e).le
  refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (residentPos A lp j).le _)
    (fun j _ => pow_le_pow_left₀ (residentPos A lp j).le ?_ _)
  by_cases h : j ∈ A
  · simp [residentPart,h]
  simpa [residentPart,h] using! b j h

theorem residentPayment (e : E)
    (lp : ∀ i, i ∉ A → 0 < L i) (lo : ∀ i, i ∉ A → L i ≤ u i)
    (ub : ∀ i, i ∉ A → u i ≤ M i)
    {m ρ γ D U H P G : ℝ}
    (ma : monomial (missingPart A u) (N.src e) = m)
    (gp : 0 ≤ G) (hp : 0 ≤ H) (dp : 0 < D)
    (low : γ*D ≤ N.flux (residentPart A L) e * ρ)
    (high : N.flux (residentPart A M) e ≤ U)
    (pos : 0 ≤ ρ) (paid : ρ*G ≤ D*(m*P+H)) :
    γ*G ≤ N.flux u e*P + U*H := by
  have p (i) (b : i ∉ A) := (lp i b).trans_le (lo i b)
  have f := N.fluxPos (residentPos A p) e
  have a := low.trans (mul_le_mul_of_nonneg_right (N.residentMono e lp lo) pos)
  have b := (N.residentMono e p ub).trans high
  have z := mul_le_mul_of_nonneg_left paid f.le
  rw [← N.factorFlux A e u,ma]
  apply (mul_le_mul_iff_right₀ dp).mp
  linarith only [z,mul_le_mul_of_nonneg_right a gp,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b hp) dp.le]

end SpatialBarrier.Network

end

/-! ### TraceHighPhysicalFlow -/

section

open Relation Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {L : S → ℝ}

noncomputable def exchangeFlow (N : Network S E) (A : Finset S) (B : Finset A)
    (p : E → B) (r : B) (u : S → ℝ) (i j : B) :=
  N.groupWeight A B p r u i * N.chosenRates A B p u j i

theorem Picks.flowFloor (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (lp : ∀ i, i ∉ A → 0 < L i)
    (U : Set (S → ℝ)) (c : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) (r : B) :
    ∃ (J : B → B → ℝ) (W : ℝ), StrongRates J ∧ 1 ≤ W ∧
      ∀ u ∈ U, (∀ i, i ∉ A → L i ≤ u i) → ∀ i,
        0 < N.groupWeight A B p r u i ∧ N.groupWeight A B p r u i ≤ 1 ∧
        1 ≤ W*N.groupWeight A B p r u i ∧ ∀ j, J j i ≤ N.exchangeFlow A B p r u i j := by
  classical
  obtain ⟨W,w,h⟩ := pick.uniformWeight g U c pos r
  have wp := zero_lt_one.trans_le w
  have s := pick.strong g lp
  refine ⟨fun j i => N.chosenRates A B p L j i/W,W,
    ⟨fun j i => div_nonneg (s.pos j i) wp.le,fun i j =>
      ReflTransGen.mono (fun _ _ b => div_pos b wp) i j (s.path i j)⟩,w,?_⟩
  intro u m l i
  obtain ⟨a,b,t⟩ := h u m i
  refine ⟨a,b,t,fun j => ?_⟩
  have eq : N.chosenRates A B p L j i ≤ N.chosenRates A B p u j i := by
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases k : p e = j
    · rw [ite_eq_left k,ite_eq_left k]
      unfold singletonRates
      split
      · exact N.residentMono e lp l
      exact le_rfl
    rw [ite_eq_right k,ite_eq_right k]
  have lo : 1/W ≤ N.groupWeight A B p r u i := (div_le_iff₀' wp).mpr t
  change N.chosenRates A B p L j i/W ≤ _
  rw [exchangeFlow,div_eq_inv_mul]
  rw [one_div] at lo
  exact mul_le_mul lo eq (s.pos j i) a.le

end SpatialBarrier.Network

end

/-! ### TraceHighFlow -/

section

open Real
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {J : ι → ι → ℝ}

theorem flowControl (strong : StrongRates J) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ι → ℝ) (b : ℝ), 0 ≤ b →
      (∀ i j, 0 < J j i → v i-v j ≤ b/√(J j i)) → ∀ i j, |v i-v j| ≤ K*b := by
  have path (i j : ι) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : ι → ℝ) (b : ℝ),
      (∀ x y, 0 < J y x → v x-v y ≤ b/√(J y x)) → v i-v j ≤ c*b := by
    induction strong.path i j with
    | refl => exact ⟨0,le_rfl,fun v b _ => by simp⟩
    | @tail j k _ edge ih =>
      obtain ⟨a,p,h⟩ := ih
      refine ⟨a+(√(J k j))⁻¹,by positivity,?_⟩
      intro v b e
      have t := e j k edge
      rw [div_eq_mul_inv] at t
      linarith only [h v b e,t]
  choose C p h using path
  have t (i) : 0 ≤ ∑ j, C i j := Finset.sum_nonneg fun j _ => p i j
  refine ⟨∑ i, ∑ j, C i j,Finset.sum_nonneg fun i _ => t i,?_⟩
  intro v b bp e i j
  have a (x y) : v x-v y ≤ (∑ i, ∑ j, C i j)*b :=
    (h x y v b e).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun k _ => p x k) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun k _ => t k) (Finset.mem_univ x))) bp)
  exact abs_sub_le_iff.mpr ⟨a i j,a j i⟩

end SpatialBarrier.Network

end

/-! ### TraceHighSlopeEdge -/

section

open Real Set
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {C δ a d m H : ℝ} {F t : ℝ → ℝ}

noncomputable def signedCost (J : ι → ι → ℝ) (F : ℝ → ℝ) (δ : ℝ) (y : ι → ℝ) :=
  exchangeCost J ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y

theorem signedCostPos {J : ι → ι → ℝ} {y : ι → ℝ}
    (h : LineData F t C a d) (cp : 0 ≤ C) (dp : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a d) (pos : ∀ i j, 0 ≤ J i j) :
    0 ≤ signedCost J F δ y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (pos i j) (lineSupport h cp dp (mem i) (mem j))

theorem slopeEdge (J : ι → ι → ℝ) (y : ι → ℝ)
    (h : LineData F t C a d) (cp : 0 ≤ C) (dp : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a d) (pos : ∀ i j, 0 ≤ J i j)
    (mp : 0 < m) (hp : 0 < H) (low : ∀ x ∈ Icc a d, m ≤ H*(t x*x))
    (i j : ι) {κ : ℝ} (kp : 0 < κ) (edge : κ ≤ J i j) :
    (deriv (outer δ ∘ F) (y i)-deriv (outer δ ∘ F) (y j))*√m ≤
      √(2*(4*C+1600)*H)*√(signedCost J F δ y)/√κ := by
  rcases le_or_gt (y j) (y i) with le|lt
  · let p : ℕ → ι := fun k => if k = 0 then i else j
    have edges (n) (b : n < 1) : κ ≤ J (p n) (p (n+1)) := by
      rw [Nat.lt_one_iff.mp b]
      exact edge
    have t' := pathSlope J y ((mem i).1.trans (mem i).2) h cp dp mem pos kp p 1 edges
      (u := y j) (v := y i) le_rfl le_rfl le (div_pos mp hp)
      (fun x hx => (div_le_iff₀' hp).mpr (low x ⟨(mem j).1.trans hx.1.le,hx.2.trans (mem i).2⟩))
    rw [Nat.cast_one,one_mul] at t'
    refine (mul_le_mul_of_nonneg_right t' (sqrt_nonneg m)).trans_eq ?_
    have qp := signedCostPos h cp dp mem pos
    rw [← sqrt_mul' _ mp.le,← sqrt_mul (by positivity),← sqrt_div' _ kp.le]
    congr 1
    unfold signedCost
    field_simp
  have z : deriv (outer δ ∘ F) (y i) ≤ deriv (outer δ ∘ F) (y j) := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr lt)).mp
    linarith only [lineSupport h cp dp (mem i) (mem j),lineSupport h cp dp (mem j) (mem i)]
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z) (sqrt_nonneg _)).trans (by positivity)

end SpatialBarrier.Network

end

/-! ### ExchangeResample -/

section

open SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {u : S → ℝ}

noncomputable def exchangeDrift (N : Network S E) (A : Finset S) (B : Finset A)
    (p : E → B) (u : S → ℝ) (i : B) :=
  -imbalance (N.chosenRates A B p u) (fun j => u j.val.val) i

theorem Picks.exchangeBalance (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (up : ∀ i, i ∉ A → 0 < u i) (r : B) :
    ∀ i, ∑ j, N.exchangeFlow A B p r u i j = ∑ j, N.exchangeFlow A B p r u j i := by
  intro i
  have h := (pick.weight g up r).2.2.1 i
  rw [imbalance,sub_eq_zero] at h
  unfold exchangeFlow
  rw [← Finset.mul_sum,mul_comm,h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Picks.exchangeAverage (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (up : ∀ i, i ∉ A → 0 < u i) (r : B)
    (statLaw : FinLaw B) (w : statLaw.w = N.groupWeight A B p r u) (τ δ : ℝ) (f : ℝ → ℝ) :
    statLaw.avg (fun i => -deriv (outer δ ∘ f) (u i.val.val/statLaw.w i+τ) *
      (N.exchangeDrift A B p u i/statLaw.w i)) =
    signedCost (N.exchangeFlow A B p r u) f δ (fun i => u i.val.val/statLaw.w i+τ) := by
  let y := fun i : B => u i.val.val/statLaw.w i+τ
  let d := deriv (outer δ ∘ f) ∘ y
  let J := N.chosenRates A B p u
  have pos (i) : 0 < statLaw.w i := by rw [w]; exact (pick.weight g up r).1 i
  have h := exchangeWork (N.exchangeFlow A B p r u) ((outer δ ∘ f) ∘ y) d y τ
    (pick.exchangeBalance g up r)
  have work (i j : B) :
      N.exchangeFlow A B p r u i j * ((y i - τ)*(d j - d i)) =
      J j i * u i.val.val * d j - J j i * u i.val.val * d i := by
    unfold exchangeFlow
    rw [← w]
    unfold y J
    rw [add_sub_cancel_right]
    field_simp [(pos i).ne']

  simp_rw [work,Finset.sum_sub_distrib] at h
  rw [Finset.sum_comm (f := fun i j => J j i * u i.val.val * d j),← Finset.sum_sub_distrib] at h
  refine neg_injective (Eq.trans ?_ h)
  rw [avg,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -(statLaw.w i*(-d i * (N.exchangeDrift A B p u i/statLaw.w i))) = _
  simp only [exchangeDrift,imbalance,← Finset.sum_mul,J]
  field_simp [(pos i).ne']
  ring

end SpatialBarrier.Network

end

/-! ### AssignmentLaw -/

section

open Equiv
namespace SpatialBarrier.FinLaw

variable {A : Type*} [Fintype A]

noncomputable def uniform (A : Type*) [Fintype A] [Nonempty A] : FinLaw A where
  w _ := (Fintype.card A : ℝ)⁻¹
  pos _ := by positivity
  mass := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    positivity

variable [DecidableEq A] [Nonempty A]

theorem uniformSlot (k : A) (f : A → ℝ) :
    (uniform (Perm A)).avg (fun σ => f (σ k)) = (uniform A).avg f := by
  let p := uniform (Perm A)
  let q := uniform A
  have eq (j : A) : p.avg (fun σ => f (σ k)) = p.avg (fun σ => f (σ j)) := by
    let e : Perm (Perm A) := Equiv.mulRight (Equiv.swap j k)
    have z := Equiv.sum_comp e (fun σ => p.w σ*f (σ j))
    simpa only [e,Equiv.coe_mulRight,Perm.mul_apply,swap_apply_left,p,uniform,avg] using! z
  calc
    _ = q.avg (fun j => p.avg (fun σ => f (σ j))) := by
      simp_rw [← eq]
      exact (q.const _).symm
    _ = p.avg (fun σ => q.avg (fun j => f (σ j))) := by
      simp only [avg, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = q.avg f := by
      have same (σ : Perm A) : q.avg (fun j => f (σ j)) = q.avg f :=
        Equiv.sum_comp σ (fun i => q.w i*f i)
      simp_rw [same]
      exact p.const _

variable {B : A → Type*} [∀ i, Fintype (B i)]

theorem assignmentLaw (p : Perm A → ∀ i, FinLaw (B i))
    (pos : ∀ σ i b, 0 < (p σ i).w b) (f : ∀ i, A → B i → ℝ) (d : A → A → ℝ) :
    (uniform (Perm A)).avg (fun σ => (independent (p σ)).avg (fun x =>
      (∑ i, f i (σ i) (x i)/(p σ i).w (x i)) + ∑ i, d i (σ i))) =
      (uniform A).avg (fun j => ∑ i, ((∑ b, f i j b) + d i j)) := by
  have inner (σ : Perm A) : (independent (p σ)).avg (fun x =>
      (∑ i, f i (σ i) (x i)/(p σ i).w (x i)) + ∑ i, d i (σ i)) =
      ∑ i, ((∑ b, f i (σ i) b) + d i (σ i)) := by
    rw [add,const,cancelMember (p σ) (pos σ) (fun i => f i (σ i)),Finset.sum_add_distrib]
  simp_rw [inner]
  rw [sumAvg,sumAvg]
  exact Finset.sum_congr rfl fun i _ => uniformSlot i (fun j => (∑ b, f i j b) + d i j)

end SpatialBarrier.FinLaw

end

/-! ### LinkRevenue -/

section

open SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X] [Nonempty X]
    {N : Network S E} {A : Finset S} {r : S → ℕ}

noncomputable def priceChange (N : Network S E) (A : Finset S) (u V : S → ℝ) (e : E) :=
  N.flux u e * (charge (projection A (N.dst e)) V - charge (projection A (N.src e)) V)

theorem linkRevenue (u V : X → S → ℝ) (H I : X → E → ℝ) (γ B : ℝ)
    (nonneg : ∀ x, ∀ e ∈ N.linkHigh A r,
      γ*I x e ≤ N.priceChange A (u x) (V x) e + H x e)
    (extra : B ≤ 0 ∨ ∃ x, ∃ e ∈ N.linkHigh A r,
      (Fintype.card X : ℝ)*B + γ*I x e ≤ N.priceChange A (u x) (V x) e + H x e) :
    B + γ*(uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, I x e) ≤
      (uniform X).avg (fun x => N.linkPair A r (u x) (V x)) +
      (uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, H x e) := by
  let z := fun x e => N.priceChange A (u x) (V x) e + H x e - γ*I x e
  let f := fun x => ∑ e ∈ N.linkHigh A r, z x e
  have p (x) (e) (b : e ∈ N.linkHigh A r) : 0 ≤ z x e := sub_nonneg.mpr (nonneg x e b)
  have t (x) (_ : x ∈ Finset.univ) : 0 ≤ (uniform X).w x*f x :=
    mul_nonneg ((uniform X).pos x) (Finset.sum_nonneg (p x))
  have a : B ≤ (uniform X).avg f := by
    rcases extra with b|⟨x,e,m,g⟩
    · exact b.trans (Finset.sum_nonneg t)
    refine le_trans ?_ (Finset.single_le_sum t (Finset.mem_univ x))
    change B ≤ (Fintype.card X : ℝ)⁻¹*f x
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact (le_sub_iff_add_le.mpr g).trans (Finset.single_le_sum (p x) m)
  have eq : f = fun x => N.linkPair A r (u x) (V x) + (∑ e ∈ N.linkHigh A r, H x e) +
      (-γ)*(∑ e ∈ N.linkHigh A r, I x e) := by
    funext x
    simp only [f,z,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      priceChange,linkPair,neg_mul]
    rw [sub_eq_add_neg]
  rw [eq,FinLaw.add,FinLaw.add,FinLaw.mul] at a
  linarith only [a]

end SpatialBarrier.Network

end

/-! ### EdgeRevenue -/

section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}
    {d : ℕ}

theorem edgeRevenue {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (up : ∀ j, 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (e : Fin d ≃ ↥F) (I : Finset (Fin d)) (X Z : F → ℝ)
    (i : E) {l : S → ℝ} (lower : ∀ j, j ∉ A → 0 < l j) (lo : ∀ j, j ∉ A → l j ≤ u j)
    {m R s h L K ρ T : ℝ} (mp : 0 < m) (mr : m ≤ R) (sp : 0 < s) (su : s ≤ 1)
    (hp : 0 < h) (sh : s*h ≤ R) (lp : 0 < L) (rp : 0 ≤ ρ) (kp : 0 ≤ K)
    (xp : ∀ k, 0 ≤ X k) (xz : ∀ k, X k ≤ Z k) (bound : ∀ k, Z k+h ≤ L*(X k+h))
    (late : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k)*(log L-log s) ≤ T)
    (size : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k) ≤ K)
    {a r y : S → ℕ} {C U G H W : ℝ} (b : N.linked A r a)
    (rh : R ≤ h) (xt : ∀ i ∈ A, u i+h ≤ U) (tp : 0 ≤ U) (tu : U ≤ 1)
    (supp : ∀ i, i ∉ A → a i = 0) (th : U*h ≤ 3*R)
    (mass : 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A u) a ≤ R)
    (z : N.ShareBaseline A (donors A F) (N.linkPrice A r u R h)
      (N.billPrice A F u M n e I Z h s) ρ C)
    (gp : 0 ≤ G) (slack : (∑ k, (a k : ℝ))*C + log 4 + log (productFactor a 1) ≤ W)
    (target : -log R + ρ*G ≤ charge a (N.billPrice A F u M n e I Z h s)+W)
    {γ B : ℝ}
    (eq : projection A (N.src i) = y) (eq' : projection A (N.dst i) = a)
    (ma : monomial (missingPart A u) (N.src i) = m)
    (low : γ*(1+(Fintype.card (donors A F) : ℝ)^2) ≤ N.flux (residentPart A l) i * ρ)
    (high : N.flux (residentPart A M) i ≤ B)
    (wp : 0 ≤ W) (hn : 0 ≤ H)
    (source : m*(charge y (N.billPrice A F u M n e I Z h s)+log R) ≤ H) :
    γ*(m*G + N.incomingBill A F u M n X T m a) ≤
      N.priceChange A u (N.billPrice A F u M n e I Z h s) i + B*(m*W+H+ρ*(K*R)) := by
  have p := proxyPayment c up ub n e I X Z mp mr sp su hp sh lp rp kp xp xz bound late size
    b rh xt tp tu supp th mass z gp slack target source
  have g : 0 ≤ N.incomingBill A F u M n X T m a := by
    unfold incomingBill
    refine Finset.sum_nonneg fun j _ => mul_nonneg mp.le (Finset.sum_nonneg fun k _ => ?_)
    split
    · exact (Correction.rampRange _).1
    exact le_rfl
  have pr := mp.trans_le mr
  unfold priceChange
  rw [eq,eq']
  apply residentPayment i lower lo ub ma (add_nonneg (mul_nonneg mp.le gp) g)
    (by positivity) (by positivity) low high rp
  simpa only [add_assoc] using! p

end SpatialBarrier.Network

end

/-! ### SourceFee -/

section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Correction

variable {G : Type*} [Fintype G] {n : ℕ} {X Z w : G → ℝ} {v T L h s : ℝ}

theorem sourceFee (I : Finset (Fin n)) (e : Fin n ≃ G)
    (vp : 0 < v) (lp : 0 ≤ L) (hp : 0 < h) (sp : 0 < s) (su : s ≤ 1)
    (xp : ∀ i, 0 ≤ X i) (xz : ∀ i, X i ≤ Z i)
    (wp : ∀ i, 0 ≤ w i) (bound : ∀ i, w i ≠ 0 → v ≤ L*(Z i+h)) :
    ∑ i, w i*localPrice I (e.symm i) (Z i+h) s ≤
      -log v + T + 1 + (∑ i, w i)*(log (1+L)+4*(-log s)) + fee X w T v := by
  have b (i) : w i*localPrice I (e.symm i) (Z i+h) s ≤
      w i*(log (1+L)+4*(-log s)-log (X i+v)) := by
    by_cases c : w i = 0
    · simp [c]
    have p := xp i
    have z := p.trans (xz i)
    have f := log_le_log (add_pos_of_nonneg_of_pos p vp)
      (show X i+v ≤ (1+L)*(Z i+h) by linarith only [bound i c,xz i,hp])
    rw [log_mul (by positivity) (by positivity)] at f
    apply mul_le_mul_of_nonneg_left _ (wp i)
    unfold localPrice
    split <;> linarith only [log_nonpos sp.le su,f]
  have d := Finset.sum_le_sum (s := Finset.univ) fun i _ => b i
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at d
  have g := (rampRange (score X w T v)).2.1
  unfold fee score
  unfold score at g
  linarith only [g,d]

end SpatialBarrier.Correction

end

/-! ### ChargeFee -/

section

open Real
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] {A : Finset S}
    {u V : S → ℝ} {a : S → ℕ} {m R B Q : ℝ}

theorem chargeFee (up : ∀ i, 0 < u i)
    (supp : ∀ i, 0 < a i → i ∈ A)
    (ma : monomial (missingPart A u) a = m) (mp : 0 < m) (mr : m ≤ R)
    (b : ∀ i, 0 < a i → m*(V i+log (u i)) ≤ m*B+Q) :
    m*(charge a V + log R) ≤ (∑ i, (a i : ℝ))*(m*B+Q)+R := by
  have p (i) : 0 < missingPart A u i := by
    unfold missingPart
    split
    · exact up i
    exact one_pos
  have h : m*(charge a V - charge a (fun i => -log (missingPart A u i))) ≤
      (∑ i, (a i : ℝ))*(m*B+Q) := by
    unfold charge
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases Nat.eq_zero_or_pos (a i) with y|y
    · simp [y]
    rw [← mul_sub,sub_neg_eq_add,mul_left_comm]
    simpa only [missingPart,ite_eq_left (supp i y)] using!
      mul_le_mul_of_nonneg_left (b i y) (Nat.cast_nonneg (a i) (α := ℝ))
  rw [logCharge _ p,ma] at h
  have z := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (mp.trans_le mr) mp)) mp.le
  rw [log_div (mp.trans_le mr).ne' mp.ne',mul_sub m (R/m),mul_div_cancel₀ _ mp.ne'] at z
  linarith only [h,z,mp]

end SpatialBarrier.Network

end

/-! ### ActivityPrice -/

section

open Real Relation Filter Topology
namespace SpatialBarrier

theorem activityPrice {G : Type*} [Fintype G] (X w : G → ℝ) {H u D : ℝ}
    (hp : 0 ≤ H) (up : 0 < u) (dp : 0 ≤ D)
    (a : ∀ v T, 0 < v → 0 < Correction.score X w T v → u ≤ H*(exp (-T)*v+D))
    (large : (2*H+1)*D < u) (v : ℝ) (vp : 0 < v) :
    -(∑ k, w k * log (X k + v)) ≤ log (2*H+1) - log u := by
  let C := 2*H+1
  have cp : 0 < C := by unfold C; positivity
  let T := log v - log u + log C
  by_contra! z
  have t : 0 < Correction.score X w T v := by
    change log C - log u < _ at z
    unfold Correction.score T
    linarith only [z]
  have r := a v T vp t
  have e : exp (-T)*v = u / C := by
    rw [show -T = log u - log C - log v by unfold T; ring,
      exp_sub,exp_sub,exp_log up,exp_log cp,exp_log vp,div_mul_cancel₀ _ vp.ne']
  rw [e] at r
  have b : H*(u/C) < u/2 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ cp (by norm_num : (0:ℝ) < 2)]
    unfold C
    linarith only [up]
  linarith only [b,r,large,dp]

namespace Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {i j : S}

theorem Balanced.routePrice {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k)
    (hi : i ∈ A) (hj : j ∈ donors A F) (path : ReflTransGen (N.Transfer A) i j) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ ε) → (∀ k, 0 < X k) →
      (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) → C*N.dissipation u q < u i →
      ∀ v : ℝ, 0 ≤ v → -(∑ k, N.faceYield A F u M n j k * log (X k + v)) ≤
        log C - log (u i) := by
  obtain ⟨ε,H,p,t,g⟩ := faceActivity fam c h.1 lp mp hi hj path
  refine ⟨ε,2*H+1,p,by linarith,?_⟩
  intro u n X up lo ub sm xp b large
  let w := N.faceYield A F u M n j
  have r (v : ℝ) (vp : 0 < v) := activityPrice X w t (up i) (N.entropyPositive h.1 up)
    (fun z T zp => g u n X z T up lo ub sm zp (fun k => (xp k).le) b) large v vp
  intro v vp
  rcases vp.eq_or_lt with e|e
  · subst v
    have d : ContinuousAt (fun v => -(∑ k, w k * log (X k + v))) 0 := by
      have z (k) : X k + 0 ≠ 0 := by simpa using! (xp k).ne'
      fun_prop (disch := exact z _)
    exact le_of_tendsto d.continuousWithinAt (eventually_mem_nhdsWithin.mono r :
      ∀ᶠ v in 𝓝[>] (0:ℝ), -(∑ k, w k * log (X k + v)) ≤ log (2*H+1) - log (u i))
  exact r v e

end Network
end SpatialBarrier

end

/-! ### RouteCeiling -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ}

theorem Balanced.factorCeiling {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ ε) → (∀ k, 0 < X k) →
      (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) → ∀ i ∈ A, C*N.dissipation u q < u i →
      ∀ v : ℝ, 0 ≤ v → N.donorPrice A (donors A F) u M n
        (terminalBill A F (fun k => -log (X k+v))) i ≤ log C - log (u i) := by
  classical
  let D := donors A F
  choose e B ep bp r using fun i : D => h.routePrice fam c lp mp
    (Finset.mem_filter.mp i.property).1 i.property ReflTransGen.refl
  obtain ⟨ε,t,w⟩ := Frame.commonSmall e ep
  let C := 1 + ∑ i, B i
  have p (i) := zero_le_one.trans (bp i)
  have z : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => p i)
  refine ⟨ε,C,t,z,?_⟩
  intro u n X up lo ub sm xp b i hi big v vp
  by_cases m : i ∈ D
  · let j : D := ⟨i,m⟩
    have l : B j ≤ C := (Finset.single_le_sum (fun k _ => p k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
    have a := r j u n X up lo ub (fun k y => (sm k y).trans (w j).le) xp b
      ((mul_le_mul_of_nonneg_right l (N.entropyPositive h.1 up)).trans_lt big) v vp
    rw [yieldBill c (fun k _ => up k) ub n _ i m]
    simp only [mul_neg,Finset.sum_neg_distrib]
    exact a.trans (sub_le_sub (log_le_log (one_pos.trans_le (bp j)) l) le_rfl)
  have f : ∃ k : F, ∃ j ∈ k.val, Subtype.val j = i := by
    by_contra! g
    exact m (Finset.mem_filter.mpr ⟨hi,g⟩)
  obtain ⟨k,j,a,rfl⟩ := f
  rw [pricedLeaf c (fun k _ => up k) ub n _ _ m]
  simp [terminalBill,tagOne fam j k a,ite_mul]
  have l := log_le_log (up j.val) ((b k j a).trans (le_add_of_nonneg_right vp))
  linarith only [l,log_nonneg z]

end SpatialBarrier.Network

end

/-! ### ChargeCeiling -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ}

omit [DecidableEq S] in
theorem chargeCeiling (a : S → ℕ) (u P : S → ℝ) (C : ℝ) (up : ∀ i, 0 < u i)
    (b : ∀ i, 0 < a i → P i ≤ C - log (u i)) :
    charge a P ≤ (∑ i, (a i : ℝ))*C - log (monomial u a) := by
  unfold monomial
  rw [log_prod (fun i _ => (pow_pos (up i) (a i)).ne'),Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases Nat.eq_zero_or_pos (a i) with e|e
  · simp [e]
  rw [Real.log_pow,← mul_sub]
  exact mul_le_mul_of_nonneg_left (b i e) (Nat.cast_nonneg _)

theorem Balanced.highCeiling {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k) :
    ∃ ε C B : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ B ∧ ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ)
      (T J : ℝ), (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ T) → T ≤ ε → N.dissipation u q ≤ J → (∀ k, 0 < X k) →
      (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) →
      ∀ a : S → ℕ, 2 ≤ ∑ i ∈ A, a i → (∀ i, 0 < a i → i ∈ A) →
      C*J*T < monomial (missingPart A u) a →
      ∀ v : ℝ, 0 ≤ v → charge a (N.donorPrice A (donors A F) u M n
        (terminalBill A F (fun k => -log (X k+v)))) ≤
        (∑ i, (a i : ℝ))*B - log (monomial (missingPart A u) a) := by
  obtain ⟨δ,H,dp,hp,z⟩ := h.factorCeiling fam c lp mp
  obtain ⟨ε,C,t,r,g⟩ := h.highSeparation lp mp (zero_le_one.trans hp)
  refine ⟨min δ ε,C,log H,lt_min dp t,hp.trans r,log_nonneg hp,?_⟩
  intro u n X T J up l m sm small paid xp b a high supp big v vp
  have p (i) : 0 < missingPart A u i := by
    unfold missingPart
    split
    · exact up i
    exact one_pos
  refine chargeCeiling a _ _ _ p fun i y => ?_
  have d := supp i y
  have f := (g u T J up l m sm (small.trans (min_le_right _ _)) paid a high big i d y).1
  rw [show missingPart A u i = u i by simp [missingPart,d]]
  exact z u n X up l m (fun k e => (sm k e).trans (small.trans (min_le_left _ _))) xp b
    i d ((mul_le_mul_of_nonneg_left paid (zero_le_one.trans hp)).trans_lt f) v vp

end SpatialBarrier.Network

end

/-! ### FreePrice -/

section

open Real Relation SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M L : S → ℝ} {m : ℕ}

theorem freePrice {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (e : Fin m ≃ ↥F) (I : Finset (Fin m))
    (mark : ∀ k : F, e.symm k ∈ I → ∃ j ∈ k.val, N.Marked A j.val)
    (Z : F → ℝ) (h s : ℝ) (i : S) (mi : i ∈ A) (free : ¬ N.Marked A i) :
    N.donorPrice A (donors A F) u M n (proxyBill A F e I Z h s) i =
      N.donorPrice A (donors A F) u M n (terminalBill A F (fun k => -log (Z k+h))) i := by
  have off (k : F) (r : N.reachesGroup A F i k) : e.symm k ∉ I := by
    intro z
    obtain ⟨a,d,w⟩ := r
    obtain ⟨j,b,t⟩ := mark k z
    exact free (t.predecessor ((routeTransfer w).trans
      (terminalTransfer (fam.1 _ k.property) a j d b)))
  unfold proxyBill
  by_cases b : i ∈ donors A F
  · rw [yieldBill c p ub n _ _ b,yieldBill c p ub n _ _ b]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases t : N.reachesGroup A F i k
    · rw [localPrice,ite_eq_right (off k t),mul_zero,add_zero]
    rw [(yieldSupport c p ub n b k (N := N)).2 t,zero_mul,zero_mul]
  have t : ∃ k : F, ∃ j ∈ k.val, Subtype.val j = i := by
    by_contra! w
    exact b (Finset.mem_filter.mpr ⟨mi,w⟩)
  obtain ⟨k,j,l,rfl⟩ := t
  rw [pricedLeaf c p ub n _ _ b,pricedLeaf c p ub n _ _ b]
  simp [terminalBill,tagOne fam j k l,ite_mul,localPrice,off k ⟨j,l,.refl⟩]

end SpatialBarrier.Network

end

/-! ### SmallSource -/

section

open Real SpatialBarrier.Frame SpatialBarrier.Correction
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ} {d : ℕ}

theorem smallSource {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (up : ∀ j, 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (X Z : F → ℝ) (a : S → ℕ) {T U L s h R m B : ℝ}
    (tube : ∀ i ∈ A, u i ≤ U) (tu : U ≤ 1) (tp : 0 ≤ U)
    (lp : 0 ≤ L) (hp : 0 < h) (sp : 0 < s) (su : s ≤ 1)
    (xp : ∀ k, 0 ≤ X k) (xz : ∀ k, X k ≤ Z k)
    (member : ∀ k : F, ∀ j ∈ k.val, u j.val ≤ Z k)
    (bound : ∀ i ∈ donors A F, ∀ k, N.reachesGroup A F i k → u i ≤ L*(Z k+h))
    (big : 4*(-log s) ≤ B)
    (late : ∀ i ∈ donors A F, T+1+(∑ k, N.faceYield A F u M n i k)*(log (1+L)+4*(-log s)) ≤ B)
    (high : 2 ≤ ∑ i ∈ A, a i) (supp : ∀ i, 0 < a i → i ∈ A)
    (ma : monomial (missingPart A u) a = m) (mp : 0 < m) (mr : m ≤ R) :
    m*(charge a (N.donorPrice A (donors A F) u M n (proxyBill A F e I Z h s)) + log R) ≤
      (∑ i, (a i : ℝ))*(m*B+U*(∑ j : donors A F,
        u j.val * fee X (N.faceYield A F u M n j.val) T (u j.val))) + R := by
  classical
  let f := fun i => fee X (N.faceYield A F u M n i) T (u i)
  have fp (i) : 0 ≤ f i := (rampRange _).1
  have fn (j : donors A F) (_ : j ∈ Finset.univ) : 0 ≤ u j.val*f j.val :=
    mul_nonneg (up _).le (fp _)
  have p (j) (_ : j ∉ A) := up j
  refine chargeFee up supp ma mp mr fun i hi => ?_
  have mi := supp i hi
  unfold proxyBill
  by_cases d : i ∈ donors A F
  · rw [yieldBill c p ub n _ _ d]
    have w := sourceFee (v := u i) (T := T) I e (up i) lp hp sp su xp xz
      (fun k => (yieldSupport c p ub n d k (N := N)).1)
      (fun k b => bound i d k (by by_contra t; exact b ((yieldSupport c p ub n d k).2 t)))
    have g := spareFactor up (fun j b => (tube j b).trans tu) tube high mi hi
    rw [ma,mul_comm (u i) U] at g
    have z := (mul_le_mul_of_nonneg_right g (fp i))
    rw [mul_assoc] at z
    have y := mul_le_mul_of_nonneg_left (Finset.single_le_sum fn (Finset.mem_univ
      (⟨i,d⟩ : donors A F))) tp
    apply le_trans _ (add_le_add le_rfl (z.trans y))
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ mp.le
    unfold f
    linarith only [w,late i d]
  have ex : ∃ k : F, ∃ j ∈ k.val, Subtype.val j = i := by
    by_contra! q
    exact d (Finset.mem_filter.mpr ⟨mi,q⟩)
  obtain ⟨k,j,mj,rfl⟩ := ex
  rw [pricedLeaf c p ub n _ _ d]
  apply le_add_of_le_of_nonneg _ (mul_nonneg tp (Finset.sum_nonneg fn))
  apply mul_le_mul_of_nonneg_left _ mp.le
  have l := log_le_log (up _) ((member k j mj).trans (le_add_of_nonneg_right hp.le))
  simp [terminalBill,tagOne fam j k mj,ite_mul,localPrice]
  split <;> linarith only [l,big,log_nonpos sp.le su]

end SpatialBarrier.Network

end

/-! ### LargeSource -/

section

open Real Relation SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q M L : S → ℝ} {m : ℕ}

theorem Balanced.largeSource {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (e : Fin m ≃ ↥F) (I : Finset (Fin m))
    (mark : ∀ k : F, e.symm k ∈ I → ∃ j ∈ k.val, N.Marked A j.val)
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k) :
    ∃ ε C B : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ B ∧ ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ)
      (T J : ℝ), (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ T) → T ≤ ε → N.dissipation u q ≤ J → (∀ k, 0 < X k) →
      (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) →
      ∀ a : S → ℕ, 2 ≤ ∑ i ∈ A, a i → (∀ i, 0 < a i → i ∈ A) →
      C*J*T < monomial (missingPart A u) a →
      ∀ v s : ℝ, 0 ≤ v → charge a (N.donorPrice A (donors A F) u M n
        (proxyBill A F e I X v s)) ≤
        (∑ i, (a i : ℝ))*B - log (monomial (missingPart A u) a) := by
  obtain ⟨δ,H,dp,hp,z⟩ := h.factorCeiling fam c lp mp
  obtain ⟨ε,C,t,r,g⟩ := h.highSeparation lp mp (zero_le_one.trans hp)
  refine ⟨min δ ε,C,log H,lt_min dp t,hp.trans r,log_nonneg hp,?_⟩
  intro u n X T J up l m sm small paid xp b a high supp big v s vp
  have p (i) : 0 < missingPart A u i := by
    unfold missingPart
    split
    · exact up i
    exact one_pos
  refine chargeCeiling a _ _ _ p fun i y => ?_
  have d := supp i y
  obtain ⟨f,free⟩ := (g u T J up l m sm (small.trans (min_le_right _ _)) paid a high big i d y)
  rw [show missingPart A u i = u i by simp [missingPart,d]]
  rw [freePrice fam c (fun j _ => up j) m n e I mark X v s i d free]
  exact z u n X up l m (fun k e => (sm k e).trans (small.trans (min_le_left _ _))) xp b
    i d ((mul_le_mul_of_nonneg_left paid (zero_le_one.trans hp)).trans_lt f) v vp

end SpatialBarrier.Network

end

/-! ### SourceBound -/

section

open Real SpatialBarrier.Frame SpatialBarrier.Correction
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {d : ℕ}

theorem Balanced.sourceBound {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mark : ∀ k : F, e.symm k ∈ I → ∃ j ∈ k.val, N.Marked A j.val)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C H K : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ H ∧ 1 ≤ K ∧
    ∀ (u : S → ℝ) (n : ℕ) (X Z : F → ℝ) (a : S → ℕ) (T U J s h R m B : ℝ),
    (∀ j, 0 < u j) → (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
    (∀ i ∈ A, u i ≤ U) → U ≤ ε → 0 ≤ U → N.dissipation u q ≤ J → J ≤ h →
    0 < h → 0 < s → s ≤ 1 → (∀ k, 0 < X k) → (∀ k, X k ≤ Z k) →
    (∀ k : F, ∀ j ∈ k.val, u j.val ≤ Z k) → 4*(-log s) ≤ B →
    (∀ i ∈ donors A F, T+1+(∑ k, N.faceYield A F u M n i k)*(log (1+K)+4*(-log s)) ≤ B) →
    2 ≤ ∑ i ∈ A, a i → (∀ i, 0 < a i → i ∈ A) →
    monomial (missingPart A u) a = m → 0 < m → m ≤ R →
    m*(charge a (N.donorPrice A (donors A F) u M n (proxyBill A F e I Z h s)) + log R) ≤
      (∑ i, (a i : ℝ))*(m*H+C*J*U*B+U*(∑ j : donors A F,
        u j.val * fee X (N.faceYield A F u M n j.val) T (u j.val))) + R := by
  obtain ⟨ε,C,H,ep,cp,hp,b⟩ := g.largeSource fam c e I mark lp mp
  obtain ⟨K,kp,y⟩ := N.transferUniform g.1 lp mp
  refine ⟨min ε 1,C,H,K,lt_min ep one_pos,cp,hp,kp,?_⟩
  intro u n X Z a T U J s h R m B up l ub tube small tp paid jh pos sp su xp xz mem big late
    high supp ma mpos mr
  have tu := small.trans (min_le_right _ _)
  have kn := zero_le_one.trans kp
  have bp : 0 ≤ B := (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (neg_nonneg.mpr (log_nonpos sp.le su))).trans big
  have jp := (N.entropyPositive g.1 up).trans paid
  have np : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases z : m ≤ C*J*U
  · have bd (i) (di : i ∈ donors A F) (k) (r : N.reachesGroup A F i k) : u i ≤ K*(Z k+h) := by
      obtain ⟨j,mj,w⟩ := r
      exact (y u h up l ub (fun i t => (tube i t).trans tu) (paid.trans jh)
        i (Finset.mem_filter.mp di).1 _ j.property (routeTransfer w)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (mem k j mj) le_rfl) kn)
    refine (smallSource fam c up ub n e I X Z a tube tu tp kn pos sp su
      (fun i => (xp i).le) xz mem bd big late high supp ma mpos mr).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      ((mul_le_mul_of_nonneg_right z bp).trans (le_add_of_nonneg_left (mul_nonneg mpos.le hp)))
      le_rfl) np) le_rfl
  have t := b u n Z U J up l ub tube (small.trans (min_le_left _ _)) paid
    (fun k => (xp k).trans_le (xz k)) mem a high supp ((lt_of_not_ge z).trans_eq ma.symm) h s pos.le
  rw [ma] at t
  have w := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (mpos.trans_le mr) mpos)) mpos.le
  rw [log_div (mpos.trans_le mr).ne' mpos.ne',mul_sub m (R/m),mul_div_cancel₀ _ mpos.ne'] at w
  have p : 0 ≤ ∑ j : donors A F, u j.val * fee X (N.faceYield A F u M n j.val) T (u j.val) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (up _).le (rampRange _).1
  have x : 0 ≤ C*J*U*B := by positivity
  linarith only [mul_le_mul_of_nonneg_left t mpos.le,w,mpos,mul_nonneg np x,
    mul_nonneg np (mul_nonneg tp p)]

end SpatialBarrier.Network

end

/-! ### PhysicalRevenue -/

section

open Real SpatialBarrier.Frame SpatialBarrier.Correction
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {d : ℕ}

noncomputable def feeTotal (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (X : F → ℝ) (T : ℝ) :=
  ∑ j : donors A F, u j.val * fee X (N.faceYield A F u M n j.val) T (u j.val)

noncomputable def sourceCost (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (X : F → ℝ) (T U J R C H B : ℝ) (i : E) :=
  (∑ k, (projection A (N.src i) k : ℝ))*(R*H+C*J*U*B+U*N.feeTotal A F u M n X T)+R

noncomputable def targetCost (N : Network S E) (A : Finset S) (C K : ℝ) (i : E) :=
  (∑ k, (projection A (N.dst i) k : ℝ))*C+K

noncomputable def inlet (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (X : F → ℝ) (T : ℝ) (i : E) :=
  N.incomingBill A F u M n X T (monomial (missingPart A u) (N.src i)) (projection A (N.dst i))

theorem Balanced.physicalRevenue {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mark : ∀ k : F, e.symm k ∈ I → ∃ j ∈ k.val, N.Marked A j.val)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C H K : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ H ∧ 1 ≤ K ∧
    ∀ (u : S → ℝ) (n : ℕ) (X Z : F → ℝ) (r : S → ℕ) (T U J s h R B : ℝ),
    (∀ j, 0 < u j) → (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
    (∀ i ∈ A, u i+h ≤ U) → U ≤ ε → 0 ≤ U → N.dissipation u q ≤ J → J ≤ h →
    0 < h → 0 < s → s ≤ 1 → (∀ k, 0 < X k) → (∀ k, X k ≤ Z k) →
    (∀ k : F, ∀ j ∈ k.val, u j.val ≤ Z k) → 4*(-log s) ≤ B →
    (∀ i ∈ donors A F, T+1+(∑ k, N.faceYield A F u M n i k)*(log (1+K)+4*(-log s)) ≤ B) →
    ∀ W ρ D Y₀ P γ : ℝ, 0 < W → 0 ≤ ρ → 0 ≤ D → 0 ≤ Y₀ → 0 ≤ P →
    0 < R → R ≤ h → s*h ≤ R → U ≤ 1 → U*h ≤ 3*R →
    (∀ k, Z k+h ≤ W*(X k+h)) →
    (∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k)*(log W-log s) ≤ T) →
    (∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k) ≤ P) →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i → monomial (missingPart A u) y ≤ R) →
    N.ShareBaseline A (donors A F) (N.linkPrice A r u R h) (N.billPrice A F u M n e I Z h s) ρ D →
    ∀ i ∈ N.linkHigh A r,
    γ*(1+(Fintype.card (donors A F) : ℝ)^2) ≤ N.flux (residentPart A L) i * ρ →
    log 4 + log (productFactor (projection A (N.dst i)) 1) ≤ Y₀ →
    ∀ G : ℝ, 0 ≤ G →
      -log R + ρ*G ≤ charge (projection A (N.dst i)) (N.billPrice A F u M n e I Z h s) +
        N.targetCost A D Y₀ i →
    γ*(monomial (missingPart A u) (N.src i)*G + N.inlet A F u M n X T i) ≤
      N.priceChange A u (N.billPrice A F u M n e I Z h s) i +
        N.flux (residentPart A M) i*(R*N.targetCost A D Y₀ i+
          N.sourceCost A F u M n X T U J R C H B i+ρ*(P*R)) := by
  classical
  obtain ⟨ε,C,H,K,ep,cp,hp,kp,src⟩ := g.sourceBound fam c e I mark lp mp
  refine ⟨ε,C,H,K,ep,cp,hp,kp,?_⟩
  intro u n X Z r T U J s h R B up l ub tube small tp paid jh pos sp su xp xz mem big late
    W ρ D Y₀ P γ wp rp dp yp pp pr rh sh tu th bound delay size mass z i m low kb G gn target
  have b := memLinkage.mp (Finset.mem_filter.mp m).2.1
  have hi : 2 ≤ ∑ j ∈ A, projection A (N.src i) j := by
    rw [projectedDegree]
    exact (Finset.mem_filter.mp m).2.2
  have go : N.linked A r (projection A (N.dst i)) := b.tail ⟨i,rfl,rfl⟩
  have ma := projectMass A u (N.src i)
  have mr := ma.symm.trans_le (mass _ b hi)
  have np : 0 < monomial (missingPart A u) (N.src i) := monomialPos (fun j => by
    unfold missingPart
    split
    · exact up _
    exact one_pos) _
  have p := src u n X Z _ T U J s h R _ B up l ub
    (fun j t => (le_add_of_nonneg_right pos.le).trans (tube j t)) small tp paid jh pos sp su xp xz
    mem big late hi (fun j t => by by_contra no; simp [projection,no] at t) ma np mr
  have nn : 0 ≤ ∑ j, (projection A (N.src i) j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have pp' : 0 ≤ N.feeTotal A F u M n X T :=
    Finset.sum_nonneg fun j _ => mul_nonneg (up _).le (rampRange _).1
  have bp : 0 ≤ B := (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (neg_nonneg.mpr (log_nonpos sp.le su))).trans big
  have jp := (N.entropyPositive g.1 up).trans paid
  have cp' := zero_le_one.trans cp
  have cost : 0 ≤ N.sourceCost A F u M n X T U J R C H B i := by unfold sourceCost; positivity
  have w : 0 ≤ N.targetCost A D Y₀ i := add_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) dp) yp
  have v := edgeRevenue c up ub n e I X Z i lp l np mr sp su pos sh wp rp pp
    (fun k => (xp k).le) xz bound delay size go rh tube tp tu (fun j t => ite_eq_right t)
    th (mass _ go) z gn (by unfold targetCost; rw [add_assoc _ (log 4)];exact add_le_add le_rfl kb)
    target rfl rfl rfl low le_rfl w cost (p.trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right mr hp) le_rfl) le_rfl) nn) le_rfl))
  have f := N.fluxPos (residentPos A mp) i
  exact v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right mr w) le_rfl) le_rfl) f.le))

end SpatialBarrier.Network

end

/-! ### ChartBridgeSqueeze -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Correction

variable {E : Type*} [TopologicalSpace E] {s : Set E} {z : E} {b x a : E → ℝ}

theorem scaledLogContinuous (cb : ContinuousWithinAt b s z) (cx : ContinuousWithinAt x s z)
    (h : ∀ y ∈ s, 0 ≤ b y ∧ b y ≤ x y) :
    ContinuousWithinAt (fun y => b y * log (x y)) s z := by
  by_cases p : x z = 0
  · have t : Tendsto (fun y => x y * log (x y)) (𝓝[s] z) (𝓝 0) := by
      simpa only [Function.comp_def,p,zero_mul] using!
        continuous_mul_log.continuousAt.tendsto.comp cx.tendsto
    rw [ContinuousWithinAt,p,Real.log_zero,mul_zero,tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp t)
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨u,v⟩ := h y hy
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg (u.trans v)]
    exact mul_le_mul_of_nonneg_right v (abs_nonneg _)
  exact cb.mul (cx.log p)

theorem scaledSwitchContinuous (cb : ContinuousWithinAt b s z)
    (ca : ContinuousWithinAt (fun y => b y * a y) s z) :
    ContinuousWithinAt (fun y => b y * switchPlus (a y)) s z := by
  by_cases p : b z = 0
  · have t := ca.tendsto
    rw [p,zero_mul] at t
    rw [ContinuousWithinAt,p,zero_mul]
    refine squeeze_zero_norm (fun y => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp t)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [switchLeft (le_refl (0:ℝ)),sub_zero] using! rampLip (a y) 0) (abs_nonneg _)
  have h : ContinuousWithinAt a s z := by
    refine (ca.div cb p).congr_of_eventuallyEq ?_ (mul_div_cancel_left₀ (a z) p).symm
    filter_upwards [cb.eventually (eventually_ne_nhds p)] with y hy
    exact (mul_div_cancel_left₀ (a y) hy).symm
  exact cb.mul (switchSmooth.continuous.continuousAt.comp_continuousWithinAt h)

end SpatialBarrier.Correction

end

/-! ### ChartBridgeRay -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] {x : S → ℝ}

theorem rayLog (p : ∀ i, 0 ≤ x i) (a : S → ℕ) :
    Tendsto (fun t : ℝ => t * log (monomial (fun i => x i+t) a)) (𝓝[>] 0) (𝓝 0) := by
  have h (i : S) : Tendsto (fun t : ℝ => (a i : ℝ) * (t * log (x i+t))) (𝓝[>] 0) (𝓝 0) := by
    have e := Correction.scaledLogContinuous (b := id) (x := fun t => x i+t)
      (s := Ioi 0) (z := 0) continuousWithinAt_id (by fun_prop)
      (fun t ht => ⟨le_of_lt ht,le_add_of_nonneg_left (p i)⟩)
    simpa only [id_eq,zero_mul,mul_zero] using! e.tendsto.const_mul (a i : ℝ)
  have m : Tendsto (fun t : ℝ => ∑ i, (a i : ℝ) * (t * log (x i+t))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using! tendsto_finsetSum Finset.univ (fun i _ => h i)
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold monomial
  rw [log_prod (fun i _ => (pow_pos (add_pos_of_nonneg_of_pos (p i) ht) (a i)).ne'),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [log_pow,mul_left_comm]

theorem rayScale {f g : ℝ → ℝ} (d : DifferentiableAt ℝ f 0) (z : f 0 = 0)
    (t : Tendsto (fun u => u * g u) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun u => f u * g u) (𝓝[>] 0) (𝓝 0) := by
  have m := d.hasDerivAt.tendsto_slope_zero_right.mul t
  simp only [z,zero_add,sub_zero,smul_eq_mul,mul_zero] at m
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have y0 : 0 < y := hy
  field_simp

end SpatialBarrier.Network

end

/-! ### ChartBridgeCost -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] {x : S → ℝ}

theorem rayCross (p : ∀ i, 0 ≤ x i) (a b : S → ℕ) (e : monomial x a = monomial x b) :
    Tendsto (fun t : ℝ => monomial (fun i => x i+t) a * log (monomial (fun i => x i+t) b))
      (𝓝[>] 0) (𝓝 (monomial x a * log (monomial x b))) := by
  have d (c : S → ℕ) : DifferentiableAt ℝ (fun t : ℝ => monomial (fun i => x i+t) c) 0 := by
    unfold monomial
    fun_prop
  by_cases z : monomial x a = 0
  · rw [z,zero_mul]
    exact rayScale (d a) (by simpa using! z) (rayLog p b)
  have w : (fun t : ℝ => monomial (fun i => x i+t) b) 0 ≠ 0 := by simpa [← e] using! z
  have h := ((d a).continuousAt.mul ((d b).continuousAt.log w)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using! h

theorem rayCost (p : ∀ i, 0 ≤ x i) (a b : S → ℕ) (e : monomial x a = monomial x b) :
    Tendsto (fun t : ℝ => directedCost (monomial (fun i => x i+t) a)
      (monomial (fun i => x i+t) b)) (𝓝[>] 0) (𝓝 0) := by
  have l (c : S → ℕ) : Tendsto (fun t : ℝ => monomial (fun i => x i+t) c)
      (𝓝[>] 0) (𝓝 (monomial x c)) := by
    have h : Continuous (fun t : ℝ => monomial (fun i => x i+t) c) := by unfold monomial; fun_prop
    simpa using! (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have t := (((rayCross p a a rfl).sub (rayCross p a b e)).sub (l a)).add (l b)
  rw [e,sub_self,zero_sub,neg_add_cancel] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h (c : S → ℕ) := monomialPos (fun i => add_pos_of_nonneg_of_pos (p i) (show 0 < r from hr)) c
  rw [directedCost,log_div (h a).ne' (h b).ne',mul_sub]

end SpatialBarrier.Network

end

/-! ### ChartBridgeDissipation -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {z q : S → ℝ}

theorem EdgeEqual.rayDissipation (e : N.EdgeEqual z q) (p : ∀ i, 0 ≤ z i)
    (hq : ∀ i, 0 < q i) :
    Tendsto (fun t : ℝ => N.dissipation (z + t • q) q) (𝓝[>] 0) (𝓝 0) := by
  have rp : ∀ i, 0 ≤ (z/q) i := fun i => div_nonneg (p i) (hq i).le
  have eq (t : ℝ) : (z + t • q)/q = (fun i => (z/q) i + t) := by
    funext i
    simp only [Pi.div_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,
      mul_div_cancel_right₀ t (hq i).ne']
  have t (a : E) := (rayCost rp (N.src a) (N.dst a) (e a)).const_mul (N.flux q a)
  simpa only [dissipation,eq,mul_zero,Finset.sum_const_zero] using!
    tendsto_finsetSum Finset.univ (fun i _ => t i)

end SpatialBarrier.Network

end

/-! ### ChartBridgeTube -/

section

open Real Filter Topology Set
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] {A : Finset S} {F : Finset (Finset A)}
    {q z M L : S → ℝ} {X : F → ℝ} {ε : ℝ}

theorem rayInputs (hq : ∀ i, 0 < q i) (p : ∀ i, 0 ≤ z i)
    (lo : ∀ i, i ∉ A → L i ≤ z i) (up : ∀ i, i ∉ A → z i < M i)
    (sm : ∀ i ∈ A, z i < ε)
    (xp : ∀ k, 0 ≤ X k) (b : ∀ k : F, ∀ a ∈ k.val, z a.val ≤ X k) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      let u := z + t • q
      let V := fun k => X k + t * ∑ i, q i
      (∀ i, 0 < u i) ∧ (∀ i, i ∉ A → L i ≤ u i) ∧ (∀ i, i ∉ A → u i ≤ M i) ∧
      (∀ i ∈ A, u i ≤ ε) ∧ (∀ k, 0 ≤ V k) ∧ (∀ k : F, ∀ a ∈ k.val, u a.val ≤ V k) := by
  have h (i) : Tendsto (fun t : ℝ => (z+t • q) i) (𝓝[>] 0) (𝓝 (z i)) := by
    have w : Continuous (fun t : ℝ => (z+t • q) i) := by fun_prop
    simpa using! (w.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, (i ∉ A → (z+t • q) i ≤ M i) ∧
      (i ∈ A → (z+t • q) i ≤ ε) := by
    apply eventually_all.mpr
    intro i
    by_cases m : i ∈ A
    · exact ((h i).eventually (gt_mem_nhds (sm i m))).mono fun _ e =>
        ⟨fun v => False.elim (v m),fun _ => le_of_lt e⟩
    exact ((h i).eventually (gt_mem_nhds (up i m))).mono fun _ e =>
      ⟨fun _ => le_of_lt e,fun v => False.elim (m v)⟩
  filter_upwards [self_mem_nhdsWithin,ev] with t ht ee
  have tp : 0 < t := ht
  have qp (i) := (hq i).le
  exact ⟨fun i => add_pos_of_nonneg_of_pos (p i) (mul_pos tp (hq i)),
    fun i m => (lo i m).trans (le_add_of_nonneg_right (mul_pos tp (hq i)).le),
    fun i => (ee i).1,fun i => (ee i).2,
    fun k => add_nonneg (xp k) (mul_nonneg tp.le (Finset.sum_nonneg fun i _ => qp i)),
    fun k a m => add_le_add (b k a m) (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => qp i) (Finset.mem_univ a.val)) tp.le)⟩

end SpatialBarrier.Network

end

/-! ### FaceSmooth -/

section

open scoped ContDiff
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem matrixSmooth (D : Finset S) (p : ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun v => N.donorMatrix A D (N.singletonRates A v) (N.rateScale A M) n) u := by
  let d := N.rateScale A M
  let P := fun v => N.routing A D (N.singletonRates A v) d
  have a : ContDiffAt ℝ ∞ P u := (N.routingSmooth A D M).contDiffAt
  have h := N.physicalRouting A D p ub
  have k : ContDiffAt ℝ ∞ (fun v => N.toll A D (N.singletonRates A v) d n) u := by
    let f := fun Q => mixedShift (N.route A D) (N.controlledDonor A D) Q n
    have b : ContDiffAt ℝ ∞ f (P u) :=
      mixedShiftSmooth (N.route A D) (N.controlledDonor A D) h.nonneg n
    change ContDiffAt ℝ ∞ (f ∘ P) u
    exact b.comp u a
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ ∞ (fun v => d * (P v j i -
    if j = i then 1 + N.toll A D (N.singletonRates A v) d n i else 0)) u
  by_cases b : j = i
  · simp only [ite_eq_left b]
    fun_prop
  simp only [ite_eq_right b]
  fun_prop

theorem faceSmooth {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun v => N.faceYield A F v M n) u := by
  have h := (physicalInverse c p ub n).2.1
  have a := matrixSmooth (N := N) (donors A F) p ub n
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro k
  simp only [faceYield,yields]
  fun_prop

end SpatialBarrier.Network

end

/-! ### ChartBridgeInactive -/

section

open Real Relation Filter Topology Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M L q : S → ℝ} {i j : S}

theorem edgeFee {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (hq : ∀ k, 0 < q k) (lp : ∀ k, k ∉ A → 0 < L k)
    (mp : ∀ k, k ∉ A → 0 < M k) (hi : i ∈ A) (hj : j ∈ donors A F)
    (path : ReflTransGen (N.Transfer A) i j) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧ ∀ (z : S → ℝ) (n : ℕ) (X : F → ℝ) (T : ℝ),
      (∀ k, 0 ≤ z k) → N.EdgeEqual z q →
      (∀ k, k ∉ A → L k ≤ z k) → (∀ k, k ∉ A → z k < M k) →
      (∀ k ∈ A, z k < ε) → 0 < z i → (∀ k, 0 ≤ X k) →
      (∀ k : F, ∀ a ∈ k.val, z a.val ≤ X k) → R ≤ T →
      Correction.fee X (N.faceYield A F z M n j) T (z i) = 0 := by
  obtain ⟨ε,H,ep,hp,u⟩ := faceActivity fam c hq lp mp hi hj path
  refine ⟨ε,log (H+1),ep,log_nonneg (le_add_of_nonneg_left hp),?_⟩
  intro z n X T p e lo up sm v xp b late
  apply switchLeft
  by_contra! s
  let w := fun t : ℝ => N.faceYield A F (z+t • q) M n j
  let V := fun (t : ℝ) (k : F) => X k + t * ∑ a, q a
  have r : Tendsto (fun t : ℝ => z+t • q) (𝓝[>] 0) (𝓝 z) := by
    have a : Continuous (fun t : ℝ => z+t • q) := by fun_prop
    simpa using! (a.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have wlim : Tendsto w (𝓝[>] 0) (𝓝 (N.faceYield A F z M n j)) := by
    have a := faceSmooth c (fun k h => (lp k h).trans_le (lo k h)) (fun k h => (up k h).le) n
    exact (contDiffAt_pi.mp a j).continuousAt.tendsto.comp r
  have score : Tendsto (fun t => Correction.score (V t) (w t) T (z i)) (𝓝[>] 0)
      (𝓝 (Correction.score X (N.faceYield A F z M n j) T (z i))) := by
    have a (k : F) : Tendsto (fun t => V t k) (𝓝[>] 0) (𝓝 (X k)) := by
      have y : Continuous (fun t => V t k) := by unfold V; fun_prop
      simpa [V] using! (y.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    exact (tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ =>
      (tendsto_pi_nhds.mp wlim k).mul (((a k).add_const (z i)).log
        (add_pos_of_nonneg_of_pos (xp k) v).ne'))).sub_const T
  have paid : z i ≤ H*(exp (-T)*z i+0) := by
    refine le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp r i)
      (((e.rayDissipation p hq).const_add _).const_mul _) ?_
    filter_upwards [rayInputs hq p lo up sm xp b,score.eventually (lt_mem_nhds s)] with t y a
    exact u _ n (V t) (z i) T y.1 y.2.1 y.2.2.1 y.2.2.2.1 v y.2.2.2.2.1 y.2.2.2.2.2 a
  have lt : H < exp T := (lt_add_one H).trans_le ((log_le_iff_le_exp (by positivity)).mp late)
  have small : H * exp (-T) < 1 := by
    rw [exp_neg,← div_eq_mul_inv]
    exact (div_lt_one (exp_pos T)).mpr lt
  rw [add_zero,← mul_assoc] at paid
  exact (not_lt.mpr paid) (mul_lt_of_lt_one_left v small)

end SpatialBarrier.Network

end

/-! ### ChartBridgeSupport -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M z : S → ℝ}

theorem donorInverseTransfer {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < z i) (ub : ∀ i, i ∉ A → z i ≤ M i)
    (n : ℕ) (i j : S)
    (nz : N.donorInverse A (donors A F) (N.singletonRates A z) (N.rateScale A M) n j i ≠ 0) :
    ReflTransGen (N.Transfer A) i j := by
  by_contra h
  have m := (N.physicalRouting A (donors A F) p ub).mixed (completionEscape c)
  let b := fun l => if j = l then (1:ℝ) else 0
  have y : ∀ l, 0 ≤ b l := by intro l; unfold b; split <;> norm_num
  have e := m.off n b y i (fun l path => ite_eq_right
    (show j ≠ l from fun r => h (r.symm ▸ routeTransfer path)))
  exact nz ((congrArg (fun x => x / N.rateScale A M) e).trans (zero_div _))

end SpatialBarrier.Network

end

/-! ### ChartBridgeUniform -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M L q : S → ℝ}

theorem allEdgeFees {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (hq : ∀ k, 0 < q k) (lp : ∀ k, k ∉ A → 0 < L k)
    (mp : ∀ k, k ∉ A → 0 < M k) :
    ∃ ε > (0:ℝ), ∀ (z : S → ℝ) (n : ℕ) (X : F → ℝ) (K : ℝ),
      (∀ k, 0 ≤ z k) → N.EdgeEqual z q →
      (∀ k, k ∉ A → L k ≤ z k) → (∀ k, k ∉ A → z k < M k) →
      missing A z ≤ ε → (∀ k, 0 ≤ X k) →
      (∀ k : F, ∀ a ∈ k.val, z a.val ≤ X k) → 1 ≤ K →
      ∀ i ∈ A, 0 < z i → ∀ j ∈ donors A F,
        N.donorInverse A (donors A F) (N.singletonRates A z) (N.rateScale A M) n j i ≠ 0 →
        Correction.fee X (N.faceYield A F z M n j) (K*(-log (missing A z))) (z i) = 0 := by
  classical
  let W := {b : S × S // b.1 ∈ A ∧ b.2 ∈ donors A F ∧ ReflTransGen (N.Transfer A) b.1 b.2}
  choose e R ep rp u using fun w : W =>
    edgeFee fam c hq lp mp w.property.1 w.property.2.1 w.property.2.2
  obtain ⟨d,dp,b⟩ := Frame.commonSmall e ep
  let C := ∑ w, R w
  refine ⟨min d (exp (-C)),lt_min dp (exp_pos _),?_⟩
  intro z n X K p eq lo up sm xp cover kp i hi v j hj nz
  have path := donorInverseTransfer c (fun k h => (lp k h).trans_le (lo k h))
    (fun k h => (up k h).le) n i j nz
  let w : W := ⟨(i,j),hi,hj,path⟩
  have le (k) (hk : k ∈ A) : z k ≤ missing A z :=
    Finset.single_le_sum (fun l _ => p l) hk
  have a : R w ≤ C := Finset.single_le_sum (fun l _ => rp l) (Finset.mem_univ w)
  have l : C ≤ -log (missing A z) :=
    le_neg.mpr ((log_le_iff_le_exp (v.trans_le (le i hi))).mpr (sm.trans (min_le_right _ _)))
  exact u w z n X _ p eq lo up
    (fun k hk => ((le k hk).trans (sm.trans (min_le_left _ _))).trans_lt (b w))
    v xp cover ((a.trans l).trans (le_mul_of_one_le_left (((rp w).trans a).trans l) kp))

end SpatialBarrier.Network

end

/-! ### ChartBridgePhysical -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M L q : S → ℝ} {J : Type*} [Fintype J]

theorem edgeCorrectionZero {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (hq : ∀ k, 0 < q k) (lp : ∀ k, k ∉ A → 0 < L k)
    (mp : ∀ k, k ∉ A → 0 < M k) :
    ∃ ε > (0:ℝ), ∀ (z : S → ℝ) (n : ℕ) (K : ℝ) (χ : (S → ℝ) → ℝ)
      (R : (S → ℝ) → J → J → ℝ) (W : (S → ℝ) → J → F → ℝ) (B : F → Finset S) (o : J → S),
      (∀ k, 0 ≤ z k) → N.EdgeEqual z q →
      (∀ k, k ∉ A → L k ≤ z k) → (∀ k, k ∉ A → z k < M k) →
      missing A z ≤ ε → 1 ≤ K → (∀ i, o i ∈ donors A F) →
      (∀ k : F, ∀ a ∈ k.val, a.val ∈ B k) →
      (∀ j i, R z j i = N.donorInverse A (donors A F) (N.singletonRates A z)
        (N.rateScale A M) n (o j) (o i)) →
      (∀ j, W z j = N.faceYield A F z M n (o j)) →
      Correction.localCorrection χ R W K A B o z = 0 := by
  obtain ⟨ε,ep,r⟩ := allEdgeFees fam c hq lp mp
  refine ⟨ε,ep,?_⟩
  intro z n K χ R W B o p eq lo up sm kp mem cover inv yield
  let X := fun k => ∑ l ∈ B k, z l
  have zero := r z n X K p eq lo up sm
    (fun _ => Finset.sum_nonneg fun l _ => p l)
    (fun k a h => Finset.single_le_sum (fun l _ => p l) (cover k a h)) kp
  unfold Correction.localCorrection Correction.physical Correction.potential
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (p (o i)).eq_or_lt with v|v
  · exact mul_eq_zero_of_left v.symm _
  apply mul_eq_zero_of_right
  unfold Correction.price
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inv,yield]
  by_cases b : N.donorInverse A (donors A F) (N.singletonRates A z)
      (N.rateScale A M) n (o j) (o i) = 0
  · rw [b,zero_mul]
  exact mul_eq_zero_of_right _ (zero (o i) (Finset.mem_filter.mp (mem i)).1 v (o j) (mem j) b)

end SpatialBarrier.Network

end

/-! ### ChartBridgeLocal -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M x : S → ℝ}

noncomputable def inverseField (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (m : ℕ) (x : S → ℝ) (j i : donors A F) :=
  N.donorInverse A (donors A F) (N.singletonRates A x) (N.rateScale A M) m j.val i.val

noncomputable def yieldField (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (m : ℕ) (x : S → ℝ) (j : donors A F) :=
  N.faceYield A F x M m j.val

def terminalSet (A : Finset S) (F : Finset (Finset A)) (k : F) : Finset S :=
  k.val.image Subtype.val

theorem correctionSmoothNear {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (m : ℕ) (p : ∀ i, i ∉ A → 0 < x i ∧ x i < M i) :
    (∀ j i, SmoothNear (fun y => N.inverseField A F M m y j i) x) ∧
    (∀ j k, SmoothNear (fun y => N.yieldField A F M m y j k) x) := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ i, i ∉ A → 0 < y i ∧ y i ≤ M i := by
    apply eventually_all.mpr
    intro i
    by_cases b : i ∈ A
    · exact Eventually.of_forall fun _ h => False.elim (h b)
    have a := (continuous_apply i : Continuous (fun y : S → ℝ => y i)).tendsto x
    filter_upwards [a.eventually (lt_mem_nhds (p i b).1),
      a.eventually (gt_mem_nhds (p i b).2)] with y h k
    exact fun _ => ⟨h,le_of_lt k⟩
  constructor
  · intro j i
    filter_upwards [ev] with y b
    have h := (physicalInverse c (fun l t => (b l t).1) (fun l t => (b l t).2) m).2.1
    exact contDiffAt_pi.mp (contDiffAt_pi.mp h j.val) i.val
  intro j k
  filter_upwards [ev] with y b
  have h := faceSmooth c (fun l t => (b l t).1) (fun l t => (b l t).2) m
  exact contDiffAt_pi.mp (contDiffAt_pi.mp h j.val) k

end SpatialBarrier.Network

end

/-! ### ChartBridgeAtoms -/

section

open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


def highSources (N : Network S E) (A : Finset S) : Finset E :=
  Finset.univ.filter (fun e => 2 ≤ ∑ i ∈ A, N.src e i)

def landed (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (e : E) :
    Finset (donors A F) :=
  Finset.univ.filter (fun i => 0 < projection A (N.dst e) i.val)

abbrev hitAtoms (N : Network S E) (A : Finset S) (F : Finset (Finset A)) :=
  Σ e : N.highSources A, ↥(N.landed A F e.val)

noncomputable def hitMass (u : S → ℝ) (o : N.hitAtoms A F) :=
  monomial (missingPart A u) (N.src o.1.val)

noncomputable def hitCoeff (u : S → ℝ) (o : N.hitAtoms A F) :=
  N.flux (residentPart A u) o.1.val * (N.dst o.1.val o.2.val.val : ℝ)

theorem hitBill (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (X : F → ℝ) (T : ℝ) :
    ∑ o : N.hitAtoms A F, hitMass u o *
      reachableFees (N.inverseField A F M n u) X (N.yieldField A F M n u) T o.2.val
        (hitMass u o) =
    ∑ e ∈ N.highSources A, N.inlet A F u M n X T e := by
  unfold hitAtoms
  rw [Fintype.sum_sigma,← Finset.sum_attach (N.highSources A) (N.inlet A F u M n X T)]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold inlet incomingBill
  exact Finset.sum_attach (N.landed A F e.val)
    (fun i => monomial (missingPart A u) (N.src e.val) *
      reachableFees (N.inverseField A F M n u) X (N.yieldField A F M n u) T i
        (monomial (missingPart A u) (N.src e.val)))

omit [Fintype S] in
theorem hitPositive (o : N.hitAtoms A F) : 0 < N.dst o.1.val o.2.val.val := by
  have h := (Finset.mem_filter.mp o.2.property).2
  simpa only [projection,ite_eq_left (Finset.mem_filter.mp o.2.val.property).1] using! h

theorem hitFlow (u : S → ℝ) (j : donors A F) :
    ∑ o : N.hitAtoms A F, (if o.2.val = j then hitCoeff u o*hitMass u o else 0) =
    ∑ e ∈ N.highSources A, N.flux u e * (N.dst e j.val : ℝ) := by
  unfold hitAtoms
  rw [Fintype.sum_sigma,← Finset.sum_attach (N.highSources A)
    (fun e => N.flux u e * (N.dst e j.val : ℝ))]
  refine Finset.sum_congr rfl fun e _ => ?_
  let g (i : donors A F) := if i = j then N.flux u e.val * (N.dst e.val i.val : ℝ) else 0
  trans ∑ i ∈ N.landed A F e.val, g i
  · rw [← Finset.sum_attach (N.landed A F e.val) g]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g,hitCoeff,hitMass,flux]
    rw [mul_right_comm,mul_assoc (N.k e.val) (monomial (residentPart A u) _),splitMass]
  rw [Finset.sum_eq_single j (fun i _ h => ite_eq_right h)]
  · simp
  intro out
  have z : N.dst e.val j.val = 0 := by
    by_contra ne
    apply out
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simpa only [projection,ite_eq_left (Finset.mem_filter.mp j.property).1] using! Nat.pos_of_ne_zero ne⟩
  simp [z]

end SpatialBarrier.Network

end

/-! ### ChartBridgeUnary -/

section

open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


def fromDonor (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (e : E) :=
  ∃ k : donors A F, projection A (N.src e) = unitCount k.val

noncomputable def unaryFlow (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u : S → ℝ) (j : donors A F) (e : E) :=
  ∑ k : donors A F, N.singletonRates A u k.val e *
    ((projection A (N.dst e) j.val : ℝ) - if j.val = k.val then 1 else 0) * u k.val

omit [Fintype S] [Fintype E] in
theorem donorSingle {e : E} {k : donors A F}
    (h : projection A (N.src e) = unitCount k.val) :
    ∑ i ∈ A, N.src e i = 1 := by
  have w (i : S) (b : i ∈ A) : N.src e i = unitCount k.val i := by
    simpa [projection,b] using! congrFun h i
  rw [Finset.sum_congr rfl w]
  simp [unitCount,Pi.single_apply,(Finset.mem_filter.mp k.property).1]

omit [Fintype E] in
theorem unaryOn {e : E} (h : N.fromDonor A F e) (u : S → ℝ) (j : donors A F) :
    N.unaryFlow A F u j e = N.flux u e * ((N.dst e j.val : ℝ) - (N.src e j.val : ℝ)) := by
  classical
  obtain ⟨k,h⟩ := h
  have b := (Finset.mem_filter.mp j.property).1
  have c := congrFun h j.val
  simp only [projection,ite_eq_left b,unitCount,Pi.single_apply] at c
  unfold unaryFlow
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
theorem unaryOff {e : E} (h : ¬ N.fromDonor A F e) (u : S → ℝ) (j : donors A F) :
    N.unaryFlow A F u j e = 0 := by
  exact Finset.sum_eq_zero fun i _ => by
    simp [singletonRates,show projection A (N.src e) ≠ unitCount i.val from fun w => h ⟨i,w⟩]

noncomputable def diagonalLoss (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (j : donors A F) :=
  N.rateScale A M * N.toll A (donors A F) (N.singletonRates A u) (N.rateScale A M) n j.val * u j.val

theorem unaryColumn (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (N : Network S E) (n : ℕ) (j : donors A F) :
    ∑ e, N.unaryFlow A F u j e =
      (∑ k : donors A F, N.donorMatrix A (donors A F) (N.singletonRates A u)
        (N.rateScale A M) n j.val k.val * u k.val) + N.diagonalLoss A F u M n j := by
  have r := N.physicalRouting A (donors A F) p ub
  unfold unaryFlow
  rw [Finset.sum_comm]
  simp_rw [fun k : donors A F => r.column n k.property j.val,sub_mul,arrowColumn,Finset.sum_mul]
  rw [Finset.sum_sub_distrib]
  simp [ite_mul,diagonalLoss]

end SpatialBarrier.Network

end

/-! ### ChartBridgeSplit -/

section

open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


noncomputable def extraSources (N : Network S E) (A : Finset S) (F : Finset (Finset A)) :
    Finset E := by
  classical
  exact Finset.univ.filter (fun e => touches A (N.src e) ∧
    e ∉ N.highSources A ∧ ¬ N.fromDonor A F e)

noncomputable def extraInput (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (j : donors A F) :=
  N.diagonalLoss A F u M n j +
    ∑ e ∈ N.extraSources A F, N.flux u e * (N.dst e j.val : ℝ)

omit [Fintype S] in
theorem extraSourceTerminal {e : E} (h : e ∈ N.extraSources A F) :
    ∃ k : F, ∃ i ∈ k.val, projection A (N.src e) = unitCount i.val := by
  classical
  obtain ⟨⟨i,b,p⟩,l,t⟩ := (Finset.mem_filter.mp h).2
  have sm : ¬ 2 ≤ ∑ x ∈ A, projection A (N.src e) x := by
    intro big
    apply l
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rwa [Finset.sum_congr rfl (show ∀ x ∈ A, projection A (N.src e) x = N.src e x
        from fun x a => by simp [projection,a])] at big⟩
  have r := lowUnit (A := A) (a := projection A (N.src e)) (j := i)
    (fun x a => by simp [projection,a]) sm (by simpa [projection,b] using! Nat.pos_of_ne_zero p)
  by_contra! z
  exact t ⟨⟨i,Finset.mem_filter.mpr ⟨b,fun k x a w => z k x a (w.symm ▸ r)⟩⟩,r⟩

theorem splitInput (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (j : donors A F) :
    N.field u j.val ≤
      (∑ k : donors A F, N.donorMatrix A (donors A F) (N.singletonRates A u)
        (N.rateScale A M) n j.val k.val * u k.val) + N.extraInput A F u M n j +
      ∑ o : N.hitAtoms A F, (if o.2.val = j then hitCoeff u o*hitMass u o else 0) := by
  classical
  rw [hitFlow,extraInput,← add_assoc,← unaryColumn (fun i _ => up i) ub N n j]
  unfold field extraSources highSources
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have p := N.fluxPos up e
  have t : 0 ≤ N.flux u e * (N.dst e j.val : ℝ) := by positivity
  have z : N.flux u e * ((N.dst e j.val : ℝ)-(N.src e j.val : ℝ)) ≤
      N.flux u e * (N.dst e j.val : ℝ) := mul_le_mul_of_nonneg_left
        (sub_le_self _ (by positivity)) p.le
  by_cases d : N.fromDonor A F e
  · rw [unaryOn d]
    split_ifs <;> linarith
  rw [unaryOff d,zero_add]
  by_cases b : 2 ≤ ∑ i ∈ A, N.src e i
  · rw [ite_eq_left b]
    split <;> linarith
  rw [ite_eq_right b,add_zero]
  by_cases h : touches A (N.src e)
  · rw [ite_eq_left ⟨h,by simpa using! b,d⟩]
    exact z
  have a : N.dst e j.val = 0 := by
    by_contra ne
    exact h ((cut e).mpr ⟨_,(Finset.mem_filter.mp j.property).1,ne⟩)
  simpa [h,a] using! z

end SpatialBarrier.Network

end

/-! ### ExchangeArrow -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {u : S → ℝ}

noncomputable def pickFlow (N : Network S E) (A : Finset S) (B : Finset A)
    (p : E → B) (u : S → ℝ) (i : B) (e : E) :=
  (∑ j : B, (if p e = i then N.singletonRates A u j.val.val e else 0) * u j.val.val) -
    N.singletonRates A u i.val.val e * u i.val.val

theorem exchangeSum (N : Network S E) (A : Finset S) (B : Finset A)
    (p : E → B) (u : S → ℝ) (i : B) :
    N.exchangeDrift A B p u i = ∑ e, N.pickFlow A B p u i e := by
  classical
  unfold exchangeDrift imbalance chosenRates pickFlow
  rw [neg_sub,Finset.sum_sub_distrib,Finset.sum_comm (f := fun j e =>
    if p e = j then N.singletonRates A u i.val.val e else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype E] in
theorem Picks.pickEstimate (pick : N.Picks A B p) (up : ∀ i, 0 < u i)
    (i : B) (e : E) (h : ∃ j : B, projection A (N.src e) = unitCount j.val.val) :
    N.pickFlow A B p u i e ≤
      N.flux u e * ((N.dst e i.val.val : ℝ) - (N.src e i.val.val : ℝ)) := by
  classical
  obtain ⟨j,h⟩ := h
  have uniq (l : B) (ne : l ≠ j) : projection A (N.src e) ≠ unitCount l.val.val := by
    intro z
    have s := congrFun (z.symm.trans h) l.val.val
    simp [unitCount,show l.val.val ≠ j.val.val from fun a => ne (Subtype.ext (Subtype.ext a))] at s
  have src : N.singletonRates A u i.val.val e * u i.val.val =
      N.flux u e * (N.src e i.val.val : ℝ) := by
    rw [N.singletonFlux A u i.val e]
    have c := congrFun h i.val.val
    simp only [projection,ite_eq_left i.val.property,unitCount,Pi.single_apply] at c
    by_cases ne : i = j
    · subst i
      simp [atUnit,h,c]
    simp only [atUnit,ite_eq_right (uniq i ne),c,
      ite_eq_right (show i.val.val ≠ j.val.val from fun a => ne (Subtype.ext (Subtype.ext a)))]
    simp
  rw [pickFlow,src,mul_sub,Finset.sum_eq_single j]
  · apply sub_le_sub _ le_rfl
    have pos := N.fluxPos up e
    split
    · rename_i eq
      rw [N.singletonFlux A u j.val e]
      have b := pick j e h
      rw [eq,projection,ite_eq_left i.val.property] at b
      simp only [atUnit,ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) pos.le
    simp only [zero_mul]
    positivity
  · intro l _ ne
    simp [singletonRates,uniq l ne]
  simp

end SpatialBarrier.Network

end
