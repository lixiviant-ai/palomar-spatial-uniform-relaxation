module

/- Adapted from spatial-global-attractor, Spatial/Part10.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Tactic.FieldSimp
public import SpatialRelaxation.SelectorTree
public import SpatialRelaxation.SelectorCounts
public import SpatialRelaxation.SelectorMoves
public import SpatialRelaxation.SelectorDemand
public import SpatialRelaxation.SelectorPolicy
public import SpatialRelaxation.SelectorGain

@[expose] public section

/-! ### RoutingBounds -/

section

open Set
namespace SpatialBarrier

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]

theorem routingBounds {B : Set X} (c : IsCompact B) (P : X → ι → ι → ℝ)
    (R : ι → ι → Prop) (s : ContinuousOn P B)
    (edges : ∀ x ∈ B, ∀ i j, R i j → 0 < P x j i) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ x ∈ B,
      (∀ i, ∑ j, P x j i ≤ K) ∧ ∀ i j, R i j → δ ≤ P x j i := by
  classical
  have a (i : ι) : ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ B, ∑ j, P x j i ≤ k := by
    have f : ContinuousOn (fun x => ∑ j, P x j i) B := by fun_prop
    obtain ⟨k,h⟩ := c.exists_bound_of_continuousOn f
    exact ⟨|k|,abs_nonneg _,fun x hx =>
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((h x hx).trans (le_abs_self _)))⟩
  have b (z : ι × ι) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ B, R z.1 z.2 → d ≤ P x z.2 z.1 := by
    by_cases e : R z.1 z.2
    · by_cases ne : B.Nonempty
      · have f : ContinuousOn (fun x => P x z.2 z.1) B := by fun_prop
        obtain ⟨y,hy,t⟩ := c.exists_isMinOn ne f
        exact ⟨_,edges y hy _ _ e,fun _ hx _ => t hx⟩
      exact ⟨1,one_pos,fun x hx => (ne ⟨x,hx⟩).elim⟩
    exact ⟨1,one_pos,fun _ _ h => (e h).elim⟩
  choose k kp ku using a
  choose d dp dl using b
  obtain ⟨δ,p,l⟩ := Frame.commonSmall d dp
  refine ⟨∑ i, k i,δ,Finset.sum_nonneg fun i _ => kp i,p,fun x hx => ⟨?_,?_⟩⟩
  · exact fun i => (ku i x hx).trans
      (Finset.single_le_sum (fun j _ => kp j) (Finset.mem_univ _))
  exact fun i j e => (l (i,j)).le.trans (dl (i,j) x hx e)

end SpatialBarrier

end

/-! ### RoutingEdges -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype E] [DecidableEq S] {N : Network S E}
  {A D : Finset S} {r : S → E → ℝ} {d : ℝ}

theorem offDiag (N : Network S E) (r : S → E → ℝ) (d : ℝ) (i j : S) (n : j ≠ i) (b : i ∈ D) :
    N.routing A D r d j i =
      (∑ e, r i e * (projection A (N.dst e) j : ℝ)) / d := by
  simp [routing,padded,arrowColumn,b,n]

theorem Routed.nonneg (h : N.Routed A D r d) (j i : S) : 0 ≤ N.routing A D r d j i := by
  by_cases n : j = i
  · subst j
    exact (h.diagonal i).le
  by_cases b : i ∈ D
  · rw [N.offDiag r d i j n b]
    exact div_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (h.pos i b e)
      (Nat.cast_nonneg _)) (zero_lt_one.trans h.large).le
  simp [routing,padded,b,n]

theorem Routed.graph (h : N.Routed A D r d) (i j : S) :
    0 < N.routing A D r d j i ↔ N.route A D i j := by
  by_cases n : j = i
  · subst j
    exact iff_of_true (h.diagonal i) (.inl rfl)
  by_cases b : i ∈ D
  · rw [N.offDiag r d i j n b,lt_div_iff₀ (zero_lt_one.trans h.large),zero_mul]
    constructor
    · intro t
      by_contra g
      apply t.not_ge
      refine Finset.sum_nonpos fun e _ => ?_
      rcases (h.pos i b e).eq_or_lt with z|z
      · rw [← z,zero_mul]
      have x : projection A (N.dst e) j = 0 := Nat.eq_zero_of_not_pos fun l =>
        g (.inr ⟨b,e,(h.support i b e).mp z,l⟩)
      simp [x]
    · rintro (w|⟨_,e,f,l⟩)
      · exact (n w.symm).elim
      exact Finset.sum_pos' (fun a _ => mul_nonneg (h.pos i b a) (Nat.cast_nonneg _))
        ⟨e,Finset.mem_univ _,mul_pos ((h.support i b e).mpr f) (by exact_mod_cast l)⟩
  simp [routing,padded,b,n,route,Ne.symm n]

end SpatialBarrier.Network

end

/-! ### RoutingMass -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype E] [DecidableEq S] {N : Network S E}
  {A D B : Finset S} {r : S → E → ℝ} {d : ℝ} {i : S}

theorem routingSum (N : Network S E) (A D : Finset S) (r : S → E → ℝ)
    (d : ℝ) (b : i ∈ B) (m : i ∈ D) :
    ∑ j ∈ B, N.routing A D r d j i =
      1 + (∑ e, r i e * ((∑ j ∈ B, (projection A (N.dst e) j : ℝ))-1))/d := by
  simp only [routing,padded,ite_eq_left m,Finset.sum_add_distrib,← Finset.sum_div,
    Finset.sum_ite_eq',b,ite_true,arrowColumn]
  rw [Finset.sum_comm (s := B)]
  simp [← Finset.mul_sum,Finset.sum_sub_distrib,b]

theorem Routed.mass (h : N.Routed A D r d) (b : i ∈ B) (m : i ∈ D)
    (unary : ∀ e, 0 < r i e → ∀ j ∈ B, 0 < projection A (N.dst e) j →
      projection A (N.dst e) = unitCount j) :
    (∑ j ∈ B, N.routing A D r d j i ≤ 1) ∧
    ((∃ e, projection A (N.src e) = unitCount i ∧ ∀ j ∈ B, projection A (N.dst e) j = 0) →
      ∑ j ∈ B, N.routing A D r d j i < 1) := by
  have dp := zero_lt_one.trans h.large
  have t (e : E) (_ : e ∈ Finset.univ) :
      r i e * ((∑ j ∈ B, (projection A (N.dst e) j : ℝ))-1) ≤ 0 := by
    rcases (h.pos i m e).eq_or_lt with z|z
    · rw [← z,zero_mul]
    apply mul_nonpos_of_nonneg_of_nonpos z.le
    apply sub_nonpos.mpr
    by_cases a : ∃ j ∈ B, 0 < projection A (N.dst e) j
    · obtain ⟨j,l,p⟩ := a
      rw [unary e z j l p]
      simp [unitCount,Pi.single_apply,l]
    push Not at a
    have y := Finset.sum_eq_zero (s := B) (f := fun j => (projection A (N.dst e) j : ℝ))
      (fun j l => by simp only [Nat.eq_zero_of_le_zero (a j l),Nat.cast_zero])
    rw [y]
    exact zero_le_one
  rw [routingSum N A D r d b m]
  refine ⟨add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos t) dp.le),?_⟩
  rintro ⟨e,f,g⟩
  apply add_lt_of_neg_right
  apply div_neg_of_neg_of_pos _ dp
  refine Finset.sum_neg' t ⟨e,Finset.mem_univ _,?_⟩
  have y := Finset.sum_eq_zero (s := B) (f := fun j => (projection A (N.dst e) j : ℝ))
    (fun j l => by simp only [g j l,Nat.cast_zero])
  rw [y]
  exact mul_neg_of_pos_of_neg ((h.support i m e).mpr f) (by norm_num)

end SpatialBarrier.Network

end

/-! ### RoutingBlocks -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
  {A D : Finset S} {r : S → E → ℝ} {d : ℝ}

def controlledDonor (N : Network S E) (A D : Finset S) (i : S) :=
  i ∈ D ∧ N.Marked A i

omit [Fintype S] [Fintype E] in
theorem controlledBack {i j : S} (p : ReflTransGen (N.route A D) i j)
    (m : N.controlledDonor A D j) : N.controlledDonor A D i := by
  refine ⟨?_,m.2.predecessor (routeTransfer p)⟩
  by_contra o
  exact o ((routeFixed o p) ▸ m.1)

theorem Routed.mixed (h : N.Routed A D r d)
    (escape : ∀ B : Finset S, B.Nonempty → B ⊆ D →
      ∃ i ∈ B, ∃ e, projection A (N.src e) = unitCount i ∧
        ∀ j ∈ B, projection A (N.dst e) j = 0) :
    MixedBlocks (N.route A D) (N.controlledDonor A D) (N.routing A D r d) := by
  refine ⟨h.nonneg,fun j i => (h.graph i j).mp,?_,?_⟩
  · intro i j b
    obtain ⟨u,v⟩ := memBlock.mp b
    exact ⟨controlledBack u,controlledBack v⟩
  intro i free
  apply blockLeaky h.nonneg (fun a b => (h.graph a b).mpr)
  all_goals
    have bi : i ∈ blockOf (N.route A D) i := memBlock.mpr ⟨.refl,.refl⟩
    by_cases u : i ∈ D
    · have sub : blockOf (N.route A D) i ⊆ D := by
        intro a b
        by_contra x
        have eq := routeFixed x (memBlock.mp b).2
        exact x (eq ▸ u)
      have f (a) (ha : a ∈ blockOf (N.route A D) i) :=
        h.mass ha (sub ha) (by
          intro e p j bj l
          by_contra y
          exact free ⟨u,a,e,j,routeTransfer (memBlock.mp ha).1,(h.support a (sub ha) e).mp p,l,
            routeTransfer ((memBlock.mp bj).2.trans (memBlock.mp ha).1),y⟩)
      first
      | exact fun a b => (f a b).1
      | obtain ⟨a,b,g⟩ := escape _ ⟨i,bi⟩ sub
        exact ⟨a,b,(f a b).2 g⟩
    · have eq : blockOf (N.route A D) i = {i} := by
        ext a
        exact ⟨fun b => Finset.mem_singleton.mpr (routeFixed u (memBlock.mp b).1),
          fun b => (Finset.mem_singleton.mp b).symm ▸ bi⟩
      have t : N.routing A D r d i i < 1 := by
        simp only [routing,padded,ite_eq_right u,ite_true]
        apply add_lt_of_neg_right
        exact div_neg_of_neg_of_pos (by norm_num) (zero_lt_one.trans h.large)
      rw [eq]
      first
      | simpa using! t.le
      | simpa using! t

end SpatialBarrier.Network

end

/-! ### MixedResolvent -/

section

open scoped ContDiff
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → ι → Prop} {C : ι → Prop}
  {P : ι → ι → ℝ} {d : ℝ}

noncomputable def drift (d : ℝ) (P : ι → ι → ℝ) (k : ι → ℝ) (j i : ι) :=
  d * (P j i - if j = i then 1+k i else 0)

noncomputable def resolventRow (d : ℝ) (R : ι → ι → Prop) (C : ι → Prop) (n : ℕ)
    (P : ι → ι → ℝ) (j i : ι) :=
  (mixedOp R C P n).inverse (fun l => if j = l then 1 else 0) i / d

theorem MixedBlocks.resolvent (h : MixedBlocks R C P) (hd : 0 < d) (n : ℕ) (j i : ι) :
    ∑ l, resolventRow d R C n P j l * drift d P (mixedShift R C P n) l i =
      if j = i then -1 else 0 := by
  let b := fun l => if j = l then (1:ℝ) else 0
  let v := (mixedOp R C P n).inverse b
  let k := mixedShift R C P n
  have eq : (1 + k i)*v i - ∑ l, v l * P l i = b i :=
    congrFun (h.invertible n |>.self_apply_inverse b) i
  calc
    _ = ∑ l, v l * (P l i - if l = i then 1+k i else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      change v l / d * (d * _) = _
      rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    _ = -b i := by
      simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
      linarith only [eq]
    _ = _ := by by_cases hj : j = i <;> simp [b,hj]

theorem MixedBlocks.resolventSmooth (h : MixedBlocks R C P) (d : ℝ) (n : ℕ) :
    ContDiffAt ℝ ∞ (resolventRow d R C n) P := by
  apply contDiffAt_pi.mpr
  intro j
  have a := (h.smooth n).clm_apply
    (contDiffAt_const (c := fun l => if j = l then (1:ℝ) else 0))
  apply contDiffAt_pi.mpr
  intro i
  exact (contDiffAt_pi.mp a i).div_const d

end SpatialBarrier

end

/-! ### DonorResolvent -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
  {A D : Finset S} {r : S → E → ℝ} {d : ℝ}

noncomputable def toll (N : Network S E) (A D : Finset S) (r : S → E → ℝ) (d : ℝ) (n : ℕ) :=
  mixedShift (N.route A D) (N.controlledDonor A D) (N.routing A D r d) n

noncomputable def donorMatrix (N : Network S E) (A D : Finset S) (r : S → E → ℝ)
    (d : ℝ) (n : ℕ) :=
  drift d (N.routing A D r d) (N.toll A D r d n)

noncomputable def donorInverse (N : Network S E) (A D : Finset S) (r : S → E → ℝ)
    (d : ℝ) (n : ℕ) :=
  resolventRow d (N.route A D) (N.controlledDonor A D) n (N.routing A D r d)

theorem Routed.column (h : N.Routed A D r d) (n : ℕ) {i : S} (b : i ∈ D) (j : S) :
    N.donorMatrix A D r d n j i = N.arrowColumn A i (r i) j -
      if j = i then d * N.toll A D r d n i else 0 := by
  have dp := (zero_lt_one.trans h.large).ne'
  unfold donorMatrix drift routing
  rw [padded,ite_eq_left b]
  by_cases e : j = i
  · simp only [ite_eq_left e]
    rw [add_sub_add_left_eq_sub,mul_sub,mul_div_cancel₀ _ dp]
  simp only [ite_eq_right e,zero_add,sub_zero,mul_div_cancel₀ _ dp]

theorem Routed.free (h : N.Routed A D r d) (n : ℕ) :
    N.FreeColumns A D (N.donorMatrix A D r d n) := by
  classical
  intro i b u
  refine ⟨r i,h.pos i b,?_,fun e => (h.support i b e).mp⟩
  intro j
  have t : ¬ N.controlledDonor A D i := fun f => u f.2
  rw [h.column n b j]
  simp [toll,mixedShift,t]

theorem Routed.principal (h : N.Routed A D r d)
    (m : MixedBlocks (N.route A D) (N.controlledDonor A D) (N.routing A D r d))
    (n : ℕ) (k : S) (b : k ∈ D) (i : S) :
    ∑ l ∈ D, N.donorInverse A D r d n k l * N.donorMatrix A D r d n l i =
      if k = i then -1 else 0 := by
  refine Eq.trans ?_ (m.resolvent (zero_lt_one.trans h.large) n k i)
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ u
  let f := fun a => if k = a then (1:ℝ) else 0
  have p (a) : 0 ≤ f a := by unfold f; split <;> norm_num
  have z := m.off n f p j (fun a e => ite_eq_right (fun t : k = a => u ((t.trans (routeFixed u e)) ▸ b)))
  unfold donorInverse resolventRow
  dsimp only [f] at z
  rw [z,zero_div,zero_mul]

end SpatialBarrier.Network

end

/-! ### PhysicalInverse -/

section

open scoped ContDiff
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] (N : Network S E)
    (A D : Finset S) (M : S → ℝ)

theorem routingSmooth : ContDiff ℝ ∞
    (fun u => N.routing A D (N.singletonRates A u) (N.rateScale A M)) := by
  have t := N.singletonSmooth A
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro i
  by_cases b : i ∈ D
  · simp only [routing,padded,ite_eq_left b,arrowColumn]
    fun_prop
  simp only [routing,padded,ite_eq_right b]
  exact contDiff_const

variable {N A D M} {F : Finset (Finset A)} {u : S → ℝ}

theorem physicalInverse {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) :
    N.FreeColumns A (donors A F)
      (N.donorMatrix A (donors A F) (N.singletonRates A u) (N.rateScale A M) n) ∧
    ContDiffAt ℝ ∞ (fun v => N.donorInverse A (donors A F)
      (N.singletonRates A v) (N.rateScale A M) n) u ∧
    (∀ k ∈ donors A F, ∀ i, ∑ l ∈ donors A F,
      N.donorInverse A (donors A F) (N.singletonRates A u) (N.rateScale A M) n k l *
      N.donorMatrix A (donors A F) (N.singletonRates A u) (N.rateScale A M) n l i =
        if k = i then -1 else 0) := by
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  exact ⟨h.free n,(m.resolventSmooth (N.rateScale A M) n).comp u
    (N.routingSmooth A (donors A F) M).contDiffAt,h.principal m n⟩

end SpatialBarrier.Network

end

/-! ### PhysicalGain -/

section

open Set Relation Filter
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {B : Set (S → ℝ)}

noncomputable def donorPrice (N : Network S E) (A D : Finset S) (u M : S → ℝ)
    (n : ℕ) (f : S → ℝ) :=
  (mixedOp (N.route A D) (N.controlledDonor A D)
    (N.routing A D (N.singletonRates A u) (N.rateScale A M)) n).inverse
    (fun i => f i / N.rateScale A M)

theorem physicalGain {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (compact : IsCompact B) (p : ∀ u ∈ B, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ B, ∀ i, i ∉ A → u i ≤ M i) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ B, ∀ f : S → ℝ, (∀ i, 0 ≤ f i) →
      (∀ i ∈ donors A F, f i = 0) → ∀ i ∈ donors A F,
      (∃ a ∈ blockOf (N.route A (donors A F)) i,
        0 < N.toll A (donors A F) (N.singletonRates A u) (N.rateScale A M) n a) →
      H * reachableCost (N.route A (donors A F)) f i ≤ N.donorPrice A (donors A F) u M n f i := by
  classical
  let D := donors A F
  let d := N.rateScale A M
  let R := N.route A D
  let P := fun u => N.routing A D (N.singletonRates A u) d
  have r (u) (t : u ∈ B) := N.physicalRouting A D (p u t) (ub u t)
  obtain ⟨K,δ,k,h,l⟩ := routingBounds compact P R
    (N.routingSmooth A D M).continuous.continuousOn
    (fun u t i j => ((r u t).graph i j).mpr)
  filter_upwards [gainHorizon R K δ (H*d) k h] with n g
  intro u t f fp off i b act
  have dp : 0 < d := zero_lt_one.trans (r u t).large
  have z (j : S) (a : j ∈ blockOf R i) : f j / d = 0 := by
    have m : j ∈ D := by
      by_contra x
      exact x ((routeFixed x (memBlock.mp a).2) ▸ b)
    rw [off j m,zero_div]
  have a := g _ _ (fun j => f j / d) ((r u t).mixed (completionEscape c))
    (l u t).1 (l u t).2 (fun j => div_nonneg (fp j) dp.le) i z act
  have eq : reachableCost R (fun j => f j / d) i = reachableCost R f i / d := by
    unfold reachableCost
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  rw [eq,mul_assoc,mul_div_cancel₀ _ dp.ne'] at a
  exact a

end SpatialBarrier.Network

end

/-! ### PriceLaw -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem driftPair (P : ι → ι → ℝ) (k v : ι → ℝ) (d : ℝ) (i : ι) :
    ∑ j, v j * drift d P k j i = -d * shiftedRow P k v i := by
  unfold drift shiftedRow
  simp_rw [mul_left_comm (v _) d,← Finset.mul_sum]
  simp [mul_sub,Finset.sum_sub_distrib,mul_ite]
  ring

namespace Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M u : S → ℝ}

theorem priceLaw {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (f : S → ℝ) (fp : ∀ i, 0 ≤ f i) :
    (∀ j, 0 ≤ N.donorPrice A (donors A F) u M n f j) ∧
    (∀ i, ∑ j, N.donorPrice A (donors A F) u M n f j *
        N.donorMatrix A (donors A F) (N.singletonRates A u) (N.rateScale A M) n j i = -f i) := by
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  have d := zero_lt_one.trans h.large
  obtain ⟨e,z⟩ := m.solve n (fun i => f i / N.rateScale A M)
    (fun i => div_nonneg (fp i) d.le)
  refine ⟨z,?_⟩
  intro i
  unfold donorMatrix toll donorPrice
  rw [driftPair,e,neg_mul,mul_div_cancel₀ _ d.ne']

end Network
end SpatialBarrier

end

/-! ### TerminalTags -/

section

open Real
namespace SpatialBarrier.Network

variable {S : Type*} [DecidableEq S] {A : Finset S} {F : Finset (Finset A)}

noncomputable def tag (A : Finset S) (F : Finset (Finset A)) (i : S) (g : F) : ℝ := by
  classical
  exact if ∃ j ∈ g.val, Subtype.val j = i then 1 else 0

theorem tagOff (i : S) (h : i ∈ donors A F) (g : F) : tag A F i g = 0 := by
  classical
  exact ite_eq_right (by
    rintro ⟨j,b,e⟩
    exact (Finset.mem_filter.mp h).2 g j b e)

theorem tagOne {E : A → Finset A → Prop} (f : terminalFamily E F)
    (a : A) (g : F) (b : a ∈ g.val) (k : F) :
    tag A F a.val k = if k = g then 1 else 0 := by
  classical
  by_cases e : k = g
  · subst k
    rw [ite_eq_left rfl]
    exact ite_eq_left ⟨a,b,rfl⟩
  rw [ite_eq_right e]
  unfold tag
  apply ite_eq_right
  rintro ⟨j,m,t⟩
  have w : j = a := Subtype.ext t
  exact f.2 _ g.property _ k.property (fun y => e (Subtype.ext y.symm)) a b (w ▸ m)

theorem tagPrice {E : A → Finset A → Prop} (f : terminalFamily E F)
    (u : S → ℝ) (X : F → ℝ) {v : ℝ} (p : 0 < v)
    (up : ∀ k, 0 ≤ X k) (b : ∀ k : F, ∀ j ∈ k.val, u j.val ≤ X k)
    (i : S) (m : i ∉ donors A F) :
    missingPart A u i ≤ exp (∑ g, tag A F i g * log (X g + v)) := by
  classical
  by_cases a : i ∈ A
  · have w : ∃ g : F, ∃ j ∈ g.val, Subtype.val j = i := by
      by_contra! z
      exact m (Finset.mem_filter.mpr ⟨a,z⟩)
    obtain ⟨g,j,h,rfl⟩ := w
    simp only [missingPart,ite_eq_left a,tagOne f j g h,ite_mul,zero_mul,one_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,exp_log (add_pos_of_nonneg_of_pos (up g) p)]
    exact (b g j h).trans (le_add_of_nonneg_right p.le)
  have z (g : F) : tag A F i g = 0 := by
    unfold tag
    apply ite_eq_right
    rintro ⟨j,_,rfl⟩
    exact a j.property
  simp [missingPart,a,z]

end SpatialBarrier.Network

end

/-! ### FaceActivity -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M L q : S → ℝ} {i j : S}

noncomputable def faceYield (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) :=
  yields (donors A F)
    (N.donorMatrix A (donors A F) (N.singletonRates A u) (N.rateScale A M) n)
    (N.donorInverse A (donors A F) (N.singletonRates A u) (N.rateScale A M) n)
    (tag A F)

theorem faceActivity {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (hq : ∀ k, 0 < q k) (lp : ∀ k, k ∉ A → 0 < L k)
    (mp : ∀ k, k ∉ A → 0 < M k) (hi : i ∈ A) (hj : j ∈ donors A F)
    (path : ReflTransGen (N.Transfer A) i j) :
    ∃ ε H : ℝ, 0 < ε ∧ 0 ≤ H ∧ ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ) (v T : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ ε) → 0 < v → (∀ k, 0 ≤ X k) →
      (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) →
      0 < Correction.score X (N.faceYield A F u M n j) T v →
      u i ≤ H*(exp (-T)*v+N.dissipation u q) := by
  obtain ⟨ε,H,p,t,g⟩ := networkActivity (G := ↥F) hq lp mp hi (Finset.mem_filter.mp hj).1 path
  refine ⟨ε,H,p,t,?_⟩
  intro u n X v T up lo ub sm vp xp b act
  obtain ⟨f,_,inv⟩ := physicalInverse c (fun a _ => up a) ub n
  exact g u _ _ _ _ X v T up lo ub sm vp hj f (fun k hk a _ => inv k hk a)
    tagOff (tagPrice fam u X vp xp b) act

end SpatialBarrier.Network

end

/-! ### OfferMinimum -/

section

namespace SpatialBarrier

variable {S E : Type*} [Fintype S] [Fintype E]

/-- Terminal cost plus the cost of every donor child, with multiplicity. -/
noncomputable def offer (t : S → E → ℝ) (Y : S → E → S → ℝ)
    (v : S → ℝ) (i : S) (e : E) := t i e + ∑ j, Y i e j * v j

/-- On the unshifted set the prices are exact averages. On the
remaining labels a direct lower bound is available. -/
theorem offerMinimum (t : S → E → ℝ) (Y : S → E → S → ℝ) (p : S → E → ℝ)
    (V m L : S → ℝ) (U : Set S)
    (prob : ∀ i e, 0 ≤ p i e) (yp : ∀ i e j, 0 ≤ Y i e j)
    (mass : ∀ i ∈ U, ∑ e, p i e = 1)
    (low : ∀ i ∈ U, ∀ e, 0 < p i e → m i ≤ offer t Y m i e)
    (exactV : ∀ i ∈ U, V i = ∑ e, p i e * offer t Y V i e)
    (outside : ∀ i ∉ U, m i ≤ V i)
    (lp : ∀ i, 0 < L i) (dec : ∀ i ∈ U, (∑ e, p i e * ∑ j, Y i e j * L j) < L i) :
    ∀ i, m i ≤ V i := by
  intro i
  by_contra! lt
  obtain ⟨r,_,minR⟩ := Finset.exists_min_image Finset.univ (fun j => (V j-m j)/L j)
    ⟨i,Finset.mem_univ i⟩
  let a := (V r-m r)/L r
  have an : a < 0 := (minR i (Finset.mem_univ i)).trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr lt) (lp i))
  have eq : a*L r = V r-m r := div_mul_cancel₀ _ (lp r).ne'
  have le (j : S) : a*L j ≤ V j - m j := (le_div_iff₀ (lp j)).mp (minR j (Finset.mem_univ j))
  have hr : r ∈ U := by
    by_contra h
    linarith only [eq,mul_neg_of_neg_of_pos an (lp r),outside r h]
  have step (e : E) (_ : e ∈ Finset.univ) :
      p r e * (m r + a * ∑ j, Y r e j * L j) ≤ p r e * offer t Y V r e := by
    rcases (prob r e).eq_or_lt with zero|pos
    · rw [← zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ pos.le
    have diff : a * (∑ j, Y r e j * L j) ≤ offer t Y V r e - offer t Y m r e := by
      unfold offer
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le j) (yp r e j)
    linarith only [low r hr e pos,diff]
  have h := Finset.sum_le_sum step
  simp_rw [mul_add, mul_left_comm (p r _) a, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum] at h
  rw [mass r hr,one_mul,← exactV r hr] at h
  linarith only [h,eq,mul_lt_mul_of_neg_left (dec r hr) an]

theorem offerSurplus (t : S → E → ℝ) (Y : S → E → S → ℝ) (p : S → E → ℝ)
    (V m : S → ℝ) (i : S) (e : E)
    (prob : ∀ a, 0 ≤ p i a) (yp : ∀ a j, 0 ≤ Y i a j)
    (mass : ∑ a, p i a = 1) (low : ∀ a, 0 < p i a → m i ≤ offer t Y m i a)
    (exactV : V i = ∑ a, p i a * offer t Y V i a) (vm : ∀ j, m j ≤ V j) :
    p i e * (offer t Y V i e - m i) ≤ V i - m i := by
  have nn (a : E) (_ : a ∈ Finset.univ) : 0 ≤ p i a * (offer t Y V i a - m i) := by
    rcases (prob a).eq_or_lt with zero|pos
    · rw [← zero,zero_mul]
    exact mul_nonneg pos.le (sub_nonneg.mpr ((low a pos).trans
      (add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (vm j) (yp a j)))))
  have h := Finset.single_le_sum nn (Finset.mem_univ e)
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul,← exactV] at h
  simpa only [mul_sub] using! h

end SpatialBarrier

end

/-! ### PrescribedShare -/

section

namespace SpatialBarrier

variable {S E : Type*} [Fintype S] [Fintype E]

/-- A prescribed path with minimal side branches and at most one open leaf.
The designated child may be the same label as a previous vertex. -/
inductive Prescribed (t : S → E → ℝ) (Y : S → E → S → ℝ) (p : S → E → ℝ)
    (V m : S → ℝ) : S → ℕ → ℝ → Prop
  | stop (i) : Prescribed t Y p V m i 0 (V i)
  | finish (i e) (pos : 0 < p i e) : Prescribed t Y p V m i 1 (offer t Y m i e)
  | step {j n v} (i e) (pos : 0 < p i e) (child : 1 ≤ Y i e j)
      (tail : Prescribed t Y p V m j n v) :
      Prescribed t Y p V m i (n+1) (offer t Y m i e + (v - m j))

omit [Fintype E] in
theorem offerChild (t : S → E → ℝ) (Y : S → E → S → ℝ) (V m : S → ℝ)
    (i : S) (e : E) (yp : ∀ j, 0 ≤ Y i e j) (vm : ∀ j, m j ≤ V j) :
    0 ≤ offer t Y V i e - offer t Y m i e ∧
      ∀ j, 1 ≤ Y i e j → V j-m j ≤ offer t Y V i e - offer t Y m i e := by
  have nn (j : S) (_ : j ∈ Finset.univ) := mul_nonneg (yp j) (sub_nonneg.mpr (vm j))
  unfold offer
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact ⟨Finset.sum_nonneg nn,fun j h => (le_mul_of_one_le_left (sub_nonneg.mpr (vm j)) h).trans
    (Finset.single_le_sum nn (Finset.mem_univ j))⟩

theorem prescribedShare (t : S → E → ℝ) (Y : S → E → S → ℝ) (p : S → E → ℝ)
    (V m : S → ℝ) (U : Set S) (α β : ℝ) (D : ℕ)
    (ap : 0 ≤ α) (au : α ≤ 1) (bp : 0 ≤ β) (bu : β ≤ 1)
    (prob : ∀ i e, 0 ≤ p i e) (yp : ∀ i e j, 0 ≤ Y i e j)
    (mass : ∀ i ∈ U, ∑ e, p i e = 1)
    (low : ∀ i ∈ U, ∀ e, 0 < p i e → m i ≤ offer t Y m i e)
    (floor : ∀ i ∈ U, ∀ e, 0 < p i e → α ≤ p i e)
    (exactV : ∀ i ∈ U, V i = ∑ e, p i e * offer t Y V i e) (vm : ∀ j, m j ≤ V j)
    (shift : ∀ i ∉ U, ∀ d ≤ D, ∀ v, Prescribed t Y p V m i d v →
      β * (v - m i) ≤ V i - m i)
    {i : S} {d : ℕ} {v : ℝ} (path : Prescribed t Y p V m i d v) (len : d ≤ D) :
    m i + β * α^D * (v-m i) ≤ V i := by
  have weak (i : S) (a x : ℝ) (al : 0 ≤ a) (ah : a ≤ 1)
      (h : x ≤ V i - m i) : a*x ≤ V i - m i :=
    (mul_le_mul_of_nonneg_left h al).trans (mul_le_of_le_one_left (sub_nonneg.mpr (vm i)) ah)
  have branch (j : S) (hj : j ∈ U) (e : E) (pe : 0 < p j e) :
      α * (offer t Y V j e - m j) ≤ V j - m j := by
    have h := offerSurplus t Y p V m j e (prob j) (yp j) (mass j hj) (low j hj) (exactV j hj) vm
    exact (mul_le_mul_of_nonneg_right (floor j hj e pe) (by
      linarith only [low j hj e pe,(offerChild t Y V m j e (yp j e) vm).1])).trans h
  have h : β * α^d * (v-m i) ≤ V i-m i := by
    induction path with
    | stop j =>
      rw [pow_zero,mul_one]
      exact weak j β _ bp bu le_rfl
    | finish j e pe =>
      by_cases hj : j ∈ U
      · have k := branch j hj e pe
        have le := (offerChild t Y V m j e (yp j e) vm).1
        rw [pow_one,mul_assoc]
        exact weak j β _ bp bu ((mul_le_mul_of_nonneg_left (by linarith only [le] :
          offer t Y m j e - m j ≤ offer t Y V j e - m j) ap).trans k)
      rw [pow_one,mul_comm β,mul_assoc]
      exact weak j α _ ap au (shift j hj 1 len _ (.finish _ _ pe))
    | @step j n x r e pe child tail ih =>
      by_cases hr : r ∈ U
      · have l := low r hr e pe
        have k := (offerChild t Y V m r e (yp r e) vm).2 j child
        have a := mul_le_of_le_one_left (sub_nonneg.mpr l)
          ((mul_le_of_le_one_left (pow_nonneg ap n) bu).trans (pow_le_one₀ ap au))
        have b := ih (Nat.le_of_succ_le len)
        have c : β * α^n * (offer t Y m r e + (x-m j)-m r) ≤ offer t Y V r e - m r := by
          linarith only [a,b,k]
        convert! (mul_le_mul_of_nonneg_left c ap).trans (branch r hr e pe) using 1
        rw [pow_succ]
        ring
      rw [mul_comm β,mul_assoc]
      exact weak r _ _ (pow_nonneg ap _) (pow_le_one₀ ap au)
        (shift r hr _ len _ (.step _ _ pe child tail))
  have g := weak i _ _ (pow_nonneg ap (D-d)) (pow_le_one₀ ap au) h
  rw [show α^D = α^(D-d)*α^d by rw [← pow_add,Nat.sub_add_cancel len]]
  linarith only [g]

end SpatialBarrier

end

/-! ### UniformPrescription -/

section

namespace SpatialBarrier

variable {S E : Type*} [Fintype S] [Fintype E]
    {t : S → E → ℝ} {Y : S → E → S → ℝ} {p : S → E → ℝ} {V m : S → ℝ}

omit [Fintype E] in
theorem prescriptionUpper (P : S → ℝ) (A C : ℝ) (an : 0 ≤ A) (cn : 0 ≤ C)
    (pn : ∀ i, 0 ≤ P i) (mn : ∀ i, 0 ≤ m i)
    (openBound : ∀ i, V i ≤ C*P i)
    (closedBound : ∀ i e, 0 < p i e → offer t Y m i e ≤ A*P i)
    (nested : ∀ i e j, 0 < p i e → 1 ≤ Y i e j → P j ≤ P i)
    {i : S} {d : ℕ} {v : ℝ} (path : Prescribed t Y p V m i d v) :
    v ≤ ((d:ℝ)*A+C)*P i := by
  induction path with
  | stop i => simpa using! openBound i
  | finish i e h =>
    simp only [Nat.cast_one,one_mul]
    exact (closedBound i e h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right cn) (pn i))
  | @step j n x i e h child _ ih =>
    have b := ih.trans (mul_le_mul_of_nonneg_left (nested i e j h child)
      (by positivity : 0 ≤ (n:ℝ)*A+C))
    rw [Nat.cast_succ]
    linarith only [closedBound i e h,b,mn j]

noncomputable def priceShare (A C α : ℝ) (D : ℕ) :=
  (1 / (2 * ((D:ℝ)*A+C+1))) * α^D

theorem priceSharePos {A C α : ℝ} (an : 0 ≤ A) (cn : 0 ≤ C) (ap : 0 < α) (D : ℕ) :
    0 < priceShare A C α D := by unfold priceShare; positivity

/-- The same share works for all prices and all paths up to length D
when A,C and the probability floor are uniform. -/
theorem uniformPrescription (P L : S → ℝ) (A C α : ℝ) (D : ℕ) (U : Set S)
    (an : 0 ≤ A) (cn : 0 ≤ C) (ap : 0 < α) (au : α ≤ 1)
    (pn : ∀ i, 0 ≤ P i) (mn : ∀ i, 0 ≤ m i)
    (openBound : ∀ i, V i ≤ C*P i)
    (closedBound : ∀ i e, 0 < p i e → offer t Y m i e ≤ A*P i)
    (nested : ∀ i e j, 0 < p i e → 1 ≤ Y i e j → P j ≤ P i)
    (prob : ∀ i e, 0 ≤ p i e) (yp : ∀ i e j, 0 ≤ Y i e j)
    (mass : ∀ i ∈ U, ∑ e, p i e = 1)
    (low : ∀ i ∈ U, ∀ e, 0 < p i e → m i ≤ offer t Y m i e)
    (floor : ∀ i ∈ U, ∀ e, 0 < p i e → α ≤ p i e)
    (exactV : ∀ i ∈ U, V i = ∑ e, p i e * offer t Y V i e)
    (lp : ∀ i, 0 < L i) (dec : ∀ i ∈ U, (∑ e, p i e * ∑ j, Y i e j * L j) < L i)
    (amp : ∀ i ∉ U, m i + P i ≤ V i) :
    (∀ i, m i ≤ V i) ∧ ∀ i d v, Prescribed t Y p V m i d v → d ≤ D →
      m i + priceShare A C α D * (v - m i) ≤ V i := by
  have vm := offerMinimum t Y p V m L U prob yp mass low exactV
    (fun i h => (le_add_of_nonneg_right (pn i)).trans (amp i h)) lp dec
  let B := (D:ℝ)*A+C+1
  have one : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have den : 0 < 2*B := by linarith
  have beta : 1/(2*B) ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  refine ⟨vm,fun i d v path len => prescribedShare t Y p V m U α (1/(2*B)) D
    ap.le au (by positivity) beta prob yp mass low floor exactV vm ?_ path len⟩
  intro j hj n hn y hy
  have up := prescriptionUpper P A C an cn pn mn openBound closedBound nested hy
  have l : (n:ℝ)*A+C ≤ 2*B := by
    have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n:ℝ) ≤ D) an
    unfold B at *
    linarith
  have u := up.trans (mul_le_mul_of_nonneg_right l (pn j))
  have k := mul_le_mul_of_nonneg_left (show P j ≤ V j-m j by linarith only [amp j hj]) den.le
  rw [div_mul_eq_mul_div,div_le_iff₀ den]
  linarith only [u,k,mn j]

end SpatialBarrier

end

/-! ### OfferRates -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] [Fintype E] {N : Network S E} {A D : Finset S}
    {r : S → E → ℝ} {d : ℝ}

noncomputable def chance (D : Finset S) (r : S → E → ℝ) (d : ℝ) (i : S) : Option E → ℝ
  | none => if i ∈ D then 1 - (∑ e, r i e) / d else 1
  | some e => if i ∈ D then r i e / d else 0

noncomputable def offspring (N : Network S E) (A D : Finset S) (i : S) : Option E → S → ℝ
  | none => fun j => if i ∈ D ∧ j = i then 1 else 0
  | some e => fun j => (projection A (N.dst e) j : ℝ)

noncomputable def payment (E : Type*) (D : Finset S) (f : S → ℝ) (i : S) : Option E → ℝ
  | none => if i ∈ D then 0 else f i
  | some _ => 0

def available (N : Network S E) (A D : Finset S) (i : S) : Option E → Prop
  | none => True
  | some e => i ∈ D ∧ projection A (N.src e) = unitCount i

theorem chanceMass (D : Finset S) (r : S → E → ℝ) (d : ℝ) (i : S) :
    ∑ e, chance D r d i e = 1 := by
  rw [Fintype.sum_option]
  by_cases b : i ∈ D <;> simp [chance,b,← Finset.sum_div]

theorem Routed.chanceLaw (h : N.Routed A D r d) (i : S) (e : Option E) :
    0 ≤ chance D r d i e ∧ (0 < chance D r d i e ↔ N.available A D i e) := by
  have dp := zero_lt_one.trans h.large
  cases e with
  | none =>
    have a : 0 < chance D r d i none := by
      by_cases b : i ∈ D
      · rw [chance,ite_eq_left b]
        exact sub_pos.mpr ((div_lt_one dp).mpr (h.bound i b))
      simp [chance,b]
    exact ⟨a.le,iff_of_true a trivial⟩
  | some e =>
    by_cases b : i ∈ D
    · rw [chance,ite_eq_left b,available,lt_div_iff₀ dp,zero_mul,h.support i b e]
      exact ⟨div_nonneg (h.pos i b e) dp.le, (and_iff_right b).symm⟩
    simp [chance,available,b]

omit [Fintype E] in
theorem offspringNonneg (N : Network S E) (A D : Finset S) (i : S) (e : Option E) (j : S) :
    0 ≤ N.offspring A D i e j := by
  cases e with
  | none => simp only [offspring]; split <;> norm_num
  | some e => exact Nat.cast_nonneg _

end SpatialBarrier.Network

end

/-! ### OfferAverage -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] [Fintype S] [Fintype E] (N : Network S E)

theorem offerAverage (A D : Finset S) (r : S → E → ℝ) (d : ℝ) (f v : S → ℝ)
    {i : S} (b : i ∈ D) :
    ∑ e, chance D r d i e * offer (payment E D f) (N.offspring A D) v i e =
      v i + (∑ j, v j * N.arrowColumn A i (r i) j) / d := by
  rw [Fintype.sum_option,columnCharge]
  simp only [offer,payment,offspring,chance,b,true_and,zero_add,ite_mul,zero_mul,
    one_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,charge]
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring

theorem offerStop (A D : Finset S) (r : S → E → ℝ) (d : ℝ) (f v : S → ℝ)
    {i : S} (b : i ∉ D) :
    ∑ e, chance D r d i e * offer (payment E D f) (N.offspring A D) v i e = f i := by
  rw [Fintype.sum_option]
  simp [offer,payment,chance,offspring,b]

theorem offerPart (A D : Finset S) (r : S → E → ℝ) (d : ℝ) (v : S → ℝ) (i : S) :
    ∑ e, chance D r d i e * (∑ j, N.offspring A D i e j * v j) =
      ∑ e, chance D r d i e * offer (payment E D (fun _ => 0)) (N.offspring A D) v i e := by
  refine Finset.sum_congr rfl fun e _ => ?_
  cases e <;> simp [offer,payment]

end SpatialBarrier.Network

end

/-! ### OfferIdentity -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {r : S → E → ℝ} {d : ℝ} {n : ℕ}

theorem Routed.paddedOff (h : N.Routed A D r d) (n : ℕ) {i : S} (x : i ∉ D)
    (j : S) : N.donorMatrix A D r d n j i = if j = i then -1 else 0 := by
  have t : ¬ N.controlledDonor A D i := fun b => x b.1
  have z : N.toll A D r d n i = 0 := by simp [toll,mixedShift,t]
  have dp := (zero_lt_one.trans h.large).ne'
  unfold donorMatrix drift
  rw [z]
  by_cases e : j = i
  · simp only [routing,padded,ite_eq_right x,ite_eq_left e,add_zero,add_sub_cancel_left]
    rw [mul_div_cancel₀ _ dp]
  simp [routing,padded,x,e]

theorem Routed.offerIdentity (h : N.Routed A D r d)
    (f v : S → ℝ) (eq : ∀ i, ∑ j, v j * N.donorMatrix A D r d n j i = -f i)
    (i : S) (z : N.toll A D r d n i = 0) :
    ∑ e, chance D r d i e * offer (payment E D f) (N.offspring A D) v i e =
      v i - if i ∈ D then f i / d else 0 := by
  have a := eq i
  by_cases b : i ∈ D
  · rw [N.offerAverage A D r d f v b,ite_eq_left b]
    simp only [h.column n b,z,mul_zero,ite_self,sub_zero] at a
    rw [a,neg_div,sub_eq_add_neg]
  rw [N.offerStop A D r d f v b,ite_eq_right b,sub_zero]
  simpa [h.paddedOff n b,mul_ite] using! a.symm

theorem Routed.length (h : N.Routed A D r d)
    (v : S → ℝ) (eq : ∀ i, ∑ j, v j * N.donorMatrix A D r d n j i = -(1:ℝ))
    (i : S) (z : N.toll A D r d n i = 0) :
    ∑ e, chance D r d i e * ∑ j, N.offspring A D i e j * v j < v i := by
  have a := h.offerIdentity (fun _ => 1) v eq i z
  rw [N.offerPart]
  by_cases b : i ∈ D
  · rw [N.offerAverage A D r d _ v b]
    rw [N.offerAverage A D r d _ v b,ite_eq_left b] at a
    exact a.trans_lt (sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans h.large)))
  rw [N.offerStop A D r d _ v b]
  rw [N.offerStop A D r d _ v b,ite_eq_right b,sub_zero] at a
  exact zero_lt_one.trans_eq a

end SpatialBarrier.Network

end

/-! ### PhysicalYield -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem physicalYield {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (i : S) (hi : i ∈ donors A F) :
    N.faceYield A F u M n i k = N.donorPrice A (donors A F) u M n
      (fun j => tag A F j k) i := by
  classical
  let D := donors A F
  let r := N.singletonRates A u
  let d := N.rateScale A M
  let P := N.routing A D r d
  let B := N.donorMatrix A D r d n
  let Q := N.donorInverse A D r d n
  let b := fun j => tag A F j k
  have h := N.physicalRouting A D p ub
  have m := h.mixed (completionEscape c)
  have inv (l) (hl : l ∈ D) (j) (_ : j ∈ D) :
      ∑ x ∈ D, Q l x * B x j = if l = j then -1 else 0 := h.principal m n l hl j
  have eq : padded D B = B := by
    funext j a
    by_cases t : a ∈ D
    · exact ite_eq_left t
    rw [padded,ite_eq_right t]
    exact (h.paddedOff n t j).symm
  let v := response (lifted D B Q) b
  have y : shiftedRow P (N.toll A D r d n) v = fun j => b j / d := by
    funext j
    have t := solveRow (paddedInverse inv) b j
    rw [eq] at t
    change ∑ l, v l * drift d P (N.toll A D r d n) l j = -b j at t
    rw [driftPair,neg_mul,neg_inj] at t
    exact (eq_div_iff (zero_lt_one.trans h.large).ne').mpr ((mul_comm _ d).trans t)
  have ve : v = N.donorPrice A D u M n b :=
    (m.bijective n).1 (y.trans ((m.invertible n).self_apply_inverse _).symm)
  exact (terminalResponse (A := B) (Q := Q) (tag A F) tagOff hi k).symm.trans (congrFun ve i)

end SpatialBarrier.Network

end

/-! ### PriceUpper -/

section

open Set Relation
namespace SpatialBarrier

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem rowExpansion (d : ℝ) (R : ι → ι → Prop) (C : ι → Prop)
    (P : ι → ι → ℝ) (n : ℕ) (p : ι → ℝ) (i : ι) :
    (mixedOp R C P n).inverse (fun j => p j / d) i =
      ∑ j, p j * resolventRow d R C n P j i := by
  have eq : (fun j => p j / d) =
      ∑ j, (p j / d) • (fun k => if j = k then (1 : ℝ) else 0) := by
    funext k
    simp [Finset.sum_apply,mul_ite]
  rw [eq,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,resolventRow,div_mul_eq_mul_div,mul_div_assoc]

theorem rowUpper {P : ι → ι → ℝ} {R : ι → ι → Prop} {C : ι → Prop}
    (h : MixedBlocks R C P) (d : ℝ) (n : ℕ) (p : ι → ℝ) (pp : ∀ j, 0 ≤ p j)
    (K : ℝ) (up : ‖resolventRow d R C n P‖ ≤ K) (i : ι) :
    (mixedOp R C P n).inverse (fun j => p j / d) i ≤ K * reachableCost R p i := by
  classical
  rw [rowExpansion,reachableCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases r : ReflTransGen R i j
  · rw [ite_eq_left r,mul_comm K]
    refine mul_le_mul_of_nonneg_left ?_ (pp j)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm (resolventRow d R C n P j) i).trans ((norm_le_pi_norm (resolventRow d R C n P) j).trans up)))
  have t := h.off n (fun k => if j = k then 1 else 0)
    (fun k => by split <;> norm_num) i (fun k e => ite_eq_right (fun y : j = k => r (y.symm ▸ e)))
  rw [ite_eq_right r,resolventRow,t,zero_div,mul_zero,mul_zero]

namespace Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {B : Set (S → ℝ)}

theorem priceUpper {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (compact : IsCompact B) (p : ∀ u ∈ B, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ B, ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ B, ∀ f : S → ℝ, (∀ i, 0 ≤ f i) → ∀ i,
      N.donorPrice A (donors A F) u M n f i ≤ K * reachableCost (N.route A (donors A F)) f i := by
  let D := donors A F
  have t : ContinuousOn (fun u => N.donorInverse A D (N.singletonRates A u)
      (N.rateScale A M) n) B := fun u b =>
    (physicalInverse c (p u b) (ub u b) n).2.1.continuousAt.continuousWithinAt
  obtain ⟨K,h⟩ := compact.exists_bound_of_continuousOn t
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro u b f fp i
  have z := (N.physicalRouting A D (p u b) (ub u b)).mixed (completionEscape c)
  exact rowUpper z (N.rateScale A M) n f fp _ ((h u b).trans (le_abs_self K)) i

end Network
end SpatialBarrier

end

/-! ### YieldBill -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

noncomputable def terminalBill (A : Finset S) (F : Finset (Finset A)) (p : F → ℝ) (i : S) :=
  ∑ k, tag A F i k * p k

omit [Fintype S] in
theorem billLaw (p : F → ℝ) (pp : ∀ k, 0 ≤ p k) :
    (∀ i, 0 ≤ terminalBill A F p i) ∧ (∀ i ∈ donors A F, terminalBill A F p i = 0) := by
  constructor
  · intro i
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (pp k)
    unfold tag
    split <;> norm_num
  intro i b
  simp [terminalBill,tagOff i b]

theorem yieldBill {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (f : F → ℝ) (i : S) (hi : i ∈ donors A F) :
    N.donorPrice A (donors A F) u M n (terminalBill A F f) i =
      ∑ k, N.faceYield A F u M n i k * f k := by
  simp_rw [physicalYield c p ub n _ i hi,donorPrice,rowExpansion,terminalBill,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

end SpatialBarrier.Network

end

/-! ### SignedPrice -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem signedPrice {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (f : S → ℝ) (i : S) :
    ∑ j, N.donorPrice A (donors A F) u M n f j *
        N.donorMatrix A (donors A F) (N.singletonRates A u) (N.rateScale A M) n j i = -f i := by
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  unfold donorPrice donorMatrix toll
  rw [driftPair]
  have t := congrFun ((m.invertible n).self_apply_inverse
    (fun j => f j / N.rateScale A M)) i
  change shiftedRow (N.routing A (donors A F) (N.singletonRates A u) (N.rateScale A M))
    (N.toll A (donors A F) (N.singletonRates A u) (N.rateScale A M) n)
    (N.donorPrice A (donors A F) u M n f) i = f i / N.rateScale A M at t
  unfold toll donorPrice at t
  rw [t,neg_mul,mul_div_cancel₀ _ (zero_lt_one.trans h.large).ne']

theorem pricedLeaf {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (f : S → ℝ) (i : S) (b : i ∉ donors A F) :
    N.donorPrice A (donors A F) u M n f i = f i := by
  have h := N.physicalRouting A (donors A F) p ub
  simpa [h.paddedOff n b,mul_ite] using! signedPrice c p ub n f i

theorem pricedBranch {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (f : S → ℝ) (i : S) (b : i ∈ donors A F) (z : ¬ N.Marked A i) :
    (∑ e, N.singletonRates A u i e * (charge (projection A (N.dst e))
      (N.donorPrice A (donors A F) u M n f) - N.donorPrice A (donors A F) u M n f i)) =
        -f i := by
  have h := N.physicalRouting A (donors A F) p ub
  have t := signedPrice c p ub n f i
  have off : ¬ N.controlledDonor A (donors A F) i := fun a => z a.2
  have w : N.toll A (donors A F) (N.singletonRates A u) (N.rateScale A M) n i = 0 := by
    simp [toll,mixedShift,off]
  simp only [h.column n b,w,mul_zero,ite_self,sub_zero,columnCharge] at t
  exact t

end SpatialBarrier.Network

end

/-! ### TraceHighChange -/

section

namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X]
    {N : Network S E} {A : Finset S} {u M : S → ℝ} {r : S → ℕ}

noncomputable def linkPoint (f : X ≃ ↥(N.linkage A r)) (i : X) := (f i).val

theorem linkChange (f : X ≃ ↥(N.linkage A r))
    (u : S → ℝ) (H : (S → ℕ) → ℝ) (i : X) :
    rateChange (N.linkRates A (linkPoint f) u) (H ∘ linkPoint f) i =
      ∑ e, if projection A (N.src e) = linkPoint f i then
        N.flux (residentPart A u) e * (H (projection A (N.dst e)) - H (linkPoint f i)) else 0 := by
  classical
  simp only [rateChange,linkRates,Finset.sum_mul,Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : projection A (N.src e) = linkPoint f i
  · have a : projection A (N.dst e) ∈ N.linkage A r :=
      memLinkage.mpr ((memLinkage.mp (f i).property).tail ⟨e,h,rfl⟩)
    let j := f.symm ⟨_,a⟩
    have b : linkPoint f j = projection A (N.dst e) := congrArg Subtype.val (f.apply_symm_apply _)
    rw [Finset.sum_eq_single j]
    · simp [h,b]
    · intro y _ ne
      have d : projection A (N.dst e) ≠ linkPoint f y :=
        fun z => ne (f.injective (Subtype.ext (z.symm.trans b.symm)))
      simp [d]
    simp
  simp [h]

theorem linkHarmonic {F : Finset (Finset A)} {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (g : F → ℝ) (f : X ≃ ↥(N.linkage A r)) (i : X)
    (a : S) (b : a ∈ donors A F) (z : ¬ N.Marked A a) (s : linkPoint f i = unitCount a) :
    rateChange (N.linkRates A (linkPoint f) u)
      ((fun x => charge x (N.donorPrice A (donors A F) u M n (terminalBill A F g))) ∘
        linkPoint f) i = 0 := by
  classical
  have h := pricedBranch c p ub n (terminalBill A F g) a b z
  have e : terminalBill A F g a = 0 := by simp [terminalBill,tagOff a b]
  have t (V : S → ℝ) : charge (unitCount a) V = V a := by
    simp [charge,unitCount,Pi.single_apply,ite_mul]
  rw [e,neg_zero] at h
  rw [linkChange,s]
  simpa only [singletonRates,ite_mul,zero_mul,t] using! h

end SpatialBarrier.Network

end

/-! ### TraceHighArrows -/

section

namespace SpatialBarrier.Network

variable {S E V I : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype V] [Fintype I]
    {N : Network S E} {A : Finset S} {r : S → ℕ}

noncomputable def linkHigh (N : Network S E) (A : Finset S) (r : S → ℕ) : Finset E := by
  classical
  exact Finset.univ.filter fun e =>
    projection A (N.src e) ∈ N.linkage A r ∧ 2 ≤ ∑ i ∈ A, N.src e i

omit [Fintype S] in
theorem projectedDegree (A : Finset S) (a : S → ℕ) :
    ∑ i ∈ A, projection A a i = ∑ i ∈ A, a i :=
  Finset.sum_congr rfl fun _ b => ite_eq_left b

theorem linkFlux (f : V ⊕ I ≃ ↥(N.linkage A r))
    (high : ∀ j, 2 ≤ ∑ i ∈ A, linkPoint f (.inl j) i)
    (low : ∀ j, ¬ 2 ≤ ∑ i ∈ A, linkPoint f (.inr j) i)
    (u : S → ℝ) (H : (S → ℕ) → ℝ) :
    (∑ j, monomial (missingPart A u) (linkPoint f (.inl j)) *
        rateChange (N.linkRates A (linkPoint f) u) (H ∘ linkPoint f) (.inl j)) =
      ∑ e ∈ N.linkHigh A r, N.flux u e *
        (H (projection A (N.dst e)) - H (projection A (N.src e))) := by
  classical
  simp_rw [linkChange,Finset.mul_sum]
  rw [Finset.sum_comm,linkHigh,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · rename_i h
    obtain ⟨j,p⟩ := f.surjective ⟨_,h.1⟩
    have t : linkPoint f j = projection A (N.src e) := congrArg Subtype.val p
    cases j with
    | inr j => exact (low j (by rw [t,projectedDegree];exact h.2)).elim
    | inl j =>
      rw [Finset.sum_eq_single j]
      · rw [t,ite_eq_left rfl,projectMass]
        simp only [flux]
        rw [← splitMass A u (N.src e)]
        ring
      · intro k _ nk
        have z : projection A (N.src e) ≠ linkPoint f (.inl k) := by
          intro eq
          exact nk (Sum.inl.inj (f.injective (Subtype.ext (eq.symm.trans t.symm))))
        rw [ite_eq_right z,mul_zero]
      simp
  · rename_i h
    refine Finset.sum_eq_zero fun j _ => ?_
    have ne : projection A (N.src e) ≠ linkPoint f (.inl j) := by
      intro eq
      refine h ⟨eq.symm ▸ (f (.inl j)).property,?_⟩
      rw [← projectedDegree A,eq]
      exact high j
    rw [ite_eq_right ne,mul_zero]

end SpatialBarrier.Network

end

/-! ### TraceHighLow -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] {N : Network S E} {A : Finset S} {i j : S}
    {r a : S → ℕ}

theorem lowUnit (support : ∀ k, k ∉ A → a k = 0) (small : ¬ 2 ≤ ∑ k ∈ A, a k)
    (hit : 0 < a j) : a = unitCount j := by
  have m : j ∈ A := by
    by_contra out
    exact hit.ne' (support j out)
  have w (k) : unitCount j k ≤ a k := by
    by_cases b : k = j
    · subst k
      simpa [unitCount] using! hit
    simp [unitCount,b]
  by_contra ne
  have l : ∃ k ∈ A, unitCount j k < a k := by
    by_contra! z
    apply ne
    funext k
    by_cases b : k ∈ A
    · exact le_antisymm (z k b) (w k)
    exact le_antisymm (by rw [support k b];exact Nat.zero_le _) (w k)
  have t := Finset.sum_lt_sum (fun k (_ : k ∈ A) => w k) l
  have e : ∑ k ∈ A, unitCount j k = 1 := by simp [unitCount,Pi.single_apply,m]
  rw [e] at t
  exact small t

theorem transferInside (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (m : j ∈ A) (a : N.Transfer A i j) : i ∈ A ∧ (i = j ∨ ∃ e,
      projection A (N.src e) = unitCount i ∧ 0 < projection A (N.dst e) j) := by
  by_cases z : i = j
  · exact ⟨z.symm ▸ m,.inl z⟩
  obtain ⟨e,c,h,b⟩ := a
  have u : c j + N.src e j = 0 := by simpa [unitCount,Ne.symm z] using! (h j m).symm
  have v : 1 ≤ c j + N.dst e j := by simpa [unitCount] using! b j m
  have w : 0 < N.dst e j := by omega
  obtain ⟨k,r,n⟩ := (cut e).mpr ⟨j,m,w.ne'⟩
  have t : k = i := by
    by_contra ne
    have q : 0 = c k + N.src e k := by simpa [unitCount,ne] using! h k r
    omega
  subst k
  refine ⟨r,.inr ⟨e,?_,by simpa [projection,m] using! w⟩⟩
  funext l
  by_cases s : l = i
  · subst l
    have q : 1 = c i + N.src e i := by simpa [unitCount] using! h i r
    simp only [projection,ite_eq_left r]
    exact (show N.src e i = 1 by omega).trans (by simp [unitCount])
  by_cases y : l ∈ A
  · have q : 0 = c l + N.src e l := by simpa [unitCount,s] using! h l y
    simp only [projection,ite_eq_left y]
    exact (show N.src e l = 0 by omega).trans (by simp [unitCount,s])
  simp [projection,y,unitCount,s]

theorem linked.unmarked (path : N.linked A r (unitCount i))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j) :
    ¬ N.Marked A i := by
  rintro ⟨l,e,j,a,b,d,back,ne⟩
  have lm : l ∈ A := by
    by_contra out
    simpa [projection,unitCount,out] using! congrFun b l
  have reach (k) (t : ReflTransGen (N.Transfer A) i k) :
      k ∈ A → ReflTransGen (N.Transfer A) k l → N.linked A r (unitCount k) := by
    induction t with
    | refl => exact fun _ _ => path
    | @tail x y _ s ih =>
      intro m rel
      obtain ⟨w,rfl|⟨y',src,pos⟩⟩ := transferInside cut m s
      · exact ih w rel
      have z : N.linked A r (projection A (N.dst y')) :=
        (ih w (rel.head s)).tail ⟨y',src,rfl⟩
      by_cases h : 2 ≤ ∑ k ∈ A, projection A (N.dst y') k
      · exact (free _ z h y pos ⟨l,e,j,rel,b,d,back,ne⟩).elim
      rwa [lowUnit (fun k o => by simp [projection,o]) h pos] at z
  have z : N.linked A r (projection A (N.dst e)) := (reach l a lm .refl).tail ⟨e,b,rfl⟩
  have high : 2 ≤ ∑ k ∈ A, projection A (N.dst e) k := by
    by_contra h
    exact ne (lowUnit (fun k o => by simp [projection,o]) h d)
  exact free _ z high j d ⟨l,e,j,back,b,d,back,ne⟩

end SpatialBarrier.Network

end

/-! ### DonorForcing -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

noncomputable def faceInverse (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (j i : donors A F) :=
  N.donorInverse A (donors A F) (N.singletonRates A u) (N.rateScale A M) n j.val i.val

theorem inverseRoute {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (j i : donors A F) (pos : N.faceInverse A F u M n j i ≠ 0) :
    ReflTransGen (N.Transfer A) i.val j.val := by
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  let f := fun a => if j.val = a then (1:ℝ) else 0
  have z (a) : 0 ≤ f a := by unfold f; split <;> norm_num
  apply routeTransfer (D := donors A F)
  by_contra no
  have e := m.off n f z i.val (fun a r => ite_eq_right (fun t : j.val = a => no (t.symm ▸ r)))
  apply pos
  unfold faceInverse donorInverse resolventRow
  unfold f at e
  rw [e,zero_div]

theorem linkOutput {r : S → ℕ} {e : E} (a : e ∈ N.linkHigh A r)
    (i : donors A F) (y : 0 < N.dst e i.val) :
    N.linked A r (unitCount i.val) ∨
      (N.linked A r (projection A (N.dst e)) ∧ 2 ≤ ∑ j ∈ A, projection A (N.dst e) j ∧
        0 < projection A (N.dst e) i.val) := by
  classical
  have b : i.val ∈ A := (Finset.mem_filter.mp i.property).1
  have p : 0 < projection A (N.dst e) i.val := by simpa [projection,b] using! y
  have g : N.linked A r (projection A (N.dst e)) :=
    (memLinkage.mp (Finset.mem_filter.mp a).2.1).tail ⟨e,rfl,rfl⟩
  by_cases t : 2 ≤ ∑ j ∈ A, projection A (N.dst e) j
  · exact Or.inr ⟨g,t,p⟩
  rw [lowUnit (fun j o => by simp [projection,o]) t p] at g
  exact Or.inl g

end SpatialBarrier.Network

end

/-! ### PriceRefund -/

section

open Real
namespace SpatialBarrier.Correction

variable {G : Type*} [Fintype G] {X w p : G → ℝ} {m R L h s T : ℝ}

theorem priceRefund (mp : 0 < m) (mr : m ≤ R) (sp : 0 < s) (su : s ≤ 1)
    (hp : 0 < h) (sh : s*h ≤ R) (lp : 0 < L)
    (xp : ∀ i, 0 ≤ X i) (wp : ∀ i, 0 ≤ w i)
    (bound : ∀ i, -log (L*(X i+h)) ≤ p i)
    (late : (∑ i, w i)*(log L-log s) ≤ T) :
    m * fee X w T m ≤ m * max 0 ((∑ i, w i*p i)+log R) + (∑ i, w i)*R := by
  have rp := mp.trans_le mr
  have rat : 1 ≤ R/m := (one_le_div mp).mpr mr
  have lo (i) : -log (X i+m) ≤ p i + (log L-log s) + R/m := by
    have x := xp i
    have e : L*(X i+h) ≤ L*(X i+m)*(R/m)/s := by
      rw [le_div_iff₀ sp,mul_assoc,mul_assoc L (X i+m)]
      apply mul_le_mul_of_nonneg_left _ lp.le
      rw [add_mul,add_mul,mul_div_cancel₀ _ mp.ne']
      exact add_le_add ((mul_le_of_le_one_right x su).trans (le_mul_of_one_le_right x rat))
        ((mul_comm h s).trans_le sh)
    have b := log_le_log (by positivity) e
    rw [log_div (by positivity) sp.ne',log_mul (by positivity : L*(X i+m) ≠ 0) (by positivity),
      log_mul lp.ne' (by positivity : X i+m ≠ 0)] at b
    linarith only [b,bound i,log_le_sub_one_of_pos (div_pos rp mp)]
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (lo i) (wp i)
  simp only [mul_neg,Finset.sum_neg_distrib,mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at b
  have w0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => wp i
  have z : fee X w T m ≤ max 0 ((∑ i, w i*p i)+log R) + (∑ i, w i)*(R/m) := by
    refine (rampRange _).2.2.trans (max_le ?_ (by positivity))
    unfold score
    linarith only [b,late,log_le_log mp mr,le_max_right 0 ((∑ i, w i*p i)+log R)]
  have a := mul_le_mul_of_nonneg_left z mp.le
  rwa [mul_add,mul_left_comm m (∑ i, w i),mul_div_cancel₀ _ mp.ne'] at a

end SpatialBarrier.Correction

end

/-! ### YieldSupport -/

section

open Relation Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ} {i : S}

def reachesGroup (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (i : S) (k : F) :=
  ∃ a ∈ k.val, ReflTransGen (N.route A (donors A F)) i a.val

theorem yieldSupport {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (hi : i ∈ donors A F) (k : F) :
    0 ≤ N.faceYield A F u M n i k ∧
    (¬ N.reachesGroup A F i k → N.faceYield A F u M n i k = 0) := by
  classical
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  rw [physicalYield c p ub n k i hi]
  let b := fun j => tag A F j k / N.rateScale A M
  have z (j) : 0 ≤ b j := by
    apply div_nonneg _ (zero_lt_one.trans h.large).le
    unfold tag
    split <;> norm_num
  refine ⟨(m.solve n b z).2 i,fun no => m.off n b z i ?_⟩
  intro j r
  have t : tag A F j k = 0 := by
    unfold tag
    apply ite_eq_right
    rintro ⟨a,q,rfl⟩
    exact no ⟨a,q,r⟩
  simp [b,t]

theorem yieldFloor {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    {B : Set (S → ℝ)} (compact : IsCompact B) (p : ∀ u ∈ B, ∀ j, j ∉ A → 0 < u j)
    (ub : ∀ u ∈ B, ∀ j, j ∉ A → u j ≤ M j)
    (mp : ∀ j, j ∉ A → 0 < M j)
    (hi : i ∈ donors A F) {k : F} (t : N.reachesGroup A F i k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ B, ∀ n, δ ≤ N.faceYield A F u M n i k := by
  classical
  obtain ⟨j,b,path⟩ := t
  let T := donors A F
  let d := N.rateScale A M
  let R := N.route A T
  let P := fun v => N.routing A T (N.singletonRates A v) d
  have r (v) (x : v ∈ B) := N.physicalRouting A T (p v x) (ub v x)
  obtain ⟨K,η,q,a,l⟩ := routingBounds compact P R
    (N.routingSmooth A T M).continuous.continuousOn
    (fun u x i j => ((r u x).graph i j).mpr)
  obtain ⟨z,zp,g⟩ := mixedFloor R K η q a i j.val path
  have dp : 0 < d := zero_lt_one.trans (N.physicalRouting A T mp (fun _ _ => le_rfl)).large
  refine ⟨z*(1/d),by positivity,?_⟩
  intro v x n
  rw [physicalYield c (p v x) (ub v x) n k i hi]
  have f (y) : 0 ≤ tag A F y k / d := by
    apply div_nonneg _ dp.le
    unfold tag
    split <;> norm_num
  have u := g _ _ n _ ((r v x).mixed (completionEscape c)) (l v x).1 (l v x).2 f
  have w : tag A F j.val k = 1 := by unfold tag; exact ite_eq_left ⟨j,b,rfl⟩
  rw [w] at u
  exact u

end SpatialBarrier.Network

end

/-! ### PricePositive -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {F : Finset (Finset A)}
    {M u : S → ℝ} {r : S → E → ℝ} {d : ℝ}

theorem pricePositive {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (i : S) : 0 < N.donorPrice A (donors A F) u M n (fun _ => 1) i := by
  let D := donors A F
  have h := N.physicalRouting A D p ub
  have m := h.mixed (completionEscape c)
  obtain ⟨vp,e⟩ := priceLaw c p ub n (fun _ => 1) (fun _ => zero_le_one)
  refine (vp i).lt_of_ne ?_
  intro z
  have t := e i
  unfold donorMatrix at t
  rw [driftPair] at t
  unfold shiftedRow at t
  rw [← z,mul_zero] at t
  have dp := (zero_lt_one.trans h.large).le
  have l := Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg (vp j) (m.pos j i)
  exact (by norm_num : ¬ (0:ℝ) ≤ -1)
    ((mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr dp) (sub_nonpos.mpr l)).trans_eq t)

theorem Routed.active (h : N.Routed A D r d) (n : ℕ) {i : S}
    (w : N.toll A D r d n i ≠ 0) : i ∈ D ∧ 0 < N.toll A D r d n i := by
  classical
  have t : N.controlledDonor A D i := by
    by_contra a
    simp [toll,mixedShift,a] at w
  refine ⟨t.1,lt_of_le_of_ne ?_ (Ne.symm w)⟩
  unfold toll mixedShift
  rw [ite_eq_left t]
  exact shiftNonneg (blockPartNonneg _ h.nonneg) n i

end SpatialBarrier.Network

end

/-! ### YieldBasis -/

section

namespace SpatialBarrier

variable {G : Type*} [Fintype G]

noncomputable def yieldPrice (p : G → ℝ) (v : G → ℕ) := ∑ g, p g * (v g : ℝ)

/-- A price-independent finite subfamily supports every nonnegative
linear minimum, even when the set of yields is infinite. -/
theorem yieldBasis (Y : Set (G → ℕ)) (ne : Y.Nonempty) :
    ∃ B : Finset (G → ℕ), (∀ v ∈ B, v ∈ Y) ∧
      (∀ v ∈ Y, ∃ w ∈ B, w ≤ v) ∧
      ∀ p : G → ℝ, (∀ g, 0 ≤ p g) → ∃ w ∈ B, ∀ v ∈ Y, yieldPrice p w ≤ yieldPrice p v := by
  classical
  let A := {v | Minimal (· ∈ Y) v}
  have ac : IsAntichain (· ≤ ·) A := by
    intro x hx y hy nexy le
    exact nexy (le_antisymm le (hy.2 hx.1 le))
  have fin := WellQuasiOrderedLE.finite_of_isAntichain ac
  have cover (v : G → ℕ) (hv : v ∈ Y) : ∃ w ∈ fin.toFinset, w ≤ v := by
    obtain ⟨w,le,minw⟩ := (Set.isPWO_of_wellQuasiOrderedLE Y).exists_le_minimal hv
    exact ⟨w,fin.mem_toFinset.mpr minw,le⟩
  refine ⟨fin.toFinset,fun _ h => (fin.mem_toFinset.mp h).1,cover,?_⟩
  intro p hp
  obtain ⟨v,hv⟩ := ne
  obtain ⟨w,hw,_⟩ := cover v hv
  obtain ⟨a,ha,low⟩ := Finset.exists_min_image fin.toFinset (yieldPrice p) ⟨w,hw⟩
  refine ⟨a,ha,?_⟩
  intro y hy
  obtain ⟨z,hz,le⟩ := cover y hy
  exact (low z hz).trans (Finset.sum_le_sum (fun g _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le g)) (hp g)))

variable {S E : Type*} [Fintype S]

def combineYield (t : G → ℕ) (m : S → ℕ) (v : S → G → ℕ) (g : G) :=
  t g + ∑ j, m j * v j g

theorem yieldOffer (p : G → ℝ) (t : S → E → G → ℕ) (m : S → E → S → ℕ)
    (v : S → G → ℕ) (i : S) (e : E) :
    yieldPrice p (combineYield (t i e) (m i e) v) =
      offer (fun j a => yieldPrice p (t j a)) (fun j a k => (m j a k : ℝ))
        (fun j => yieldPrice p (v j)) i e := by
  unfold yieldPrice combineYield offer
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem minimumOffers (Y : S → Set (G → ℕ)) (ne : ∀ i, (Y i).Nonempty)
    (t : S → E → G → ℕ) (m : S → E → S → ℕ) (valid : S → E → Prop)
    (closed : ∀ i e, valid i e → ∀ v, (∀ j, v j ∈ Y j) →
      combineYield (t i e) (m i e) v ∈ Y i) :
    ∃ B : S → Finset (G → ℕ), (∀ i v, v ∈ B i → v ∈ Y i) ∧
      ∀ p : G → ℝ, (∀ g, 0 ≤ p g) → ∃ v : S → G → ℕ, (∀ i, v i ∈ B i) ∧
      (∀ i w, w ∈ Y i → yieldPrice p (v i) ≤ yieldPrice p w) ∧
      ∀ i e, valid i e → yieldPrice p (v i) ≤
        offer (fun j a => yieldPrice p (t j a)) (fun j a k => (m j a k : ℝ))
          (fun j => yieldPrice p (v j)) i e := by
  choose B sub _ price using fun i => yieldBasis (Y i) (ne i)
  refine ⟨B,sub,?_⟩
  intro p hp
  choose v mem low using fun i => price i p hp
  refine ⟨v,mem,low,?_⟩
  intro i e h
  rw [← yieldOffer]
  exact low i _ (closed i e h v (fun j => sub j _ (mem j)))

end SpatialBarrier

end

/-! ### FullTree -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A D : Finset S} {F : Finset (Finset A)}

def fullStep (N : Network S E) (A D : Finset S) (i : S) (a : S → ℕ) :=
  i ∈ D ∧ ∃ e, projection A (N.src e) = unitCount i ∧ a = projection A (N.dst e)

def fullTree (N : Network S E) (A D : Finset S) (i : S) : Set (S → ℕ) :=
  {y | Completion (N.fullStep A D) (fun j k => j ∉ D ∧ k = j) i y}

theorem fullLeaf (N : Network S E) (A : Finset S) {i : S} (b : i ∉ D) :
    unitCount i ∈ N.fullTree A D i := Completion.leaf ⟨b,rfl⟩

theorem fullExists {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a)) (i : S) :
    (N.fullTree A (donors A F) i).Nonempty := by
  classical
  let D := donors A F
  let B := Finset.univ.filter fun j => ¬ (N.fullTree A D j).Nonempty
  have sub : B ⊆ D := by
    intro j m
    by_contra x
    exact (Finset.mem_filter.mp m).2 ⟨_,N.fullLeaf A x⟩
  by_contra no
  obtain ⟨j,b,e,s,o⟩ := completionEscape c B
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩⟩ sub
  have q (k : S) : ∃ y, 0 < projection A (N.dst e) k → y ∈ N.fullTree A D k := by
    by_cases h : (N.fullTree A D k).Nonempty
    · obtain ⟨y,m⟩ := h
      exact ⟨y,fun _ => m⟩
    exact ⟨0,fun p => (p.ne' (o k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).elim⟩
  choose v hv using q
  apply (Finset.mem_filter.mp b).2
  exact ⟨expandCounts v (projection A (N.dst e)),Completion.node ⟨sub b,e,s,rfl⟩ hv⟩

theorem fullReach {i j : S} {y : S → ℕ} (t : y ∈ N.fullTree A D i) (p : 0 < y j) :
    ReflTransGen (N.route A D) i j := by
  change Completion (N.fullStep A D) (fun l k => l ∉ D ∧ k = l) i y at t
  induction t with
  | @leaf i k m =>
    obtain ⟨_,w⟩ := m
    subst k
    by_cases b : j = i
    · subst j
      exact .refl
    simp [b] at p
  | @node i a v m _ ih =>
    obtain ⟨b,e,s,rfl⟩ := m
    have w : ∃ l, 0 < projection A (N.dst e) l ∧ 0 < v l j := by
      by_contra! z
      apply p.ne'
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases Nat.eq_zero_or_pos (projection A (N.dst e) l) with h|h
      · simp [h]
      simp [Nat.eq_zero_of_le_zero (z l h)]
    obtain ⟨l,q,t⟩ := w
    exact (ih l q t).head (.inr ⟨b,e,s,q⟩)

end SpatialBarrier.Network

end

/-! ### ReachableCost -/

section

open Relation
namespace SpatialBarrier

variable {S : Type*} [Fintype S] {R : S → S → Prop} {p : S → ℝ} {i j : S}

theorem reachableSelf (R : S → S → Prop) (fp : ∀ k, 0 ≤ p k) (i : S) :
    p i ≤ reachableCost R p i := by
  classical
  unfold reachableCost
  have a (k : S) : 0 ≤ if ReflTransGen R i k then p k else 0 := by
    split
    · exact fp k
    · exact le_rfl
  simpa only [ite_eq_left (ReflTransGen.refl : ReflTransGen R i i)] using!
    Finset.single_le_sum (fun k _ => a k) (Finset.mem_univ i)

theorem reachableNested (fp : ∀ k, 0 ≤ p k) (r : ReflTransGen R i j) :
    reachableCost R p j ≤ reachableCost R p i := by
  classical
  unfold reachableCost
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases t : ReflTransGen R j k
  · rw [ite_eq_left t,ite_eq_left (r.trans t)]
  rw [ite_eq_right t]
  split
  · exact fp k
  · exact le_rfl

namespace Network

variable {E : Type*} [DecidableEq S] {N : Network S E} {A D : Finset S}

theorem fullBound (fp : ∀ k, 0 ≤ p k) {w : S → ℕ} (h : w ∈ N.fullTree A D i) :
    yieldPrice p w ≤ (∑ j, (w j : ℝ)) * reachableCost (N.route A D) p i := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm _ (w j : ℝ)]
  rcases Nat.eq_zero_or_pos (w j) with x|x
  · simp [x]
  exact mul_le_mul_of_nonneg_left ((reachableSelf _ fp j).trans
    (reachableNested fp (fullReach h x))) (Nat.cast_nonneg _)

theorem treeCeiling {F : Finset (Finset A)} {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : S → ℝ, (∀ a, 0 ≤ f a) → ∀ a (m : ℝ),
      (∀ w ∈ N.fullTree A (donors A F) a, m ≤ yieldPrice f w) →
      m ≤ C * reachableCost (N.route A (donors A F)) f a := by
  choose w b using fun a => fullExists c a
  have z (a) : 0 ≤ ∑ j, (w a j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨∑ a, ∑ j, (w a j : ℝ),Finset.sum_nonneg fun a _ => z a,?_⟩
  intro f fp a m t
  exact ((t _ (b a)).trans (fullBound fp (b a))).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => z j) (Finset.mem_univ a))
      ((fp a).trans (reachableSelf _ fp a)))

end Network
end SpatialBarrier

end

/-! ### OfferBound -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {f : S → ℝ}

omit [Fintype S] [Fintype E] in
theorem offerEdge {i j : S} {e : Option E} (b : N.available A D i e)
    (p : 0 < N.offspring A D i e j) : N.route A D i j := by
  cases e with
  | none =>
    simp only [offspring] at p
    split at p
    · rename_i x
      exact .inl x.2.symm
    exact (lt_irrefl _ p).elim
  | some e =>
    exact .inr ⟨b.1,e,b.2,by exact_mod_cast (show 0 < (projection A (N.dst e) j : ℝ) from p)⟩

theorem offerCeiling (N : Network S E) (A D : Finset S) {C : ℝ} (cp : 0 ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (p m : S → ℝ), (∀ j, 0 ≤ p j) →
      (∀ j, m j ≤ C * reachableCost (N.route A D) p j) →
      ∀ i e, N.available A D i e →
        offer (payment E D p) (N.offspring A D) m i e ≤ H * reachableCost (N.route A D) p i := by
  let Y := N.offspring A D
  let L := fun a : S × Option E => ∑ j, Y a.1 a.2 j
  have z (a) : 0 ≤ L a := Finset.sum_nonneg fun j _ => N.offspringNonneg A D _ _ j
  have t := Finset.sum_nonneg (s := Finset.univ) fun a _ => z a
  refine ⟨1+(∑ a, L a)*C,by positivity,?_⟩
  intro p m pp h i e v
  let P := reachableCost (N.route A D) p
  have l : p i ≤ P i := reachableSelf _ pp _
  have q : 0 ≤ P i := (pp i).trans l
  have pay : payment E D p i e ≤ P i := by
    cases e with
    | none => rw [payment]; split <;> assumption
    | some _ => exact q
  rw [add_mul,one_mul,mul_assoc]
  refine add_le_add pay ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun a _ => z a) (Finset.mem_univ (i,e))) (mul_nonneg cp q))
  unfold L
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (N.offspringNonneg A D i e j).eq_or_lt with x|x
  · change N.offspring A D i e j * m j ≤ N.offspring A D i e j * _
    rw [← x,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left ((h j).trans
    (mul_le_mul_of_nonneg_left (reachableNested pp (.single (offerEdge v x))) cp)) x.le

end SpatialBarrier.Network

end

/-! ### MinimumTree -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A D : Finset S} {F : Finset (Finset A)}

omit [DecidableEq S] in
theorem fullPrice (p : S → ℝ) (a : S → ℕ) (v : S → S → ℕ) :
    yieldPrice p (expandCounts v a) = ∑ j, (a j : ℝ) * yieldPrice p (v j) := by
  unfold yieldPrice expandCounts
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem minimumTree {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : S → ℝ) (pp : ∀ i, 0 ≤ p i) :
    ∃ v : S → S → ℕ, (∀ i, v i ∈ N.fullTree A (donors A F) i) ∧
      (∀ i w, w ∈ N.fullTree A (donors A F) i → yieldPrice p (v i) ≤ yieldPrice p w) ∧
      ∀ i e, N.available A (donors A F) i e → yieldPrice p (v i) ≤
        offer (payment E (donors A F) p) (N.offspring A (donors A F))
          (fun j => yieldPrice p (v j)) i e := by
  classical
  let D := donors A F
  have a (i) : ∃ w ∈ N.fullTree A D i,
      ∀ y ∈ N.fullTree A D i, yieldPrice p w ≤ yieldPrice p y := by
    obtain ⟨_,sub,_,g⟩ := yieldBasis _ (fullExists c i)
    obtain ⟨w,b,t⟩ := g p pp
    exact ⟨w,sub w b,t⟩
  choose v h l using a
  refine ⟨v,h,l,?_⟩
  intro i e pos
  cases e with
  | none =>
    by_cases b : i ∈ D
    · simp [offer,payment,offspring,show i ∈ donors A F from b]
    simpa [offer,payment,offspring,show i ∉ donors A F from b,yieldPrice,unitCount,
      Pi.single_apply,mul_ite] using l i _ (N.fullLeaf A b)
  | some e =>
    obtain ⟨b,t⟩ := pos
    have m : expandCounts v (projection A (N.dst e)) ∈ N.fullTree A D i :=
      Completion.node ⟨b,e,t,rfl⟩ (fun j _ => h j)
    have z := l i _ m
    rw [fullPrice] at z
    simpa only [offer,payment,offspring,zero_add] using! z

end SpatialBarrier.Network

end

/-! ### ChanceFloor -/

section

open Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (N : Network S E) (A D : Finset S) {M : S → ℝ} {B : Set (S → ℝ)}

theorem chanceFloor (c : IsCompact B) (p : ∀ u ∈ B, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ B, ∀ i, i ∉ A → u i ≤ M i) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ u ∈ B, ∀ i e,
      0 < chance D (N.singletonRates A u) (N.rateScale A M) i e →
      α ≤ chance D (N.singletonRates A u) (N.rateScale A M) i e := by
  classical
  let P := fun u => chance D (N.singletonRates A u) (N.rateScale A M)
  have a (i) (e : Option E) : Continuous (fun u => P u i e) := by
    have k := (N.singletonSmooth A).continuous
    cases e <;> by_cases b : i ∈ D <;> simp [P,chance,b] <;> fun_prop
  have r (u) (t : u ∈ B) := N.physicalRouting A D (p u t) (ub u t)
  have b (z : S × Option E) : ∃ d : ℝ, 0 < d ∧ ∀ u ∈ B,
      0 < P u z.1 z.2 → d ≤ P u z.1 z.2 := by
    by_cases e : ∃ u ∈ B, 0 < P u z.1 z.2
    · obtain ⟨x,m,h⟩ := e
      obtain ⟨y,v,l⟩ := c.exists_isMinOn ⟨x,m⟩ (a z.1 z.2).continuousOn
      exact ⟨_,((r y v).chanceLaw z.1 z.2).2.mpr (((r x m).chanceLaw z.1 z.2).2.mp h),
        fun _ t _ => l t⟩
    exact ⟨1,one_pos,fun u t h => (e ⟨u,t,h⟩).elim⟩
  choose d dp l using b
  obtain ⟨α,ap,k⟩ := Frame.commonSmall d dp
  exact ⟨min α 1,lt_min ap one_pos,min_le_right _ _,fun u t i e h =>
    (min_le_left _ _).trans ((k (i,e)).le.trans (l (i,e) u t h))⟩

end SpatialBarrier.Network

end

/-! ### PhysicalShare -/

section

open Filter Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {B : Set (S → ℝ)}

def ShareLaw (N : Network S E) (A D : Finset S) (M u : S → ℝ) (n d : ℕ)
    (ρ : ℝ) (f : S → ℝ) :=
  ∃ v : S → S → ℕ, (∀ i, v i ∈ N.fullTree A D i) ∧
    (∀ i w, w ∈ N.fullTree A D i → yieldPrice f (v i) ≤ yieldPrice f w) ∧
    (∀ i, yieldPrice f (v i) ≤ N.donorPrice A D u M n f i) ∧
    ∀ i l x, Prescribed (payment E D f) (N.offspring A D)
      (chance D (N.singletonRates A u) (N.rateScale A M))
      (N.donorPrice A D u M n f) (fun j => yieldPrice f (v j)) i l x → l ≤ d →
      yieldPrice f (v i) + ρ * (x - yieldPrice f (v i)) ≤ N.donorPrice A D u M n f i

theorem physicalShare {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (compact : IsCompact B) (p : ∀ u ∈ B, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ B, ∀ i, i ∉ A → u i ≤ M i) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ B, ∀ f : S → ℝ,
      (∀ j, 0 ≤ f j) → (∀ j ∈ donors A F, f j = 0) →
      N.ShareLaw A (donors A F) M u n d ρ f := by
  classical
  let D := donors A F
  obtain ⟨C,cp,ceil⟩ := treeCeiling c
  obtain ⟨H,hp,closed⟩ := N.offerCeiling A D cp
  obtain ⟨α,ap,au,floor⟩ := N.chanceFloor A D compact p ub
  filter_upwards [physicalGain c compact p ub (C+1)] with n amp
  intro d
  obtain ⟨K,kp,op⟩ := priceUpper c compact p ub n
  refine ⟨priceShare H K α d,priceSharePos hp kp ap d,?_⟩
  intro u t f fp off
  obtain ⟨v,tree,low,minimal⟩ := minimumTree c f fp
  let m := fun j => yieldPrice f (v j)
  let P := reachableCost (N.route A D) f
  let r := N.singletonRates A u
  let s := N.rateScale A M
  let U := {i | N.toll A D r s n i = 0}
  let V := N.donorPrice A D u M n f
  let L := N.donorPrice A D u M n (fun _ => 1)
  have h := N.physicalRouting A D (p u t) (ub u t)
  have pn (i) : 0 ≤ P i := (fp i).trans (reachableSelf _ fp i)
  have mn (i) : 0 ≤ m i := Finset.sum_nonneg fun j _ => mul_nonneg (fp j) (Nat.cast_nonneg _)
  have mc (i) : m i ≤ C * P i := ceil f fp i _ (low i)
  have ready (i) (e) := h.chanceLaw i e
  have eq := (priceLaw c (p u t) (ub u t) n f fp).2
  have len := (priceLaw c (p u t) (ub u t) n (fun _ => 1) (fun _ => zero_le_one)).2
  refine ⟨v,tree,low,uniformPrescription (t := payment E D f) (Y := N.offspring A D)
    (p := chance D r s) (V := V) (m := m) P L H K α d U hp kp ap au pn mn
    (op u t f fp) ?_ ?_ (fun i e => (ready i e).1) (N.offspringNonneg A D)
    (fun i _ => chanceMass D r s i) ?_ (fun i _ => floor u t i) ?_
    (pricePositive c (p u t) (ub u t) n) (fun i z => h.length L len i z) ?_⟩
  · exact fun i e b => closed f m fp mc i e ((ready i e).2.mp b)
  · intro i e j b x
    exact reachableNested fp (.single (offerEdge ((ready i e).2.mp b) (zero_lt_one.trans_le x)))
  · exact fun i _ e b => minimal i e ((ready i e).2.mp b)
  · intro i z
    have w := h.offerIdentity f V eq i z
    split at w
    · rename_i b
      rw [off i b,zero_div,sub_zero] at w
      exact w.symm
    rw [sub_zero] at w
    exact w.symm
  intro i a
  obtain ⟨b,q⟩ := h.active n (i := i) a
  have w := amp u t f fp off i b ⟨i,memBlock.mpr ⟨.refl,.refl⟩,q⟩
  rw [add_mul,one_mul] at w
  exact (add_le_add (mc i) le_rfl).trans w

end SpatialBarrier.Network

end

/-! ### TreePotential -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A D : Finset S} {F : Finset (Finset A)} {i : S} {v : S → ℕ}

def LocalPrice (N : Network S E) (A D : Finset S) (P f : S → ℝ) (B : ℝ) :=
  (∀ i, i ∉ D → P i ≤ f i+B) ∧
  ∀ i a, N.fullStep A D i a → P i ≤ charge a P+B

theorem treePotential (h : v ∈ N.fullTree A D i) {B : ℝ} (bp : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P f, N.LocalPrice A D P f B → P i ≤ yieldPrice f v + K := by
  classical
  change Completion (N.fullStep A D) (fun l k => l ∉ D ∧ k = l) i v at h
  induction h with
  | @leaf j k m =>
    obtain ⟨a,e⟩ := m
    subst k
    refine ⟨B,bp,fun P f z => ?_⟩
    simpa [yieldPrice,Pi.single_apply,mul_ite] using! z.1 j a
  | @node j a w m _ ih =>
    have r (l) : ∃ K : ℝ, 0 ≤ K ∧ ∀ P f, N.LocalPrice A D P f B →
        (a l : ℝ)*P l ≤ a l*yieldPrice f (w l)+K := by
      rcases Nat.eq_zero_or_pos (a l) with e|e
      · exact ⟨0,le_rfl,by simp [e]⟩
      obtain ⟨K,kp,t⟩ := ih l e
      refine ⟨a l*K,mul_nonneg (Nat.cast_nonneg _) kp,fun P f z => ?_⟩
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (t P f z) (Nat.cast_nonneg _)
    choose K kp t using r
    refine ⟨(∑ l, K l)+B,add_nonneg (Finset.sum_nonneg fun i _ => kp i) bp,fun P f z => ?_⟩
    rw [fullPrice,← add_assoc,← Finset.sum_add_distrib]
    exact (z.2 j a m).trans (add_le_add (Finset.sum_le_sum fun l _ => t l P f z) le_rfl)

theorem fullPotential {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a)) {B : ℝ} (bp : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P f, N.LocalPrice A (donors A F) P f B → (∀ i, 0 ≤ f i) →
      ∀ i v, v ∈ N.fullTree A (donors A F) i → P i ≤ yieldPrice f v + K := by
  classical
  choose T sub cover _ using fun i => yieldBasis _ (fullExists c i)
  let W := Σ i, ↥(T i)
  choose K kp r using fun a : W => treePotential (sub a.1 a.2.val a.2.property) bp
  refine ⟨∑ a, K a,Finset.sum_nonneg fun a _ => kp a,?_⟩
  intro P f z fp j y m
  obtain ⟨v,t,l⟩ := cover j y m
  let a : W := ⟨j,v,t⟩
  refine (r a P f z).trans (add_le_add ?_
    (Finset.single_le_sum (fun b _ => kp b) (Finset.mem_univ a)))
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l i)) (fp i)

end SpatialBarrier.Network

end

/-! ### PrescriptionFloor -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {i j : S} {B : ℝ}

omit [Fintype E] in
theorem LocalPrice.offerBound {P f : S → ℝ} (h : N.LocalPrice A D P f B) (bp : 0 ≤ B)
    (i : S) (e : Option E) (a : N.available A D i e) :
    P i ≤ offer (payment E D f) (N.offspring A D) P i e + B := by
  cases e with
  | none =>
    by_cases b : i ∈ D
    · simpa [offer,payment,offspring,b,ite_mul] using! bp
    simpa [offer,payment,offspring,b] using! h.1 i b
  | some e =>
    simpa [offer,payment,offspring,charge] using! h.2 i (projection A (N.dst e))
      ⟨a.1,e,a.2,rfl⟩

theorem prescriptionFloor (N : Network S E) (A D : Finset S) (bp : 0 ≤ B)
    {K : ℝ} (kp : 0 ≤ K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (P f : S → ℝ), N.LocalPrice A D P f B →
      ∀ i e, N.available A D i e → P i - K ≤
        offer (payment E D f) (N.offspring A D) (fun j => P j-K) i e + H := by
  classical
  let L := fun b : S × Option E => ∑ j, N.offspring A D b.1 b.2 j*K
  have p (b) : 0 ≤ L b := Finset.sum_nonneg fun j _ =>
    mul_nonneg (N.offspringNonneg A D _ _ _) kp
  refine ⟨B+∑ b, L b,add_nonneg bp (Finset.sum_nonneg fun b _ => p b),?_⟩
  intro P f h i e a
  have x := h.offerBound bp i e a
  have y := Finset.single_le_sum (fun b _ => p b) (Finset.mem_univ (i,e))
  have z : offer (payment E D f) (N.offspring A D) (fun j => P j-K) i e =
      offer (payment E D f) (N.offspring A D) P i e - L (i,e) := by
    simp only [offer,L,mul_sub,Finset.sum_sub_distrib,add_sub_assoc]
  linarith only [x,y,z,kp]

def RouteSurplus (N : Network S E) (A D : Finset S) (i j : S) (d : ℕ) :=
  ∀ (r : S → E → ℝ) (s : ℝ), N.Routed A D r s →
    ∀ (P f m V : S → ℝ) (H : ℝ), (∀ i, P i ≤ m i) →
      (∀ i e, N.available A D i e →
        P i ≤ offer (payment E D f) (N.offspring A D) P i e + H) →
      ∀ (l : ℕ) (x : ℝ), Prescribed (payment E D f) (N.offspring A D) (chance D r s) V m j l x →
        ∃ y, Prescribed (payment E D f) (N.offspring A D) (chance D r s) V m i (l+d) y ∧
          x-P j ≤ y-P i+d*H

theorem routeSurplus (a : ReflTransGen (N.route A D) i j) :
    ∃ d : ℕ, N.RouteSurplus A D i j d := by
  induction a using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ x h => ⟨x,h,?_⟩⟩
    simp
  | @head k u edge _ ih =>
    rcases edge with z|⟨b,e,src,t⟩
    · subst u
      exact ih
    obtain ⟨d,w⟩ := ih
    refine ⟨d+1,?_⟩
    intro r s h P f m V H low g l x q
    obtain ⟨y,m' ,z⟩ := w r s h P f m V H low g l x q
    have av : N.available A D k (some e) := ⟨b,src⟩
    have ch : 1 ≤ N.offspring A D k (some e) u := by
      change (1 : ℝ) ≤ (projection A (N.dst e) u : ℝ)
      exact_mod_cast (show 1 ≤ projection A (N.dst e) u from t)
    rw [← Nat.add_assoc]
    refine ⟨_,Prescribed.step k (some e) ((h.chanceLaw _ _).2.mpr av) ch m',?_⟩
    have a' := (offerChild (payment E D f) (N.offspring A D) m P k (some e)
      (N.offspringNonneg A D _ _) low).2 u ch
    push_cast
    linarith only [z,a',g k (some e) av]

end SpatialBarrier.Network

end

/-! ### PriceTransport -/

section

open Relation
namespace SpatialBarrier.Network

theorem shareTransport {P Q V m x y ρ b : ℝ}
    (rp : 0 < ρ) (lo : P ≤ m) (vm : m ≤ V) (l : m+ρ*(y-m) ≤ V)
    (q : x-Q ≤ y-P+b) :
    P+min 1 ρ*(x-Q-b) ≤ V := by
  have d : min 1 ρ*(x-Q-b) ≤ min 1 ρ*(y-P) := by
    apply mul_le_mul_of_nonneg_left _ (le_min zero_le_one rp.le)
    linarith only [q]
  refine (add_le_add le_rfl d).trans ?_
  rcases le_total ρ 1 with a|a
  · rw [min_eq_right a]
    linarith only [l,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr lo)]
  rw [min_eq_left a]
  rcases le_total y m with h|h
  · linarith only [vm,h]
  linarith only [l,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h)]

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {i j : S}

def PriceTransport (N : Network S E) (A D : Finset S) (i j : S) (d : ℕ) :=
  ∀ (u M : S → ℝ) (n l : ℕ) (ρ H : ℝ) (P f : S → ℝ),
    (∀ k, k ∉ A → 0 < u k) → (∀ k, k ∉ A → u k ≤ M k) →
    N.ShareLaw A D M u n l ρ f → d+1 ≤ l → 0 < ρ →
    (∀ i y, y ∈ N.fullTree A D i → P i ≤ yieldPrice f y) →
    (∀ i e, N.available A D i e →
      P i ≤ offer (payment E D f) (N.offspring A D) P i e + H) →
    P i + min 1 ρ * (N.donorPrice A D u M n f j - P j - d*H) ≤
      N.donorPrice A D u M n f i ∧
    ∀ e, N.available A D j e →
      P i + min 1 ρ * (offer (payment E D f) (N.offspring A D) P j e - P j - d*H) ≤
        N.donorPrice A D u M n f i

theorem priceTransport (a : ReflTransGen (N.route A D) i j) :
    ∃ d : ℕ, N.PriceTransport A D i j d := by
  obtain ⟨d,t⟩ := routeSurplus a
  refine ⟨d,?_⟩
  intro u M n l ρ H P f up ub law limit rp low step
  obtain ⟨v,tree,_,vm,share⟩ := law
  let m := fun i => yieldPrice f (v i)
  let V := N.donorPrice A D u M n f
  have p (i) : P i ≤ m i := low i _ (tree i)
  have r := N.physicalRouting A D up ub
  have pay (k x) (h : Prescribed (payment E D f) (N.offspring A D)
      (chance D (N.singletonRates A u) (N.rateScale A M)) V m j k x) (kl : k ≤ 1) :
      P i + min 1 ρ * (x-P j-d*H) ≤ V i := by
    obtain ⟨y,b,g⟩ := t _ _ r P f m V H p step k x h
    exact shareTransport rp (p i) (vm i) (share i _ y b (by omega)) g
  refine ⟨pay 0 _ (.stop j) (by decide),fun e b => ?_⟩
  have z := pay 1 _ (.finish j e ((r.chanceLaw j e).2.mpr b)) le_rfl
  have w := (offerChild (payment E D f) (N.offspring A D) m P j e
    (N.offspringNonneg A D j e) p).1
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub (sub_nonneg.mp w) le_rfl) le_rfl) (le_min zero_le_one rp.le))) z

end SpatialBarrier.Network

end

/-! ### ShareBaseline -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A D : Finset S}
    {M : S → ℝ} {i j : S} {d : ℕ}

def ShareBaseline (N : Network S E) (A D : Finset S) (P V : S → ℝ) (ρ C : ℝ) :=
  (∀ i, P i ≤ V i+C) ∧
  ∀ i j, ReflTransGen (N.route A D) i j →
    P i+ρ*(V j-P j) ≤ V i+C ∧
    ∀ a, N.fullStep A D j a → P i+ρ*(charge a P-P j) ≤ V i+C

noncomputable def arityCost (N : Network S E) (A : Finset S) (K : ℝ) :=
  ∑ e, ∑ l, (projection A (N.dst e) l : ℝ)*K

theorem arityNonneg (N : Network S E) (A : Finset S) {K : ℝ} (kp : 0 ≤ K) :
    0 ≤ N.arityCost A K :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) kp

theorem PriceTransport.bound (a : N.PriceTransport A D i j d)
    {u f P : S → ℝ} {n l : ℕ} {ρ H K : ℝ}
    (up : ∀ k, k ∉ A → 0 < u k) (ub : ∀ k, k ∉ A → u k ≤ M k)
    (law : N.ShareLaw A D M u n l ρ f) (limit : d+1 ≤ l) (rp : 0 < ρ)
    (kp : 0 ≤ K) (hp : 0 ≤ H)
    (low : ∀ i y, y ∈ N.fullTree A D i → P i-K ≤ yieldPrice f y)
    (step : ∀ i e, N.available A D i e →
      P i-K ≤ offer (payment E D f) (N.offspring A D) (fun k => P k-K) i e + H) :
    P i + min 1 ρ * (N.donorPrice A D u M n f j-P j) ≤
      N.donorPrice A D u M n f i + (K+l*H+N.arityCost A K) ∧
    ∀ x, N.fullStep A D j x →
      P i + min 1 ρ * (charge x P-P j) ≤
        N.donorPrice A D u M n f i + (K+l*H+N.arityCost A K) := by
  obtain ⟨v,g⟩ := a u M n l ρ H (fun k => P k-K) f up ub law limit rp low step
  have b := N.arityNonneg A kp
  have h : min 1 ρ * (d*H) ≤ l*H :=
    (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg d) hp) (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp)
  have p := le_min zero_le_one rp.le
  constructor
  · linarith only [v,h,b,mul_nonneg p kp]
  rintro x ⟨m,e,s,rfl⟩
  let W := fun e => ∑ k, (projection A (N.dst e) k : ℝ)*K
  have z : min 1 ρ * W e ≤ N.arityCost A K := by
    have wp (r) : 0 ≤ W r := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) kp
    exact (mul_le_of_le_one_left (wp e) (min_le_left _ _)).trans
      (Finset.single_le_sum (fun r _ => wp r) (Finset.mem_univ e))
  have y := g (some e) ⟨m,s⟩
  have eq : offer (payment E D f) (N.offspring A D) (fun k => P k-K) j (some e) =
      charge (projection A (N.dst e)) P - W e := by
    simp only [offer,payment,offspring,charge,W,mul_sub,Finset.sum_sub_distrib,zero_add]
  rw [eq] at y
  linarith only [y,h,z,mul_nonneg p kp]

end SpatialBarrier.Network

end

/-! ### UniformSurplus -/

section

open Relation Filter Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M : S → ℝ}

theorem uniformSurplus {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    {U : Set (S → ℝ)} (compact : IsCompact U) (p : ∀ u ∈ U, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ U, ∀ i, i ∉ A → u i ≤ M i) :
    ∀ᶠ n : ℕ in atTop, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ B : ℝ, 0 ≤ B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ P f : S → ℝ, (∀ i, 0 ≤ f i) →
        (∀ i ∈ donors A F, f i = 0) → N.LocalPrice A (donors A F) P f B →
        N.ShareBaseline A (donors A F) P (N.donorPrice A (donors A F) u M n f) ρ C := by
  classical
  let D := donors A F
  let W := {a : S × S // ReflTransGen (N.route A D) a.1 a.2}
  choose d t using fun a : W => priceTransport a.property
  let l := (∑ a, d a)+1
  have b (a) : d a + 1 ≤ l :=
    Nat.add_le_add_right (Finset.single_le_sum (fun r _ => Nat.zero_le (d r))
      (Finset.mem_univ a)) _
  filter_upwards [physicalShare c compact p ub] with n law
  obtain ⟨ρ,rp,g⟩ := law l
  refine ⟨min 1 ρ,lt_min one_pos rp,min_le_left _ _,?_⟩
  intro B bp
  obtain ⟨K,kp,h⟩ := fullPotential c bp
  obtain ⟨H,hp,floor⟩ := prescriptionFloor N A D bp kp
  have a := N.arityNonneg A kp
  refine ⟨K+l*H+N.arityCost A K,by positivity,?_⟩
  intro u m P f fp off z
  have low (i y) (e : y ∈ N.fullTree A D i) : P i-K ≤ yieldPrice f y :=
    sub_le_iff_le_add.mpr (h P f z fp i y e)
  have share := g u m f fp off
  constructor
  · intro i
    obtain ⟨v,r,_,w,_⟩ := share
    have q := (h P f z fp i (v i) (r i)).trans (add_le_add (w i) (le_refl K))
    exact q.trans (add_le_add le_rfl ((le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg l) hp)).trans (le_add_of_nonneg_right a)))
  intro i j r
  let x : W := ⟨(i,j),r⟩
  exact (t x).bound (p u m) (ub u m) share (b x) rp kp hp low (floor P f z)

end SpatialBarrier.Network

end

/-! ### TraceHighTypes -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {r a : S → ℕ}

theorem linked.support (p : N.linked A r a) (s : ∀ i, i ∉ A → r i = 0) :
    ∀ i, i ∉ A → a i = 0 := by
  cases p with
  | refl => exact s
  | tail _ e =>
    obtain ⟨i,_,rfl⟩ := e
    exact fun j m => ite_eq_right m

theorem linked.hit (p : N.linked A r a) (s : touches A r)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e)) : touches A a := by
  induction p with
  | refl => exact s
  | tail _ e ih =>
    obtain ⟨i,rfl,rfl⟩ := e
    obtain ⟨j,m,v⟩ := ih
    obtain ⟨k,b,x⟩ := (cut i).mp ⟨j,m,by simpa [projection,m] using! v⟩
    exact ⟨k,b,by simpa [projection,b] using! x⟩

variable [Fintype S] [Fintype E] {q : S → ℝ}

theorem Balanced.lowDonor (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (p : N.linked A r a) (small : ¬ 2 ≤ ∑ i ∈ A, a i) :
    ∃ i ∈ donors A F, ¬ N.Marked A i ∧ a = unitCount i := by
  have hit : touches A r := by
    by_contra z
    have zero : ∑ i ∈ A, r i = 0 := Finset.sum_eq_zero fun i m =>
      Classical.byContradiction fun b => z ⟨i,m,b⟩
    omega
  obtain ⟨i,m,pos⟩ := p.hit hit cut
  have eq := lowUnit (p.support s) small (Nat.pos_of_ne_zero pos)
  subst a
  have no := p.unmarked cut free
  refine ⟨i,Finset.mem_filter.mpr ⟨m,?_⟩,no,rfl⟩
  rintro k b mb rfl
  have g := fam.1 _ k.property
  have un (j) (w : j ∈ k.val) : ¬ N.Marked A j.val :=
    fun f => no (f.predecessor (terminalTransfer g b j mb w))
  have stay (x) (t : N.linked A (unitCount b.val) x) : x ∈ singletonSet A k.val := by
    induction t with
    | refl => exact ⟨b,mb,rfl⟩
    | tail _ e ih => exact terminalClosed g un _ _ ih e
  obtain ⟨j,_,eq⟩ := stay r (h.linkSymm p)
  simp [eq,unitCount,Pi.single_apply,j.property] at high

end SpatialBarrier.Network

end

/-! ### LinkMass -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S]
    {N : Network S E} {A : Finset S} {r a : S → ℕ} {u : S → ℝ} {R h T : ℝ}

noncomputable def linkMass (N : Network S E) (A : Finset S) (r : S → ℕ)
    (u : S → ℝ) (R h : ℝ) (i : S) : ℝ := by
  classical
  exact if N.linked A r (unitCount i) then R else u i + h

omit [Fintype S] in
theorem linkInterval (N : Network S E) (A : Finset S) (r : S → ℕ)
    (up : ∀ i, 0 < u i) (rh : R ≤ h) (i : S) :
    R ≤ N.linkMass A r u R h i ∧ N.linkMass A r u R h i ≤ u i+h := by
  have b := rh.trans (le_add_of_nonneg_left (up i).le)
  unfold linkMass
  split
  · exact ⟨le_rfl,b⟩
  exact ⟨b,le_rfl⟩

theorem inflateProduct (N : Network S E) (r : S → ℕ)
    (up : ∀ i, 0 < u i) (rp : 0 < R) (rh : R ≤ h)
    (xt : ∀ i ∈ A, u i+h ≤ T) (tp : 0 ≤ T) (tu : T ≤ 1)
    (supp : ∀ i, i ∉ A → a i = 0) :
    monomial (missingPart A (N.linkMass A r u R h)) a ≤
      productFactor a 1 * (monomial (missingPart A u) a +
        (if 2 ≤ ∑ i ∈ A, a i then T else 1)*h) := by
  let w := N.linkMass A r u R h
  have bound (i) := N.linkInterval A r up rh i
  have wp (i) : 0 < w i := rp.trans_le (bound i).1
  have wt (i) (m : i ∈ A) : w i ≤ T := (bound i).2.trans (xt i m)
  have p (v : S → ℝ) (vp : ∀ i, 0 < v i) (i) : 0 < missingPart A v i := by
    unfold missingPart
    split
    · exact vp _
    exact one_pos
  have mem (i) (z : 0 < a i) : i ∈ A := Classical.byContradiction fun e => z.ne' (supp i e)
  refine spareProduct a zero_le_one (rp.le.trans rh) (by split <;> first | exact tp | exact zero_le_one)
    (p w wp) (p u up) ?_ ?_
  · intro i z
    split
    next high =>
      rw [show missingPart A w i = w i by simp [missingPart,mem i z]]
      exact spareFactor wp (fun j b => (wt j b).trans tu) wt high (mem i z) z
    exact stripOne _ (p w wp) (fun j => by
      unfold missingPart
      split
      next b => exact (wt j b).trans tu
      exact le_rfl) a i z
  intro i z
  simpa [missingPart,mem i z,w] using! (bound i).2

end SpatialBarrier.Network

end

/-! ### EdgeBaseline -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ}

theorem Balanced.edgeBaseline (z : N.Balanced q)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : S → ℕ) (u : S → ℝ) (R h T : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      0 < R → R ≤ h → (∀ i ∈ A, u i+h ≤ T) → 0 ≤ T → T ≤ 1 →
      N.dissipation u q ≤ h → T*h ≤ 3*R →
      (∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j → monomial (missingPart A u) a ≤ R) →
      ∀ i ∈ A, ∀ e, projection A (N.src e) = unitCount i →
      monomial (missingPart A (N.linkMass A r u R h)) (projection A (N.dst e)) ≤
        K * N.linkMass A r u R h i := by
  classical
  obtain ⟨C,cp,g⟩ := z.boxReturn lp mp
  let B := fun e => productFactor (projection A (N.dst e)) 1
  have bp (e) : 0 ≤ B e := productFactorPos _ zero_le_one
  let K := 1 + (C+4)*(∑ e, B e)
  have np := Finset.sum_nonneg (s := Finset.univ) fun e _ => bp e
  have kl : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,kl,?_⟩
  intro r u R h T up l m rp rh tube tp tu paid th mass i hi e src
  let a := projection A (N.dst e)
  let w := N.linkMass A r u R h
  have b : B e*(C+4) ≤ K := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => bp j)
      (Finset.mem_univ e)) (by positivity : 0 ≤ C+4)).trans (le_add_of_nonneg_left zero_le_one)
  have hp := rp.le.trans rh
  have supp (j) (o : j ∉ A) : a j = 0 := ite_eq_right o
  have s := N.inflateProduct r up rp rh tube tp tu supp
  have wp : 0 < w i := rp.trans_le (N.linkInterval A r up rh i).1
  by_cases path : N.linked A r (unitCount i)
  · have wi : w i = R := ite_eq_left path
    have t : N.linked A r a := path.tail ⟨e,src,rfl⟩
    by_cases high : 2 ≤ ∑ j ∈ A, a j
    · rw [ite_eq_left high] at s
      refine s.trans (le_trans ?_ (mul_le_mul_of_nonneg_right b wp.le))
      rw [mul_assoc]
      unfold w at wi
      rw [wi]
      exact mul_le_mul_of_nonneg_left (by linarith only [mass _ t high,th,mul_nonneg cp rp.le]) (bp e)
    have hit : touches A (N.src e) := by
      refine ⟨i,hi,?_⟩
      have e' : N.src e i = 1 := by simpa [projection,hi,unitCount] using! congrFun src i
      exact e'.trans_ne one_ne_zero
    obtain ⟨j,mj,y⟩ := (cut e).mp hit
    have d := lowUnit supp high (j := j) (by simpa [a,projection,mj] using! Nat.pos_of_ne_zero y)
    rw [d] at t
    change monomial (missingPart A w) a ≤ K*w i
    rw [d,missingUnit _ mj,show w j = R from ite_eq_left t,wi]
    exact le_mul_of_one_le_left rp.le kl
  have wi : w i = u i+h := ite_eq_right path
  have d := (g u up l m (fun j h' => (le_add_of_nonneg_right hp).trans ((tube j h').trans tu)) e).2
  rw [← projectMass A u (N.src e),src,missingUnit _ hi,← projectMass A u (N.dst e)] at d
  refine s.trans (le_trans ?_ (mul_le_mul_of_nonneg_right b wp.le))
  rw [mul_assoc]
  unfold w at wi
  rw [wi]
  apply mul_le_mul_of_nonneg_left _ (bp e)
  have t : (if 2 ≤ ∑ j ∈ A, a j then T else 1) * h ≤ h :=
    mul_le_of_le_one_left hp (by split <;> first | exact tu | exact le_rfl)
  change monomial (missingPart A u) a ≤ C*(u i+N.dissipation u q) at d
  linarith only [t,d,mul_le_mul_of_nonneg_left paid cp,up i,hp]

end SpatialBarrier.Network

end

/-! ### BaselineMass -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {K : ℝ}

omit [DecidableEq S] in
theorem logCharge (v : S → ℝ) (vp : ∀ i, 0 < v i) (a : S → ℕ) :
    charge a (fun i => -log (v i)) = -log (monomial v a) := by
  unfold monomial
  rw [log_prod (fun i _ => (pow_pos (vp i) (a i)).ne')]
  simp only [charge,Real.log_pow,mul_neg,Finset.sum_neg_distrib]

omit [Fintype E] in
theorem baselineMass {v f : S → ℝ} (vp : ∀ i, 0 < v i) (kp : 1 ≤ K)
    (term : ∀ i, i ∉ donors A F → exp (-f i) ≤ K*v i)
    (edge : ∀ i ∈ A, ∀ e, projection A (N.src e) = unitCount i →
      monomial v (projection A (N.dst e)) ≤ K*v i) :
    N.LocalPrice A (donors A F) (fun i => -log (v i)) f (log K) := by
  have k := one_pos.trans_le kp
  constructor
  · intro i m
    have z := log_le_log (exp_pos _) (term i m)
    rw [log_exp,log_mul k.ne' (vp i).ne'] at z
    linarith only [z]
  rintro i a ⟨m,e,s,rfl⟩
  have z := log_le_log (monomialPos vp _) (edge i (Finset.mem_filter.mp m).1 e s)
  rw [log_mul k.ne' (vp i).ne'] at z
  rw [logCharge _ vp]
  linarith only [z]

theorem Balanced.linkProxy {q L M : S → ℝ} (z : N.Balanced q)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : S → ℕ) (u f : S → ℝ) (R h T B : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      0 < R → R ≤ h → (∀ i ∈ A, u i+h ≤ T) → 0 ≤ T → T ≤ 1 →
      N.dissipation u q ≤ h → T*h ≤ 3*R →
      (∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j → monomial (missingPart A u) a ≤ R) →
      (∀ i, i ∉ donors A F → exp (-f i) ≤ B * missingPart A (N.linkMass A r u R h) i) →
      N.LocalPrice A (donors A F) (fun i => -log (missingPart A (N.linkMass A r u R h) i))
        f (log (max K B)) := by
  obtain ⟨C,cp,g⟩ := z.edgeBaseline cut lp mp
  refine ⟨C,cp,?_⟩
  intro r u f R h T B up l m rp rh tube tp tu paid th mass term
  let w := N.linkMass A r u R h
  have p (i) : 0 < missingPart A w i := by
    unfold missingPart
    split
    · exact rp.trans_le (N.linkInterval A r up rh i).1
    exact one_pos
  refine baselineMass p (cp.trans (le_max_left _ _)) (fun i b =>
    (term i b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (p i).le)) ?_
  intro i b e s
  have t := g r u R h T up l m rp rh tube tp tu paid th mass i b e s
  have y : missingPart A w i = w i := by simp [missingPart,b]
  unfold w at y
  rw [y]
  exact t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ((p i).trans_eq y).le)

end SpatialBarrier.Network

end

/-! ### BasePayment -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {P V u : S → ℝ} {C ρ R h T : ℝ}

theorem ShareBaseline.payment (z : N.ShareBaseline A D P V ρ C) (a : S → ℕ) :
    charge a P ≤ charge a V + (∑ i, (a i : ℝ))*C ∧
    ∀ i, 0 < a i → ∀ j, ReflTransGen (N.route A D) i j →
      ∀ x : ℝ, x = V j ∨ (∃ b, N.fullStep A D j b ∧ charge b P = x) →
      charge a P + ρ*(x-P j) ≤ charge a V + (∑ k, (a k : ℝ))*C := by
  let f := fun i => (a i : ℝ)*(V i+C-P i)
  have p (i) : 0 ≤ V i+C-P i := sub_nonneg.mpr (z.1 i)
  have g (i) (_ : i ∈ Finset.univ) : 0 ≤ f i := mul_nonneg (Nat.cast_nonneg _) (p i)
  have eq : ∑ i, f i = charge a V + (∑ i, (a i : ℝ))*C - charge a P := by
    simp only [f,charge,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_mul]
  constructor
  · exact sub_nonneg.mp (eq ▸ Finset.sum_nonneg g)
  intro i m j path x hx
  have b : P i + ρ*(x-P j) ≤ V i+C := by
    rcases hx with rfl|⟨b,t,rfl⟩
    · exact (z.2 _ _ path).1
    exact (z.2 _ _ path).2 b t
  have t : 1 ≤ (a i : ℝ) := by exact_mod_cast m
  have y : V i+C-P i ≤ ∑ k, f k :=
    (le_mul_of_one_le_left (p i) t).trans (Finset.single_le_sum g (Finset.mem_univ i))
  linarith only [eq,b,y]

theorem linkFloor (N : Network S E) (r a : S → ℕ)
    (up : ∀ i, 0 < u i) (rp : 0 < R) (rh : R ≤ h)
    (xt : ∀ i ∈ A, u i+h ≤ T) (tp : 0 ≤ T) (tu : T ≤ 1)
    (supp : ∀ i, i ∉ A → a i = 0) (high : 2 ≤ ∑ i ∈ A, a i) :
    -log (monomial (missingPart A u) a + T*h) - log (productFactor a 1) ≤
      charge a (fun i => -log (missingPart A (N.linkMass A r u R h) i)) := by
  have p (i) : 0 < missingPart A (N.linkMass A r u R h) i := by
    unfold missingPart
    split
    · exact rp.trans_le (N.linkInterval A r up rh i).1
    exact one_pos
  have d := N.inflateProduct r up rp rh xt tp tu supp
  rw [ite_eq_left high] at d
  have v := monomialPos p a
  have hp : 0 < productFactor a 1 :=
    add_pos_of_pos_of_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ =>
      pow_nonneg (by norm_num) _)
  have mp := (mul_pos_iff_of_pos_left hp).mp (v.trans_le d)
  have b := log_le_log v d
  rw [log_mul hp.ne' mp.ne'] at b
  rw [logCharge _ p]
  linarith only [b]

end SpatialBarrier.Network

end

/-! ### LinkPayment -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S]
    {N : Network S E} {A D : Finset S} {V u : S → ℝ} {C ρ R h T : ℝ} {r a : S → ℕ}

noncomputable def linkPrice (N : Network S E) (A : Finset S) (r : S → ℕ) (u : S → ℝ)
    (R h : ℝ) (i : S) := -log (missingPart A (N.linkMass A r u R h) i)

theorem linkPayment (z : N.ShareBaseline A D (N.linkPrice A r u R h) V ρ C)
    (up : ∀ i, 0 < u i) (rp : 0 < R) (rh : R ≤ h) (pos : 0 ≤ ρ)
    (b : N.linked A r a)
    (xt : ∀ i ∈ A, u i+h ≤ T) (tp : 0 ≤ T) (tu : T ≤ 1)
    (supp : ∀ i, i ∉ A → a i = 0) (hit : ∃ i, 0 < a i)
    (th : T*h ≤ 3*R)
    (mass : 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A u) a ≤ R) :
    -log R ≤ charge a V + ((∑ k, (a k : ℝ))*C + log 4 + log (productFactor a 1)) ∧
    ∀ i, 0 < a i → ∀ j ∈ A, ReflTransGen (N.route A D) i j →
      ∀ x : ℝ, x = V j ∨ (∃ y, N.fullStep A D j y ∧ charge y (N.linkPrice A r u R h) = x) →
      -log R + ρ*max 0 (x+log R) ≤
        charge a V + ((∑ k, (a k : ℝ))*C + log 4 + log (productFactor a 1)) := by
  let P := N.linkPrice A r u R h
  have base : -log R ≤ charge a P + log 4 + log (productFactor a 1) := by
    by_cases high : 2 ≤ ∑ i ∈ A, a i
    · have p (i) : 0 < missingPart A u i := by
        unfold missingPart
        split
        · exact up i
        exact one_pos
      have d := N.linkFloor r a up rp rh xt tp tu supp high
      have w := log_le_log (add_pos_of_pos_of_nonneg (monomialPos p a)
        (mul_nonneg tp (rp.le.trans rh)))
        (show monomial (missingPart A u) a + T*h ≤ 4*R by linarith only [mass high,th])
      rw [log_mul (by norm_num : (4:ℝ) ≠ 0) rp.ne'] at w
      unfold P linkPrice
      linarith only [d,w]
    obtain ⟨i,e⟩ := hit
    have m : i ∈ A := by by_contra ne; exact e.ne' (supp i ne)
    have t := lowUnit supp high e
    rw [t] at b ⊢
    have eq : charge (unitCount i) P = P i := by simp [charge,unitCount,Pi.single_apply,ite_mul]
    have p : 1 ≤ productFactor (unitCount i) 1 := by
      unfold productFactor
      exact le_add_of_le_of_nonneg (by norm_num)
        (Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _)
    rw [eq, show P i = -log R by simp [P,linkPrice,missingPart,m,linkMass,b]]
    exact le_trans (le_add_of_nonneg_right (log_nonneg (by norm_num)))
      (le_add_of_nonneg_right (log_nonneg p))
  obtain ⟨y,d⟩ := z.payment a
  change charge a P ≤ _ at y
  have low : -log R ≤ charge a V + ((∑ k, (a k : ℝ))*C + log 4 + log (productFactor a 1)) := by
    linarith only [base,y]
  refine ⟨low,?_⟩
  intro i hi j mj path x hx
  have l : P j ≤ -log R := by
    simp only [P,linkPrice,missingPart,ite_eq_left mj]
    exact neg_le_neg (log_le_log rp (N.linkInterval A r up rh j).1)
  rw [mul_max_of_nonneg _ _ pos,mul_zero,add_max]
  exact max_le (by simpa using! low) (by
    have w := d i hi j path x hx
    change charge a P + ρ*(x-P j) ≤ _ at w
    linarith only [base,w,mul_le_mul_of_nonneg_left l pos])

end SpatialBarrier.Network

end

/-! ### ForcePayment -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem inversePath {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (j i : donors A F) (pos : N.faceInverse A F u M n j i ≠ 0) :
    ReflTransGen (N.route A (donors A F)) i.val j.val := by
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  let f := fun a => if j.val = a then (1:ℝ) else 0
  have z (a) : 0 ≤ f a := by unfold f; split <;> norm_num
  by_contra no
  have e := m.off n f z i.val (fun a r => ite_eq_right (fun t : j.val = a => no (t.symm ▸ r)))
  apply pos
  unfold faceInverse donorInverse resolventRow
  unfold f at e
  rw [e,zero_div]

theorem forcePayment {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (up : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (i : donors A F) (X p : F → ℝ)
    {m R s h L K ρ B T : ℝ} (mp : 0 < m) (mr : m ≤ R) (sp : 0 < s) (su : s ≤ 1)
    (hp : 0 < h) (sh : s*h ≤ R) (lp : 0 < L) (rp : 0 ≤ ρ)
    (xp : ∀ k, 0 ≤ X k) (bound : ∀ k, -log (L*(X k+h)) ≤ p k)
    (late : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k)*(log L-log s) ≤ T)
    (size : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k) ≤ K)
    (gain : ∀ j : donors A F, ReflTransGen (N.route A (donors A F)) i.val j.val →
      ρ * max 0 (N.donorPrice A (donors A F) u M n (terminalBill A F p) j.val + log R) ≤ B) :
    ρ * (m * Correction.reachableFees (N.faceInverse A F u M n) X
      (fun j => N.faceYield A F u M n j.val) T i m) ≤
      (Fintype.card (donors A F) : ℝ)*(m*B+ρ*(K*R)) := by
  have rp' := mp.trans_le mr
  have kp := (Finset.sum_nonneg (s := Finset.univ) fun k _ =>
    (yieldSupport c up ub n i.property k (N := N)).1).trans (size i)
  have bp := (mul_nonneg rp (le_max_left _ _)).trans (gain i .refl)
  unfold Correction.reachableFees
  rw [Finset.mul_sum,Finset.mul_sum,show (Fintype.card (donors A F) : ℝ)*(m*B+ρ*(K*R)) =
    ∑ _j : donors A F, (m*B+ρ*(K*R)) by simp [mul_add]]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  next a =>
    have g := gain j (inversePath c up ub n j i a.ne')
    rw [yieldBill c up ub n p _ j.property] at g
    have w := Correction.priceRefund mp mr sp su hp sh lp xp
      (fun k => (yieldSupport c up ub n j.property k (N := N)).1) bound (late j)
    refine (mul_le_mul_of_nonneg_left w rp).trans ?_
    rw [mul_add, mul_left_comm ρ m]
    exact add_le_add (mul_le_mul_of_nonneg_left g mp.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (size j) rp'.le) rp)
  rw [mul_zero,mul_zero]
  exact add_nonneg (mul_nonneg mp.le bp) (mul_nonneg rp (mul_nonneg kp rp'.le))

end SpatialBarrier.Network

end

/-! ### LinkForcing -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem linkForcing {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (up : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (i : donors A F) (X p : F → ℝ)
    {m R s h L K ρ T : ℝ} (mp : 0 < m) (mr : m ≤ R) (sp : 0 < s) (su : s ≤ 1)
    (hp : 0 < h) (sh : s*h ≤ R) (lp : 0 < L) (rp : 0 ≤ ρ)
    (xp : ∀ k, 0 ≤ X k) (bound : ∀ k, -log (L*(X k+h)) ≤ p k)
    (late : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k)*(log L-log s) ≤ T)
    (size : ∀ j : donors A F, (∑ k, N.faceYield A F u M n j.val k) ≤ K)
    {a r : S → ℕ} {C U : ℝ} (b : N.linked A r a)
    (hi : 0 < a i.val)
    (pos : ∀ i, 0 < u i) (rh : R ≤ h)
    (xt : ∀ i ∈ A, u i+h ≤ U) (tp : 0 ≤ U) (tu : U ≤ 1)
    (supp : ∀ i, i ∉ A → a i = 0) (th : U*h ≤ 3*R)
    (mass : 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A u) a ≤ R)
    (z : N.ShareBaseline A (donors A F) (N.linkPrice A r u R h)
      (N.donorPrice A (donors A F) u M n (terminalBill A F p)) ρ C) :
    ρ * (m * Correction.reachableFees (N.faceInverse A F u M n) X
      (fun j => N.faceYield A F u M n j.val) T i m) ≤
      (Fintype.card (donors A F) : ℝ)*(m*(charge a
        (N.donorPrice A (donors A F) u M n (terminalBill A F p)) +
        ((∑ k, (a k : ℝ))*C + log 4 + log (productFactor a 1)) + log R)+ρ*(K*R)) := by
  refine forcePayment c up ub n i X p mp mr sp su hp sh lp rp xp bound late size ?_
  intro j path
  have g := (linkPayment z pos (mp.trans_le mr) rh rp b xt tp tu supp ⟨_,hi⟩ th mass).2
    _ hi _ (Finset.mem_filter.mp j.property).1 path _ (.inl rfl)
  linarith only [g]

end SpatialBarrier.Network

end

/-! ### ReactionPayment -/

section

open Real
namespace SpatialBarrier.Network

variable {I : Type*} [Fintype I] {ρ K R m G P Q L H : ℝ}

theorem reactionPayment (indices : Finset I) (w : I → ℝ)
    (mp : 0 ≤ m) (rp : 0 ≤ R) (kp : 0 ≤ K) (pp : 0 ≤ ρ) (gp : 0 ≤ G)
    (target : -log R + ρ*G ≤ P+L)
    (source : m*(Q+log R) ≤ H)
    (paid : ∀ i ∈ indices, ρ*(m*w i) ≤
      (Fintype.card I : ℝ)*(m*(P+L+log R)+ρ*(K*R))) :
    ρ*(m*G + ∑ i ∈ indices, m*w i) ≤
      (1+(Fintype.card I : ℝ)^2)*(m*(P-Q)+m*L+H+ρ*(K*R)) := by
  let B := m*(P+L+log R)+ρ*(K*R)
  have g : ρ*(m*G) ≤ B := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left target mp,mul_nonneg pp (mul_nonneg kp rp)]
  have bp := (mul_nonneg pp (mul_nonneg mp gp)).trans g
  have t : ρ*(∑ i ∈ indices, m*w i) ≤ (Fintype.card I : ℝ)^2*B := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum paid).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ indices))
      (mul_nonneg (Nat.cast_nonneg _) bp)
  rw [mul_add]
  refine (add_le_add g t).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_left (by unfold B; linarith only [source]) (by positivity)

end SpatialBarrier.Network

end

/-! ### ProxyFloor -/

section

open Real MeasureTheory Filter Topology Metric
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem ValidPrice.proxyFloor (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (x : Fin n → ℝ) (k : Fin n) (C d z : ℝ), x ∈ positiveCone (Fin n) →
      0 ≤ C → 0 < d → 0 ≤ z → ‖x‖ ≤ ρ+z → x k ≤ C*d+z →
      -log d-L-C-A*z/d ≤ ScaleData.slopeField G k x := by
  obtain ⟨r,rp,q⟩ := Metric.eventually_nhds_iff.mp g.near
  refine ⟨r/2,1+2/r,by positivity,by positivity,?_⟩
  intro x k C d z xp cp dp zp b l
  by_cases e : ‖x‖ < r
  · have h := (abs_le.mp (((q (y := x) (by rwa [dist_zero_right])) xp).2.2 k)).1
    have j := log_le_sub_one_of_pos (div_pos (xp k) dp)
    rw [log_div (xp k).ne' dp.ne'] at j
    have m : x k/d ≤ C+z/d := by
      rw [div_le_iff₀ dp,add_mul,div_mul_cancel₀ _ dp.ne']
      exact l
    have u : z/d ≤ (1+2/r)*z/d :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left zp (by
        exact le_add_of_nonneg_right (by positivity))) dp.le
    linarith
  have p : 0 ≤ ScaleData.slopeField G k x := (((g.ray.2 x xp).2).1 k).1
  have h : 1 ≤ 2/r*z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ rp]
    linarith [le_of_not_gt e]
  have j := log_le_sub_one_of_pos (one_div_pos.mpr dp)
  rw [one_div,log_inv,← one_div] at j
  have m : 1/d ≤ (1+2/r)*z/d := div_le_div_of_nonneg_right (by rw [add_mul]; linarith) dp.le
  linarith [g.lp]

theorem proxyMean {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F Z : X → ℝ) {L C d A : ℝ} (dp : 0 < d) (ap : 0 ≤ A)
    (fi : Integrable F μ) (zi : Integrable Z μ) (small : (∫ x, Z x ∂μ) ≤ C*d)
    (lower : ∀ x, -log d-L-C-A*Z x/d ≤ F x) :
    -log d-L-C-A*C ≤ ∫ x, F x ∂μ := by
  have h := integral_mono ((integrable_const _).sub ((zi.const_mul A).div_const d)) fi lower
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) ((zi.const_mul A).div_const d),integral_const,
    probReal_univ,one_smul,integral_div,integral_const_mul] at h
  refine le_trans (sub_le_sub_left ?_ _) h
  rw [div_le_iff₀ dp,mul_assoc]
  exact mul_le_mul_of_nonneg_left small ap

end SpatialBarrier.Frame

end

/-! ### JumpProxy -/

section

open Real MeasureTheory Filter
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι]

theorem ValidPrice.jumpProxy (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (x : Fin n → ℝ) (k : Fin n) (C d : ℝ) (slot : ι → Fin n)
        (r : ι → ℝ≥0) (j : ι → ℝ), x ∈ positiveCone (Fin n) →
      0 ≤ C → 0 < d → ‖x‖ ≤ ρ → x k ≤ C*d → (∀ i, 0 ≤ j i) →
      (∑ i, (r i : ℝ)*j i) ≤ C*d →
      -log d-L-C-A*C ≤
        ∫ m, ScaleData.slopeField G k (jumpPoint x slot 0 j m) ∂countsLaw r := by
  obtain ⟨ρ,A,rp,ap,low⟩ := g.proxyFloor
  refine ⟨ρ,A,rp,ap,?_⟩
  intro x k C d slot r j xp cp dp small b jp cost
  let Y := jumpPoint x slot 0 j
  let Z := fun m : ι → ℕ => ∑ i, (m i : ℝ)*j i
  have h (m) : x ≤ Y m := jumpLower _ _ (fun _ => le_rfl) jp m
  have yp (m) : Y m ∈ positiveCone (Fin n) := fun i => (xp i).trans_le (h m i)
  have hi (i) : Integrable (fun m : ι → ℕ => (m i : ℝ)*j i) (countsLaw r) :=
    (countInt r i).mul_const _
  have zi : Integrable Z (countsLaw r) := integrable_finsetSum _ fun i _ => hi i
  have zc : (∫ m, Z m ∂countsLaw r) ≤ C*d := by
    unfold Z
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simpa only [integral_mul_const,countsLaw,countMean] using! cost
  refine proxyMean (countsLaw r) (fun m => ScaleData.slopeField G k (Y m)) Z dp ap ?_ zi zc ?_
  · refine (integrable_const (L+2-log (min (x k) 1))).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun m => ?_)
    have q := (g.ray.2 _ (yp m)).2
    rw [Real.norm_eq_abs,ScaleData.slopeField,abs_of_nonneg (q.1 k).1]
    exact q.above (lt_min (xp k) one_pos) (min_le_right _ _) k
      ((min_le_left _ _).trans (h m k))
  intro m
  have pos (i) := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m i)) (jp i)
  have zp : 0 ≤ Z m := Finset.sum_nonneg fun i _ => pos i
  have le (l) : Y m l ≤ x l+Z m := by
    simp only [Y,jumpPoint,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Z]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    rw [Pi.single_apply]
    split <;> simp [pos i]
  apply low _ _ _ _ _ (yp m) cp dp zp _ ((le k).trans (add_le_add_left b _))
  refine (pi_norm_le_iff_of_nonneg (add_nonneg rp.le zp)).mpr fun i => ?_
  rw [Real.norm_eq_abs,abs_of_pos (yp m i)]
  exact (le i).trans (add_le_add_left (((le_abs_self _).trans (norm_le_pi_norm x i)).trans small) _)

end SpatialBarrier.Frame

end

/-! ### ScaleProxy -/

section

open Real MeasureTheory
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι]

noncomputable def ScaleData.anchorInput (S : ScaleData n ι) (a : ℝ) :=
  jumpPoint S.x S.slot (S.z a) 0 0

theorem ScaleData.anchorJump (S : ScaleData n ι) (a : ℝ) (v : Fin n → ℝ) (m : ι → ℕ) :
    jumpPoint (S.anchorInput a+v) S.slot 0 (S.j a) m =
      jumpPoint S.x S.slot (S.z a) (S.j a) m + v := by
  simp only [anchorInput,jumpPoint,Pi.zero_apply,Nat.cast_zero,mul_zero,add_zero,
    zero_add,add_smul,Finset.sum_add_distrib]
  abel

theorem ScaleData.anchorLower (S : ScaleData n ι) {a : ℝ} (ap : 0 < a) :
    S.x ≤ S.anchorInput a := by
  apply jumpLower _ _ _ (fun _ => le_rfl)
  intro i
  exact mul_nonneg (S.wp _) (le_min
    (le_min (S.bp i) (mul_nonneg ((S.kp i).trans (S.big i).le) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (S.kp _) (S.pos _).le) ap.le))

theorem ValidPrice.scaleProxy (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (S : ScaleData n ι) (k : Fin n) (C B d a : ℝ) (v : Fin n → ℝ),
      0 ≤ C → 0 < d → 0 < a → 0 ≤ v →
      ‖S.anchorInput a+v‖ ≤ ρ → (S.anchorInput a+v) k ≤ C*d →
      0 ≤ B → (∑ i, S.w i)*B ≤ C → (∀ i, 0 < S.j a i → S.b i ≤ B*d) →
      -log d-L-C-A*C ≤
        ∫ m, ScaleData.slopeField G k (jumpPoint S.x S.slot (S.z a) (S.j a) m + v)
          ∂countsLaw (S.r a) := by
  obtain ⟨ρ,A,rp,ap,h⟩ := g.jumpProxy (ι := ι)
  refine ⟨ρ,A,rp,ap,?_⟩
  intro S k C B d a v cp dp pa vp small b bp budget active
  have xp : S.anchorInput a+v ∈ positiveCone (Fin n) :=
    fun i => (S.pos i).trans_le ((S.anchorLower pa i).trans (le_add_of_nonneg_right (vp i)))
  have jp (i) : 0 ≤ S.j a i := div_nonneg
    (sub_nonneg.mpr (min_le_left _ _)) (mul_pos (S.pp _) pa).le
  simp_rw [← S.anchorJump]
  apply h _ _ _ _ _ _ _ xp cp dp small b jp
  refine le_trans (b := ∑ i, S.w i*(B*d)) (Finset.sum_le_sum fun i _ => ?_) ?_
  · rcases (jp i).eq_or_lt with e|e
    · rw [← e,mul_zero]
      exact mul_nonneg (S.wp _) (mul_nonneg bp dp.le)
    have cons : S.z a i + (S.r a i : ℝ)*S.j a i = S.w i*fullCap (S.B i) (S.b i) a :=
      capConservation pa (S.pp _) (S.wp _)
    have z : 0 ≤ S.z a i := mul_nonneg (S.wp _) (le_min
      (le_min (S.bp i) (mul_nonneg ((S.kp i).trans (S.big i).le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (S.kp _) (S.pos _).le) pa.le))
    exact (le_add_of_nonneg_left z).trans (cons.trans_le
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (active i e)) (S.wp _)))
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right budget dp.le

end SpatialBarrier.Frame

end

/-! ### DemandProxy -/

section

open MeasureTheory Real Filter Set
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι]

theorem ScaleData.anchorUpper (S : ScaleData n ι) {a : ℝ} (ap : 0 < a)
    (budget : (∑ i, S.w i*(S.K i*a)) ≤ 1) (k : Fin n) : S.anchorInput a k ≤ 2*S.x k := by
  have z : S.anchorInput a k = S.x k + ∑ i, S.z a i*(Pi.single (S.slot i) 1 : Fin n → ℝ) k := by
    simp [anchorInput,jumpPoint,Finset.sum_apply]
  rw [z,two_mul]
  apply add_le_add le_rfl
  refine le_trans (b := ∑ i, S.w i*(S.K i*a)*S.x k) (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [Pi.single_apply]
    split
    next e =>
      rw [mul_one]
      subst k
      unfold ScaleData.z basePart
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (S.wp i)).trans ?_
      exact le_of_eq (by ring)
    rw [mul_zero]
    exact mul_nonneg (mul_nonneg (S.wp i) (mul_nonneg (S.kp i) ap.le)) (S.pos k).le
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (S.pos _).le budget

theorem ValidPrice.demandProxy (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (S : ScaleData n ι) (i : ι) (I : Finset (Fin n)) (C B d t p : ℝ),
      0 ≤ C → 0 < d → 0 < t → 0 ≤ p → p ≤ S.B i*t^2 → p ≤ d*(S.P i*t) →
      0 ≤ B → (∑ j, S.w j)*B ≤ 2*C+1 → (∀ k, 2*S.x k+d ≤ ρ) →
      S.x (S.slot i) ≤ C*d → (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 →
      (∀ j, S.b j ≤ S.K j*t*S.x (S.slot j)/2+B*d/2) →
      -log d + 4*(-log t)*(if S.slot i ∈ I then 1 else 0)-L-(2*C+1)-A*(2*C+1) ≤
        S.demand G I i t p := by
  obtain ⟨ρ,A,rp,ap,h⟩ := g.scaleProxy (ι := ι)
  refine ⟨ρ,A,rp,ap,?_⟩
  intro S i I C B d t p cp dp tp pp cap budget bp wb small xk load act
  unfold ScaleData.demand
  refine le_trans (b := ∫ _ : ℝ, -log d + 4*(-log t)*(if S.slot i ∈ I then 1 else 0)-L-(2*C+1)-A*(2*C+1) ∂doubleLaw) (by simp) ?_
  refine integral_mono_ae (integrable_const _) (S.demandInt tp g.smooth g.ray I i p) ?_
  filter_upwards [doubleSupport] with r hr
  let a := r*t
  have u := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
  have pa : 0 < a := tp.trans u.1
  have opened : p ≤ S.B i*a^2 := cap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ tp.le u.1.le 2) ((S.kp i).trans (S.big i).le))
  let q := probe p a (S.x (S.slot i)) (S.K i) (S.P i)
  have qp : 0 ≤ q := div_nonneg (le_max_right _ _) (mul_pos (S.pp i) pa).le
  have qu : q ≤ d := by
    refine (div_le_iff₀ (mul_pos (S.pp i) pa)).mpr ?_
    exact (max_le (sub_le_self _ (mul_nonneg (mul_nonneg (S.kp i) pa.le)
      (S.pos _).le)) pp).trans (budget.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left u.1.le (S.pp i).le) dp.le))
  let v := q • (Pi.single (S.slot i) 1 : Fin n → ℝ)
  have vb (k) : v k ∈ Icc 0 d := by
    simp only [v,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    split <;> simp [qp,qu,dp.le]
  have base := S.anchorUpper pa ((Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u.2.le (S.kp j)) (S.wp j)).trans load)
  have norm : ‖S.anchorInput a+v‖ ≤ ρ := by
    refine (pi_norm_le_iff_of_nonneg rp.le).mpr fun k => ?_
    rw [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (add_nonneg ((S.pos k).le.trans (S.anchorLower pa k)) (vb k).1)]
    exact (add_le_add (base k) (vb k).2).trans (small k)
  have coord : (S.anchorInput a+v) (S.slot i) ≤ (2*C+1)*d := by
    rw [Pi.add_apply]
    linarith [base (S.slot i),(vb (S.slot i)).2]
  have cost (j) (e : 0 < S.j a j) : S.b j ≤ B*d := by
    have z : S.K j*S.x (S.slot j)*a < S.b j := by
      by_contra! bad
      have m : fullCap (S.B j) (S.b j) a ≤ S.K j*S.x (S.slot j)*a :=
        (min_le_left _ _).trans bad
      simp [ScaleData.j,jumpSize,shortCap,min_eq_left m] at e
    have l := mul_le_mul_of_nonneg_left u.1.le (mul_nonneg (S.kp j) (S.pos (S.slot j)).le)
    change S.K j*S.x (S.slot j)*t ≤ S.K j*S.x (S.slot j)*a at l
    linarith [act j]
  have lower := h S (S.slot i) (2*C+1) B d a v (by positivity) dp pa (fun k => (vb k).1)
    norm coord bp wb cost
  unfold ScaleData.demandAt
  rw [ite_eq_left opened]
  change _ ≤ S.offered G i p a + _
  change -log d-L-(2*C+1)-A*(2*C+1) ≤ S.offered G i p a at lower
  linarith

end SpatialBarrier.Frame

end

/-! ### DonorDemand -/

section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D A p : ℝ}

theorem demandZero (tp : 0 < t) (i : ι) (I : Finset (Fin n)) (G : (Fin n → ℝ) → ℝ)
    (h : S.B i*(2*t)^2 ≤ p) : S.demand G I i t p = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [doubleSupport] with r hr
  have v := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
  have w := (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ v.2 (tp.trans v.1).le (by norm_num : (2:ℕ) ≠ 0))
    ((S.kp i).trans_lt (S.big i))).trans_le h
  exact ite_eq_right (not_le.mpr w)

variable [DecidableEq ι]

theorem offeredEq (i : ι) (G : (Fin n → ℝ) → ℝ) (h : S.b i ≤ S.B i*a^2) :
    S.offered G i (S.b i) a = S.movedPrice G a S.x S.b i := by
  have e : probe (S.b i) a (S.x (S.slot i)) (S.K i) (S.P i) = S.sizeAt a S.x S.b i := by
    unfold probe sizeAt jumpSize shortCap fullCap
    rw [min_eq_left h,show S.K i*a*S.x (S.slot i) = S.K i*S.x (S.slot i)*a by ring]
    congr 1
    rcases le_total (S.b i) (S.K i*S.x (S.slot i)*a) with l|l
    · rw [min_eq_left l,sub_self,max_eq_right (sub_nonpos.mpr l)]
    rw [min_eq_right l,max_eq_left (sub_nonneg.mpr l)]
  have w (m : ι → ℕ) : S.cloud a S.x S.b (m + Pi.single i 1) =
      stepPoint (S.cloud a S.x S.b m) (S.slot i) (S.sizeAt a S.x S.b i) := jumpShift _ _ _ _ _ _
  simp only [offered,shiftedPrice,movedPrice,priceAt,w,e]

theorem donorDemand (tp : 0 < t) (i : ι) (I : Finset (Fin n)) (bp : 0 < S.b i)
    (s : SupportsCone G) (c : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (bound : ∀ v, |G v| ≤ A) :
    HasDerivAt (S.donorStep G I t i) (S.w i*S.demand G I i t (S.b i)) 0 := by
  let f := fun r : ℝ => if S.b i ≤ S.B i*(r*t)^2 then (1:ℝ) else 0
  let b := 4*(-log t)*(if S.slot i ∈ I then S.w i else 0)
  have ms : MeasurableSet {r : ℝ | S.b i ≤ S.B i*(r*t)^2} :=
    measurableSet_le measurable_const (by fun_prop)
  have j : Integrable f doubleLaw := (integrable_const 1).indicator ms
  have e : (fun r => S.donorSlope G (r*t) S.x S.b i) =
      fun r => S.w i*S.demandAt G I i t (S.b i) (r*t) - b*f r := by
    ext r
    unfold donorSlope demandAt b f
    by_cases h : S.b i ≤ S.B i*(r*t)^2
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,S.offeredEq i G h]
      split <;> ring
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,mul_zero,mul_zero,sub_zero]
  have a := S.donorNumerator tp i I bp s c g bound
  unfold donorMean at a
  rw [e,integral_sub ((S.demandInt tp c g I i _).const_mul _) (j.const_mul _),
    integral_const_mul,integral_const_mul] at a
  convert! a using 1
  change S.w i*S.demand G I i t (S.b i) = S.w i*S.demand G I i t (S.b i) -
    b*capGate (S.B i) (S.b i) t + _
  unfold b
  split <;> ring

end SpatialBarrier.Frame.ScaleData

end

/-! ### RowDemand -/

section

open Real Set MeasureTheory
open scoped ContDiff
namespace SpatialBarrier

theorem scaledProbe {d : ℝ} (dp : 0 < d) (p a y K P : ℝ) :
    probe (d*p) a y (d*K) (d*P) = probe p a y K P := by
  unfold probe
  rw [mul_assoc d K, mul_assoc d, mul_assoc d P, ← mul_sub, ← show d*max (p-K*a*y) 0 = max (d*(p-K*a*y)) 0 by
    rw [mul_max_of_nonneg _ _ dp.le,mul_zero]]
  field_simp

theorem scaledPrimitive {D : ℝ → ℝ} {d : ℝ} (dp : 0 < d) (b : ℝ) :
    d*pricePrimitive (fun v => D (d*v)) (b/d) = pricePrimitive D b := by
  unfold pricePrimitive
  rw [intervalIntegral.integral_comp_mul_left D dp.ne',mul_zero,mul_div_cancel₀ _ dp.ne',
    smul_eq_mul,mul_inv_cancel_left₀ dp.ne']

namespace Frame.ScaleData
variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D B K P d : ℝ}

def InRow (i : ι) (k : Fin n) (B K P d : ℝ) :=
  0 < d ∧ S.slot i = k ∧ S.B i = d*B ∧ S.K i = d*K ∧ S.P i = d*P

noncomputable def rowDemand (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (k : Fin n) (B K P t v : ℝ) :=
  ∫ r, if v ≤ B*(r*t)^2 then S.shiftedPrice G (r*t) S.x S.b k
    (probe v (r*t) (S.x k) K P) + 4*(-log t)*(if k ∈ I then 1 else 0) else 0 ∂doubleLaw

theorem demandRow (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    {i : ι} {k : Fin n} (h : S.InRow i k B K P d) (t v : ℝ) :
    S.demand G I i t (d*v) = S.rowDemand G I k B K P t v := by
  obtain ⟨dp,e,u,w,z⟩ := h
  unfold demand demandAt offered rowDemand
  simp only [e,u,w,z,scaledProbe dp,mul_assoc d B,mul_le_mul_iff_right₀ dp]

theorem rowSupport (I : Finset (Fin n)) {i j : ι} {k : Fin n} {e : ℝ}
    (h : S.InRow i k B K P d) (w : S.InRow j k B K P e)
    (tp : 0 < t) (tu : t ≤ 1) (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G) :
    pricePrimitive (S.demand G I j t) (S.b j)/e ≤
      pricePrimitive (S.demand G I i t) (S.b i)/d +
      S.demand G I i t (S.b i)*(S.b j/e-S.b i/d) := by
  have a : Antitone (fun v => S.demand G I i t (d*v)) := fun _ _ l =>
    S.demandMono tp tu sm g s I i (mul_le_mul_of_nonneg_left l h.1.le)
  have z := priceSupport _ a (S.b i/d) (S.b j/e)
  have m : (fun v => S.demand G I j t (e*v)) = (fun v => S.demand G I i t (d*v)) := by
    ext v
    rw [S.demandRow G I w,S.demandRow G I h]
  rw [← scaledPrimitive w.1,← scaledPrimitive (D := S.demand G I i t) h.1,m,mul_div_cancel_left₀ _ w.1.ne',
    mul_div_cancel_left₀ _ h.1.ne']
  simp only [mul_div_cancel₀ _ h.1.ne'] at z
  exact z

noncomputable def reserve (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (i : ι) (t : ℝ) :=
  pricePrimitive (S.demand G I i t) (S.b i) - S.demand G I i t (S.b i)*S.b i

theorem rowBudget [DecidableEq ι] {α : Type*} [Fintype α]
    (I : Finset (Fin n)) {k : Fin n} (o : α → ι) (l T H : α → ℝ) (A : α → α → ℝ)
    (rows : ∀ i, S.InRow (o i) k B K P (l i)) (off : ∀ i j, i ≠ j → 0 ≤ A i j)
    (out : ∀ i, ∑ j, A i j*l j = -H i) (col : ∀ j, ∑ i, S.w (o i)*A i j = -T j)
    (tp : 0 < t) (tu : t ≤ 1) (bp : ∀ i, 0 < S.b (o i))
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G) {M : ℝ} (bound : ∀ v, |G v| ≤ M) :
    (∑ i, S.w (o i)*H i*(S.reserve G I (o i) t/l i)) ≤
      (∑ i, deriv (S.donorStep G I t (o i)) 0 * ∑ j, A i j*S.b (o j)) +
        ∑ j, T j*pricePrimitive (S.demand G I (o j) t) (S.b (o j)) := by
  have a := donorBudget A l (fun i => S.b (o i)/l i) (fun i => S.w (o i)) T H
    (fun i => pricePrimitive (S.demand G I (o i) t) (S.b (o i))/l i)
    (fun i => S.demand G I (o i) t (S.b (o i))) off (fun i => (rows i).1.le)
    (fun i => S.wp (o i)) out col (fun i j => S.rowSupport I (rows i) (rows j) tp tu sm g s)
  have eq (i) := (S.donorDemand tp (o i) I (bp i) s sm g bound).deriv
  have e (i) : l i*(S.b (o i)/l i) = S.b (o i) := mul_div_cancel₀ _ (rows i).1.ne'
  have j (i) : T i*l i*(pricePrimitive (S.demand G I (o i) t) (S.b (o i))/l i) =
      T i*pricePrimitive (S.demand G I (o i) t) (S.b (o i)) := by
    rw [mul_assoc,mul_div_cancel₀ _ (rows i).1.ne']
  simp only [e,j] at a
  simp only [eq,reserve,sub_div,mul_div_assoc]
  exact a

end Frame.ScaleData
end SpatialBarrier

end

/-! ### SelectedGap -/

section

open Real MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {a t L D : ℝ}

noncomputable def initialCap (t : ℝ) (i : ι) := S.K i*t*S.x (S.slot i)

omit [DecidableEq ι] in
theorem demandFlat (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (i : ι)
    (tp : 0 < t) (yt : S.x (S.slot i) ≤ t) (ta : t ≤ a) :
    S.demandAt G I i t (S.initialCap t i) a =
      S.meanPrice G a S.x S.b (S.slot i) + 4*(-log t)*(if S.slot i ∈ I then 1 else 0) := by
  have kp := S.kp i
  have ap := tp.trans_le ta
  have xp := S.pos (S.slot i)
  have l : S.initialCap t i ≤ S.K i*a*S.x (S.slot i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ta kp) xp.le
  have h : S.initialCap t i ≤ S.B i*a^2 := by
    apply l.trans
    rw [sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (S.big i).le ap.le) (yt.trans ta)
      xp.le (mul_nonneg (kp.trans (S.big i).le) ap.le)
  simp only [demandAt,ite_eq_left h,offered,probe,max_eq_right (sub_nonpos.mpr l),zero_div,
    shiftedPrice,stepPoint,zero_smul,add_zero,meanPrice,priceAt]

theorem gapAt (I : Finset (Fin n)) (i : ι) (tp : 0 < t) (tu : t ≤ 1)
    (yt : S.x (S.slot i) ≤ t) (ta : t ≤ a) (g : RayControl G L D) (s : SupportsCone G) :
    S.meanPrice G a S.x S.b (S.slot i)-S.movedPrice G a S.x S.b i ≤
      S.demandAt G I i t (S.initialCap t i) a - S.demandAt G I i t (S.b i) a := by
  rw [S.demandFlat G I i tp yt ta,demandAt]
  by_cases l : S.b i ≤ S.B i*a^2
  · rw [ite_eq_left l,S.offeredEq i G l]
    exact le_of_eq (by ring)
  rw [ite_eq_right l]
  have j := (S.movedRange (tp.trans_le ta) S.pos S.bp g s i).1
  have z : 0 ≤ 4*(-log t)*(if S.slot i ∈ I then (1:ℝ) else 0) :=
    mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr (log_nonpos tp.le tu)))
      (by split <;> norm_num)
  linarith only [j,z]

noncomputable def gapCost (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (i : ι)
    (t a : ℝ) :=
  2*S.w i*S.initialCap t i*
    (S.demandAt G I i t (S.initialCap t i) a - S.demandAt G I i t (S.b i) a)

theorem selectedGap (I : Finset (Fin n)) (k : Fin n) (tp : 0 < t) (tu : t ≤ 1)
    (yt : ∀ i, S.x (S.slot i) ≤ t) (ta : a ∈ Icc t (2*t))
    (g : RayControl G L D) (s : SupportsCone G) :
    S.x k*(S.ownSlope G a S.x S.b k - S.meanPrice G a S.x S.b k) ≤
      ∑ i, S.gapCost G I i t a := by
  rw [ownSlope,add_sub_cancel_left,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e := S.gapAt I i tp tu (yt i) ta.1 g s
  have j := sub_nonneg.mpr (S.movedRange (tp.trans_le ta.1) S.pos S.bp g s i).2.1
  have w := S.wp i
  have p := S.kp i
  have xp := S.pos (S.slot i)
  have h : 0 ≤ S.initialCap t i := by unfold initialCap; positivity
  unfold gapCost
  by_cases l : S.slot i = k
  · subst k
    rw [Pi.single_eq_same,one_mul]
    have v : S.x (S.slot i)*(S.w i*S.K i*a) ≤ 2*S.w i*S.initialCap t i := by
      unfold initialCap
      linarith only [mul_le_mul_of_nonneg_left ta.2
        (show 0 ≤ S.x (S.slot i)*(S.w i*S.K i) by positivity)]
    rw [← mul_assoc]
    exact mul_le_mul v e j (by positivity)
  rw [Pi.single_eq_of_ne l,zero_mul,mul_zero]
  exact mul_nonneg (by positivity) (j.trans e)

end SpatialBarrier.Frame.ScaleData

end

/-! ### OutputReserve -/

section

open Real MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {t L D : ℝ}

theorem terminalReserve (I : Finset (Fin n)) (k : Fin n) (tp : 0 < t) (tu : t ≤ 1)
    (yt : ∀ i, S.x (S.slot i) ≤ t)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G) :
    S.x k*(S.ownMean G k t -
      ∫ r, S.meanPrice G (r*t) S.x S.b k ∂doubleLaw) ≤
      ∑ i, 2*S.w i*S.reserve G I i t := by
  have m : t ∈ scaleBand t := mem_of_mem_nhds (bandMem tp)
  have h := windowInt doubleSupport tp ((S.ownContinuous sm g k).mono
    (fun _ w => tp.trans_le w.1)) m
  have j : Integrable (fun r => S.meanPrice G (r*t) S.x S.b k) doubleLaw :=
    windowInt doubleSupport tp ((S.meanContinuous sm g k id).mono
      (fun _ w => tp.trans_le w.1)) m
  have e (i) := S.demandInt tp sm g I i
  let f := fun i (r : ℝ) => S.gapCost G I i t (r*t)
  have w (i) (_ : i ∈ Finset.univ) : Integrable (f i) doubleLaw :=
    ((e i (S.initialCap t i)).sub (e i (S.b i))).const_mul _
  have l := integral_mono_ae ((h.sub j).const_mul (S.x k)) (integrable_finsetSum _ w)
    (doubleSupport.mono fun r hr =>
      S.selectedGap I k tp tu yt (Ioo_subset_Icc_self (windowScale tp hr m)) g s)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub h j,integral_finsetSum _ w] at l
  refine l.trans (Finset.sum_le_sum fun i _ => ?_)
  unfold f gapCost
  rw [integral_const_mul,integral_sub (e i _) (e i _),mul_assoc (2*S.w i)]
  have z := reservePositivePart _ (S.demandMono tp tu sm g s I i) (S.b i) (S.initialCap t i)
  have p : 0 ≤ S.initialCap t i :=
    mul_nonneg (mul_nonneg (S.kp i) tp.le) (S.pos _).le
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_max_left _ _) p).trans z)
    (mul_nonneg (by norm_num) (S.wp i))

omit [DecidableEq ι] in
theorem incomingReserve (I : Finset (Fin n)) (i : ι) (tp : 0 < t) (tu : t ≤ 1)
    (sm : ∀ v ∈ positiveCone (Fin n), ContDiffAt ℝ ∞ G v)
    (g : RayControl G L D) (s : SupportsCone G) {q m : ℝ} (qp : 0 < q) :
    m*(S.demand G I i t (min (S.b i) (q*m)) - S.demand G I i t (S.b i)) ≤
      S.reserve G I i t/q := by
  have f := S.demandMono tp tu sm g s I i
  have a := reservePositivePart _ f (S.b i) (q*m)
  have e : S.demand G I i t (min (S.b i) (q*m)) - S.demand G I i t (S.b i) =
      max (S.demand G I i t (q*m)-S.demand G I i t (S.b i)) 0 := by
    rcases le_total (S.b i) (q*m) with l | l
    · rw [min_eq_left l,sub_self,max_eq_right (sub_nonpos.mpr (f l))]
    rw [min_eq_right l,max_eq_left (sub_nonneg.mpr (f l))]
  rw [le_div_iff₀ qp,e,mul_comm _ q,← mul_assoc]
  exact a

end SpatialBarrier.Frame.ScaleData

end

/-! ### TerminalProxy -/

section

open Real MeasureTheory Filter Set
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def ScaleData.terminalMean (S : ScaleData n ι) (G : (Fin n → ℝ) → ℝ)
    (k : Fin n) (t : ℝ) := ∫ r, S.meanPrice G (r*t) S.x S.b k ∂doubleLaw

theorem ValidPrice.terminalProxy (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (S : ScaleData n ι) (k : Fin n) (C B d t : ℝ),
      0 ≤ C → 0 < d → 0 < t → 0 ≤ B → (∑ j, S.w j)*B ≤ 2*C+1 →
      (∀ j, 2*S.x j ≤ ρ) → S.x k ≤ C*d → (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 →
      (∀ j, S.b j ≤ S.K j*t*S.x (S.slot j)/2+B*d/2) →
      -log d-L-(2*C+1)-A*(2*C+1) ≤ S.terminalMean G k t ∧
      S.terminalMean G k t ≤ L+2-log (min (S.x k) 1) ∧
      S.terminalMean G k t ≤ S.ownMean G k t := by
  obtain ⟨ρ,A,rp,ap,h⟩ := g.scaleProxy (ι := ι)
  refine ⟨ρ,A,rp,ap,?_⟩
  intro S k C B d t cp dp tp bp wb small xk load act
  have mt := mem_of_mem_nhds (bandMem tp)
  have j : Integrable (fun r => S.meanPrice G (r*t) S.x S.b k) doubleLaw :=
    windowInt doubleSupport tp ((S.meanContinuous g.smooth g.ray k id).mono
      (fun _ w => tp.trans_le w.1)) mt
  have o := windowInt doubleSupport tp ((S.ownContinuous g.smooth g.ray k).mono
    (fun _ w => tp.trans_le w.1)) mt
  unfold ScaleData.terminalMean ScaleData.ownMean
  refine ⟨?_,?_,?_⟩
  · refine le_trans (b := ∫ _ : ℝ, -log d-L-(2*C+1)-A*(2*C+1) ∂doubleLaw) (by simp)
      (integral_mono_ae (integrable_const _) j ?_)
    filter_upwards [doubleSupport] with r hr
    let a := r*t
    have u := windowScale tp hr mt
    have pa : 0 < a := tp.trans u.1
    have base := S.anchorUpper pa ((Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u.2.le (S.kp i)) (S.wp i)).trans load)
    have norm : ‖S.anchorInput a+0‖ ≤ ρ := by
      rw [add_zero]
      refine (pi_norm_le_iff_of_nonneg rp.le).mpr fun i => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg ((S.pos i).le.trans (S.anchorLower pa i))]
      exact (base i).trans (small i)
    have coord : (S.anchorInput a+0) k ≤ (2*C+1)*d := by
      rw [add_zero]
      linarith [base k]
    have cost (j) (e : 0 < S.j a j) : S.b j ≤ B*d := by
      have z : S.K j*S.x (S.slot j)*a < S.b j := by
        by_contra! bad
        have m : fullCap (S.B j) (S.b j) a ≤ S.K j*S.x (S.slot j)*a :=
          (min_le_left _ _).trans bad
        simp [ScaleData.j,jumpSize,shortCap,min_eq_left m] at e
      have l := mul_le_mul_of_nonneg_left u.1.le (mul_nonneg (S.kp j) (S.pos (S.slot j)).le)
      change S.K j*S.x (S.slot j)*t ≤ S.K j*S.x (S.slot j)*a at l
      linarith [act j]
    have lower := h S k (2*C+1) B d a 0 (by positivity) dp pa le_rfl norm coord bp wb cost
    simp only [add_zero] at lower
    exact lower
  · refine le_trans (integral_mono_ae j (integrable_const (L+2-log (min (S.x k) 1))) ?_) (by simp)
    filter_upwards [doubleSupport] with r hr
    have pa := tp.trans (windowScale tp hr mt).1
    have p := S.priceRange pa S.pos S.bp g.ray k
    exact le_trans (integral_mono (countBounded (fun m => (abs_of_nonneg (p m).1).trans_le (p m).2))
      (integrable_const _) (fun m => (p m).2)) (by simp)
  refine integral_mono_ae j o ?_
  filter_upwards [doubleSupport] with r hr
  have pa := tp.trans (windowScale tp hr mt).1
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (mul_nonneg (mul_nonneg
    (mul_nonneg (S.wp _) (S.kp _)) pa.le) (sub_nonneg.mpr
      (S.movedRange pa S.pos S.bp g.ray g.support i).2.1))
  simp [Pi.single_apply]
  split <;> norm_num

end SpatialBarrier.Frame

end

/-! ### DonorPair -/

section

open Real MeasureTheory
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def localPrice (I : Finset (Fin n)) (k : Fin n) (d t : ℝ) :=
  -log d + 4*(-log t)*(if k ∈ I then 1 else 0)

theorem ValidPrice.donorPair (g : ValidPrice G L D H M) :
    ∃ ρ A : ℝ, 0 < ρ ∧ 0 ≤ A ∧
      ∀ (S : ScaleData n ι) (i : ι) (I : Finset (Fin n)) (C B d t q m : ℝ),
      0 ≤ C → 0 < d → 0 < t → t ≤ 1 → 0 < q → 0 ≤ m →
      q*m ≤ S.B i*t^2 → q*m ≤ d*(S.P i*t) → 0 < S.b i →
      0 ≤ B → (∑ j, S.w j)*B ≤ 2*C+1 → (∀ k, 2*S.x k+d ≤ ρ) →
      S.x (S.slot i) ≤ C*d → (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 →
      (∀ j, S.b j ≤ S.K j*t*S.x (S.slot j)/2+B*d/2) →
      let F := deriv (S.donorStep G I t i) 0
      let p := localPrice I (S.slot i) d t
      S.w i*(m*(p-L-(2*C+1)-A*(2*C+1))-S.reserve G I i t/q) ≤ m*F ∧
      ∀ v R : ℝ, 0 < v → v ≤ 1 → 0 ≤ R → d ≤ 1 →
        S.K i*(2*t) ≤ 1 → S.P i*(2*t) ≤ 1 →
        v ≤ (S.x (S.slot i)+S.b i)/2 → m*d ≤ v*(C*m+R) →
        m*F ≤ S.w i*(m*(p+L+2+C)+R) := by
  obtain ⟨ρ,A,rp,ap,h⟩ := g.demandProxy (ι := ι)
  refine ⟨ρ,A,rp,ap,?_⟩
  intro S i I C B d t q m cp dp tp tu qp mp cap load bp b w small xk c act F p
  have z (v) : |G v| ≤ M := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  constructor
  · have j := h S i I C B d t (min (S.b i) (q*m)) cp dp tp
      (le_min bp.le (mul_nonneg qp.le mp)) ((min_le_right _ _).trans cap)
      ((min_le_right _ _).trans load) b w small xk c act
    have r := S.incomingReserve I i tp tu g.smooth g.ray g.support (m := m) qp
    have eq : F = S.w i*S.demand G I i t (S.b i) :=
      (S.donorDemand tp i I bp g.support g.smooth g.ray z).deriv
    rw [eq,mul_left_comm m]
    apply mul_le_mul_of_nonneg_left _ (S.wp i)
    unfold p localPrice
    linarith only [r,mul_le_mul_of_nonneg_left j mp]
  intro v R vp vu rp du ka pa low b
  have eq : F = S.donorBase G I i t := (S.donorNumerator tp i I bp g.support g.smooth g.ray z).deriv
  rw [eq]
  simpa [p,localPrice,mul_ite] using! S.donorLoss tp tu i I ka pa g.ray mp dp du vp vu g.lp cp rp low b

end SpatialBarrier.Frame

end

/-! ### TerminalBaseline -/

section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {r : S → ℕ}
    {q : S → ℝ} {m : ℕ}

theorem Balanced.linkMark (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (high : 2 ≤ ∑ j ∈ A, r j) (k : F) (a : A) (b : a ∈ k.val)
    (path : N.linked A r (unitCount a.val)) : ∃ j ∈ k.val, N.Marked A j.val := by
  by_contra! no
  have stay (x) (t : N.linked A (unitCount a.val) x) : x ∈ singletonSet A k.val := by
    induction t with
    | refl => exact ⟨a,b,rfl⟩
    | tail _ e ih => exact terminalClosed (fam.1 _ k.property) no _ _ ih e
  obtain ⟨j,_,eq⟩ := stay r (h.linkSymm path)
  simp [eq,unitCount,Pi.single_apply,j.property] at high

theorem Balanced.terminalBaseline (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (high : 2 ≤ ∑ j ∈ A, r j) (e : Fin m ≃ ↥F) (I : Finset (Fin m))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) → e.symm k ∈ I)
    (u : S → ℝ) (Z : F → ℝ) {R h s L : ℝ}
    (up : ∀ i, 0 < u i) (zp : ∀ k, 0 ≤ Z k)
    (hp : 0 < h) (sp : 0 < s) (su : s ≤ 1) (sh : s*h ≤ R) (lp : 0 ≤ L)
    (x : ∀ k : F, ∀ j ∈ k.val, Z k ≤ L*(u j.val+h))
    (y : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) → Z k ≤ L*h)
    (i : S) (a : i ∉ donors A F) :
    exp (-terminalBill A F (fun k => localPrice I (e.symm k) (Z k+h) s) i) ≤
      (L+1)*missingPart A (N.linkMass A r u R h) i := by
  classical
  by_cases b : i ∈ A
  · have t : ∃ k : F, ∃ j ∈ k.val, Subtype.val j = i := by
      by_contra! w
      exact a (Finset.mem_filter.mpr ⟨b,w⟩)
    obtain ⟨k,j,mj,rfl⟩ := t
    simp [terminalBill,tagOne fam j k mj,ite_mul,missingPart,j.property]
    have p := add_pos_of_nonneg_of_pos (zp k) hp
    by_cases path : N.linked A r (unitCount j.val)
    · have w := g.linkMark fam high k j mj path
      rw [linkMass,ite_eq_left path,localPrice,ite_eq_left (mark k w),mul_one,
        show -(-log (Z k+h)+4*(-log s)) = log (Z k+h)+(4:ℕ)*log s by push_cast; ring,
        exp_add,exp_log p,Real.exp_nat_mul,exp_log sp]
      have l : s^4 ≤ s := pow_le_of_le_one sp.le su (by decide)
      calc
        _ ≤ (L+1)*h*s := mul_le_mul (by linarith only [y k w]) l (by positivity) (by positivity)
        _ ≤ _ := by rw [mul_assoc,mul_comm h];exact mul_le_mul_of_nonneg_left sh (by positivity)
    rw [linkMass,ite_eq_right path]
    have price : -localPrice I (e.symm k) (Z k+h) s ≤ log (Z k+h) := by
      unfold localPrice
      split <;> linarith only [log_nonpos sp.le su]
    exact (exp_le_exp.mpr price).trans ((exp_log p).trans_le
      (by linarith only [x k j mj,up j.val]))
  have z (k : F) : tag A F i k = 0 := by
    unfold tag
    apply ite_eq_right
    rintro ⟨j,_,rfl⟩
    exact b j.property
  simpa [terminalBill,z,missingPart,b] using! lp

end SpatialBarrier.Network

end

/-! ### TraceHighWeight -/

section

open Set
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X]
    {N : Network S E} {A : Finset S} {q : S → ℝ} {r : S → ℕ}

omit [Fintype X] in
theorem linkContinuous (f : X ≃ ↥(N.linkage A r)) :
    Continuous (N.linkRates A (linkPoint f)) := by
  classical
  have a : Continuous (residentPart A) := by
    apply continuous_pi
    intro i
    by_cases b : i ∈ A
    · simp only [residentPart,ite_eq_left b]
      exact continuous_const
    simp only [residentPart,ite_eq_right b]
    exact continuous_apply i
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [linkRates]
  refine continuous_finsetSum _ fun e _ => ?_
  by_cases z : projection A (N.src e) = linkPoint f j ∧ projection A (N.dst e) = linkPoint f i
  · simp only [ite_eq_left z,flux,monomial]
    fun_prop
  simp only [ite_eq_right z]
  exact continuous_const

theorem Balanced.linkUniform (h : N.Balanced q) (f : X ≃ ↥(N.linkage A r))
    (U : Set (S → ℝ)) (c : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ u ∈ U, ∃ statLaw : X → ℝ, (∑ i, statLaw i) = 1 ∧
      (∀ i, imbalance (N.linkRates A (linkPoint f) u) statLaw i = 0) ∧
      ∀ i, 0 < statLaw i ∧ statLaw i ≤ 1 ∧ 1 ≤ W * statLaw i := by
  classical
  let j := f.symm ⟨r,memLinkage.mpr .refl⟩
  let J := N.linkRates A (linkPoint f)
  let z := fun u => stationaryWeight (J u) j
  have hJ : Continuous J := linkContinuous f
  have strong (u) (b : u ∈ U) : StrongRates (J u) := h.linkStrong f (pos u b)
  have a (i : X) : ContinuousOn (fun u => (z u i)⁻¹) U := by
    intro u b
    have p := strong u b
    have t : ContinuousAt (fun P => ratePotential P j i j) (J u) :=
      (continuous_apply j).continuousAt.comp (p.potentialSmooth j i).continuousAt
    have v : ContinuousAt (fun y => z y i) u := t.comp hJ.continuousAt
    exact (v.inv₀ ((p.weightLaw j).1 i).ne').continuousWithinAt
  choose K bound using fun i => c.exists_bound_of_continuousOn (a i)
  have t := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (K i)
  refine ⟨1+∑ i, |K i|,le_add_of_nonneg_right t,?_⟩
  intro u b
  obtain ⟨l,m,d⟩ := (strong u b).weightLaw j
  refine ⟨z u,m,d,fun i => ⟨l i,
    (Finset.single_le_sum (fun a _ => (l a).le) (Finset.mem_univ i)).trans_eq m,?_⟩⟩
  have lp : 0 < z u i := l i
  rw [← div_le_iff₀ lp,one_div]
  exact (le_abs_self _).trans (((bound i u b).trans (le_abs_self _)).trans
    ((Finset.single_le_sum (fun a _ => abs_nonneg (K a)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)))

end SpatialBarrier.Network

end
