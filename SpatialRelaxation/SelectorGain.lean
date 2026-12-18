module

/- Adapted from spatial-global-attractor, Spatial/Part09.lean (Apache-2.0).
   The selector construction is isolated in SpatialBarrier, with local imports. -/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import SpatialRelaxation.SelectorTree
public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.SelectorPolicy

@[expose] public section

/-! ### ActiveSpeed -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S I G : Type*} [Fintype S] [Fintype I] [DecidableEq S] [Fintype G]
    {s : Finset S} {q L M u : S → ℝ} {N : Network S I} {i j : S}

def Priced (N : Network S I) (s : Finset S) (u : S → ℝ) (j : S)
    (X w : G → ℝ) (v : ℝ) :=
  ∃ V W : S → ℝ, V j = ∑ k, w k*log (X k+v) ∧
    ∀ l, missingPart s u l ≤ exp (V l) ∨ N.Unshifted s V W l

theorem activityControl (hq : ∀ k, 0 < q k) (lp : ∀ k, k ∉ s → 0 < L k)
    (mp : ∀ k, k ∉ s → 0 < M k) (hi : i ∈ s) (hj : j ∈ s)
    (path : ReflTransGen (N.Transfer s) i j) {B : ℝ} (bp : 0 ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (u : S → ℝ) (X w : G → ℝ) (v T : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ s → L k ≤ u k) → (∀ k, k ∉ s → u k ≤ M k) →
      (∀ k ∈ s, u k ≤ 1) → 0 < v →
      (u j ≤ B*N.dissipation u q ∨ N.Priced s u j X w v) →
      0 < Correction.score X w T v → u i ≤ H*(exp (-T)*v+N.dissipation u q) := by
  obtain ⟨A,ap,f⟩ := N.physicalPolicy hq lp mp
  obtain ⟨K,kp,g⟩ := N.boxExpansion hq lp mp (transferPath path)
  refine ⟨K*(A+B+1),by positivity,?_⟩
  intro y X w v T p l m sm vp z act
  have h := g y p l m sm
  rw [missingUnit y hi,missingUnit y hj] at h
  have d := N.entropyPositive hq p
  have t := mul_pos (exp_pos (-T)) vp
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ kp
  rcases z with e|⟨V,W,e,r⟩
  · linarith only [e,t,mul_nonneg ap (add_nonneg t.le d),mul_nonneg bp t.le]
  have a : V j < log v-T := by
    unfold Correction.score at act
    linarith only [act,e]
  have b := exp_le_exp.mpr a.le
  rw [sub_eq_add_neg,exp_add,exp_log vp,mul_comm v] at b
  linarith only [f y V W p l m sm r j hj,mul_le_mul_of_nonneg_left b ap,t,
    mul_nonneg bp (add_nonneg t.le d)]

omit [DecidableEq S] in
theorem activeSpeed (hq : ∀ k, 0 < q k) (p : ∀ k, 0 < u k) (ub : u ≤ M)
    {H T : ℝ} (late : H*exp (-T) ≤ 1/2)
    (h : u i ≤ H*(exp (-T)*u i+N.dissipation u q)) :
    u i ≤ 2*H*N.dissipation u q ∧
      |N.field u i| ≤ N.speed q M i*(2*H+1)*N.dissipation u q := by
  have a : u i ≤ 2*H*N.dissipation u q := by
    linarith only [h,mul_le_mul_of_nonneg_right late (p i).le]
  have z : 0 ≤ N.speed q M i := Finset.sum_nonneg fun e _ =>
    mul_nonneg ((N.outgoingNonneg (fun k => (p k).trans_le (ub k)) e i).trans
      (le_max_right _ _)) (abs_nonneg _)
  refine ⟨a,(N.fieldSpeed hq p ub i).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [a]) z

end SpatialBarrier.Network

end

/-! ### ResponsePrice -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S I G : Type*} [Fintype S] [Fintype I] [Fintype G] [DecidableEq S]
    {s : Finset S} {N : Network S I} {A Q : S → S → ℝ}

noncomputable def response (Q : S → S → ℝ) (f : S → ℝ) (i : S) :=
  ∑ j, f j * Q j i

theorem solveRow (inv : ∀ i j, ∑ k, Q i k*A k j = if i = j then -1 else 0)
    (f : S → ℝ) (i : S) : ∑ j, response Q f j*A j i = -f i := by
  unfold response
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,inv]
  simp [mul_ite]

theorem responseFixed (inv : ∀ i j, ∑ k, Q i k*A k j = if i = j then -1 else 0)
    (f : S → ℝ) (i : S) (col : ∀ j, A j i = if j = i then -1 else 0) :
    response Q f i = f i := by
  have h := solveRow inv f i
  simpa [col,mul_ite] using! h

noncomputable def arrowColumn (N : Network S I) (s : Finset S) (i : S) (r : I → ℝ)
    (j : S) := ∑ e, r e*((projection s (N.dst e) j : ℝ) - if j = i then 1 else 0)

theorem columnCharge (i : S) (r : I → ℝ) (V : S → ℝ) :
    ∑ j, V j*N.arrowColumn s i r j =
      ∑ e, r e*(charge (projection s (N.dst e)) V-V i) := by
  unfold arrowColumn
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [mul_left_comm (V _) (r e),← Finset.mul_sum,mul_sub (V _),
    Finset.sum_sub_distrib,mul_comm (V _) (Nat.cast _)]
  simp [charge,mul_ite]

theorem responseUnshifted (inv : ∀ i j, ∑ k, Q i k*A k j = if i = j then -1 else 0)
    (f : S → ℝ) (i : S) (zero : f i = 0) (r : I → ℝ) (rp : ∀ e, 0 ≤ r e)
    (col : ∀ j, A j i = N.arrowColumn s i r j)
    (law : ∀ e, 0 < r e → projection s (N.src e) = unitCount i ∧
      ∀ j, 0 < projection s (N.dst e) j →
        ReflTransGen (N.Transfer s) j i → projection s (N.dst e) = unitCount j) :
    N.Unshifted s (response Q f) (response Q (fun _ => 1)) i := by
  have h (b : S → ℝ) := solveRow inv b i
  simp_rw [col,columnCharge] at h
  refine ⟨r,rp,by rw [h,zero,neg_zero],?_,law⟩
  rw [h]
  norm_num

omit [DecidableEq S] in
theorem responsePrice (Q : S → S → ℝ) (t : S → G → ℝ) (p : G → ℝ) (i : S) :
    response Q (fun j => ∑ g, t j g*p g) i =
    ∑ g, response Q (fun j => t j g) i*p g := by
  unfold response
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end SpatialBarrier.Network

end

/-! ### PriceRigidity -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E]

theorem priceMaximum (a : E → S → ℕ) (V H L : S → ℝ) (lp : ∀ i, 0 < L i)
    (law : ∀ i, V i = H i ∨ ∃ r : E → ℝ, (∀ e, 0 ≤ r e) ∧
      (∑ e, r e*(charge (a e) V-V i)) = 0 ∧
      (∑ e, r e*(charge (a e) H-H i)) ≤ 0 ∧
      (∑ e, r e*(charge (a e) L-L i)) < 0) :
    ∀ i, V i ≤ H i := by
  intro j
  by_contra! bad
  let t := fun i => (V i-H i)/L i
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ t ⟨j,Finset.mem_univ j⟩
  have tp : 0 < t i := (div_pos (sub_pos.mpr bad) (lp j)).trans_le (m j (Finset.mem_univ j))
  have eq : t i*L i = V i-H i := div_mul_cancel₀ _ (lp i).ne'
  rcases law i with h|⟨r,rp,v,z,l⟩
  · linarith [mul_pos tp (lp i)]
  have le (e) : charge (a e) V-charge (a e) H ≤ t i*charge (a e) L := by
    unfold charge
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_sub,mul_left_comm (t i)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (lp k)).mp (m k (Finset.mem_univ k)))
      (Nat.cast_nonneg _)
  have h : (∑ e, r e*(charge (a e) V-V i)) - (∑ e, r e*(charge (a e) H-H i)) ≤
      t i*(∑ e, r e*(charge (a e) L-L i)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_sub,mul_left_comm (t i)]
    exact mul_le_mul_of_nonneg_left (by linarith only [eq,le e]) (rp e)
  linarith only [z,v,h,mul_neg_of_pos_of_neg tp l]

theorem priceRigidity (a : E → S → ℕ) (V H L : S → ℝ) (lp : ∀ i, 0 < L i)
    (law : ∀ i, V i = H i ∨ ∃ r : E → ℝ, (∀ e, 0 ≤ r e) ∧
      (∑ e, r e*(charge (a e) V-V i)) = 0 ∧
      (∀ e, 0 < r e → charge (a e) H = H i) ∧
      (∑ e, r e*(charge (a e) L-L i)) < 0) :
    V = H := by
  have aux (i) (r : E → ℝ) (p : ∀ e, 0 ≤ r e)
      (h : ∀ e, 0 < r e → charge (a e) H = H i) :
      (∑ e, r e*(charge (a e) H-H i)) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rcases (p e).eq_or_lt with z|z
    · rw [← z,zero_mul]
    rw [h e z,sub_self,mul_zero]
  funext i
  apply le_antisymm
  · refine priceMaximum a V H L lp (fun k => ?_) i
    rcases law k with z|⟨r,p,v,h,l⟩
    · exact Or.inl z
    exact Or.inr ⟨r,p,v,(aux k r p h).le,l⟩
  refine priceMaximum a H V L lp (fun k => ?_) i
  rcases law k with z|⟨r,p,v,h,l⟩
  · exact Or.inl z.symm
  exact Or.inr ⟨r,p,aux k r p h,v.le,l⟩

end SpatialBarrier.Network

end

/-! ### HeightCut -/

section

namespace SpatialBarrier

variable {E V : Type*} [Fintype E]

theorem heightCut (src dst : E → V) (a : E → ℝ) (h : V → ℝ)
    (cut : ∀ c : ℝ, 0 ≤ ∑ i, a i*((if c < h (dst i) then 1 else 0) -
      (if c < h (src i) then 1 else 0))) (s : Finset ℝ) (hs : ∀ v, h v ∈ s) :
    0 ≤ ∑ i, a i*(h (dst i)-h (src i)) := by
  classical
  induction s using Finset.strongInductionOn generalizing h with
  | _ s ih =>
    by_cases z : ∀ i, h (dst i) = h (src i)
    · simp [z]
    push Not at z
    obtain ⟨i,ne⟩ := z
    let M := s.max' ⟨_,hs (dst i)⟩
    have ms : M ∈ s := Finset.max'_mem _ _
    let t := s.erase M
    have tn : t.Nonempty := by
      by_cases e : h (dst i) = M
      · exact ⟨_,Finset.mem_erase.mpr ⟨fun u => ne (e.trans u.symm),hs (src i)⟩⟩
      exact ⟨_,Finset.mem_erase.mpr ⟨e,hs _⟩⟩
    let L := t.max' tn
    have lt : L < M := by
      obtain ⟨e,j⟩ := Finset.mem_erase.mp (show L ∈ s.erase M from Finset.max'_mem t tn)
      exact lt_of_le_of_ne (Finset.le_max' _ _ j) e
    have top (v) (p : L < h v) : h v = M := by
      by_contra e
      exact p.not_ge (Finset.le_max' t _ (Finset.mem_erase.mpr ⟨e,hs v⟩))
    let g := fun v => min (h v) L
    have gt (v) : g v ∈ t := by
      by_cases e : L < h v
      · simpa [g,min_eq_right e.le] using! (show L ∈ t from Finset.max'_mem _ _)
      rw [show g v = h v from min_eq_left (le_of_not_gt e)]
      exact Finset.mem_erase.mpr ⟨ne_of_lt ((le_of_not_gt e).trans_lt lt),hs v⟩
    have q := ih t (Finset.erase_ssubset ms) g (by
      intro c
      by_cases e : c < L
      · simpa only [g,lt_min_iff,and_iff_left e] using! cut c
      simp [g,e]) gt
    have d (v) : h v = g v + (M-L)*(if L < h v then 1 else 0) := by
      by_cases e : L < h v
      · simp only [g,min_eq_right e.le,ite_eq_left e,mul_one]
        linarith [top v e]
      simp [g,e,min_eq_left (le_of_not_gt e)]
    have add := add_nonneg q (mul_nonneg (sub_nonneg.mpr lt.le) (cut L))
    rw [Finset.mul_sum,← Finset.sum_add_distrib] at add
    refine add.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    conv_rhs => rw [d (dst j),d (src j)]
    ring

end SpatialBarrier

end

/-! ### TraceCutSign -/

section

open Relation
namespace SpatialBarrier

variable {E V : Type*} [Fintype E] [Fintype V]

theorem traceCutSign (s t : E → V) (a : E → ℝ) (h : V → ℝ)
    (back : ∀ i, ReflTransGen (projectedArrow s t id) (t i) (s i))
    (pos : ∀ i, 0 ≤ a i)
    (sep : ∀ i j, h (s j) < h (s i) → (Fintype.card E : ℝ)*a i ≤ a j) :
    0 ≤ ∑ i, a i*(h (t i)-h (s i)) := by
  classical
  refine heightCut s t a h ?_ (Finset.univ.image h) (fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v))
  intro c
  by_cases u : ∃ j, h (s j) ≤ c ∧ c < h (t j)
  · obtain ⟨j,l,r⟩ := u
    let D := fun i => a i*((if c < h (t i) then 1 else 0) - (if c < h (s i) then 1 else 0))
    let N : ℝ := Fintype.card E
    have np : 0 < N := by
      have : Nonempty E := ⟨j⟩
      unfold N
      positivity
    have pay (i) : 0 ≤ N*D i + a j := by
      by_cases e : c < h (s i)
      · by_cases b : c < h (t i)
        · simpa [D,e,b] using! pos j
        have q : N*a i ≤ a j := sep i j (l.trans_lt e)
        simp only [D,ite_eq_left e,ite_eq_right b]
        linarith
      by_cases b : c < h (t i)
      · simp only [D,ite_eq_left b,ite_eq_right e,sub_zero,mul_one]
        exact add_nonneg (mul_nonneg np.le (pos i)) (pos j)
      simpa [D,e,b] using! pos j
    have m := Finset.single_le_sum (f := fun i => N*D i + a j) (fun i _ => pay i)
      (Finset.mem_univ j)
    have dj : D j = a j := by simp [D,l.not_gt,r]
    rw [dj,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
    change 0 ≤ ∑ i, D i
    apply nonneg_of_mul_nonneg_right _ np
    change N*a j + a j ≤ N*(∑ i, D i)+N*a j at m
    linarith [pos j]
  have closed (x y) (e : ReflTransGen (projectedArrow s t id) x y) (l : h x ≤ c) :
      h y ≤ c := by
    induction e with
    | refl => exact l
    | tail _ step ih =>
      obtain ⟨i,rfl,rfl⟩ := step
      exact le_of_not_gt fun q => u ⟨i,ih,q⟩
  refine Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (sub_nonneg.mpr ?_)
  by_cases e : c < h (s i)
  · have b : c < h (t i) := lt_of_not_ge fun q => e.not_ge (closed _ _ (back i) q)
    simp [e,b]
  split_ifs <;> linarith

end SpatialBarrier

end

/-! ### TraceSelector -/

section

open Real Relation
namespace SpatialBarrier.Frame

variable {S V E : Type*} [Fintype S] [Fintype V] [Fintype E]

noncomputable def exponentGap (a b : S → ℕ) := fun i => (a i : ℤ)-(b i : ℤ)

theorem exponentLog (a b : S → ℕ) (x : S → ℝ) (xp : ∀ i, 0 < x i) :
    logScore x (exponentGap a b) = log (Network.monomial x b) - log (Network.monomial x a) := by
  unfold logScore exponentGap Network.monomial
  rw [log_prod (fun i _ => (pow_pos (xp i) (b i)).ne'),
    log_prod (fun i _ => (pow_pos (xp i) (a i)).ne'),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Int.cast_sub,Int.cast_natCast,Real.log_pow]
  ring

theorem traceSelector (s t : E → V) (a : E → ℝ) (w : V → S → ℕ)
    (x : S → ℝ) (xp : ∀ i, 0 < x i) (D : (S → ℝ) →L[ℝ] ℝ)
    (back : ∀ i, ReflTransGen (projectedArrow s t id) (t i) (s i))
    {l u B : ℝ} (lp : 0 < l) (up : 0 < u)
    (size : log ((Fintype.card E : ℝ)*u/l) ≤ B)
    (bounds : ∀ i, l*Network.monomial x (w (s i)) ≤ a i ∧
      a i ≤ u*Network.monomial x (w (s i)))
    (sel : ∀ v z, 0 < D (castDirection (exponentGap (w v) (w z))) →
      B < logScore x (exponentGap (w v) (w z))) :
    0 ≤ ∑ i, a i*(D (fun j => (w (t i) j : ℝ))-D (fun j => (w (s i) j : ℝ))) := by
  let m := fun v => Network.monomial x (w v)
  have p (v) : 0 < m v := Finset.prod_pos fun i _ => pow_pos (xp i) _
  refine traceCutSign s t a (fun v => D (fun j => (w v j : ℝ))) back
    (fun i => (mul_pos lp (p _)).le.trans (bounds i).1) ?_
  intro i j h
  have : Nonempty E := ⟨i⟩
  have cp : 0 < (Fintype.card E : ℝ) := by positivity
  have e : castDirection (exponentGap (w (s i)) (w (s j))) =
      (fun k => (w (s i) k : ℝ)) - (fun k => (w (s j) k : ℝ)) := by
    ext k
    simp [castDirection,exponentGap]
  have d := size.trans_lt (sel (s i) (s j) (by rw [e,map_sub]; exact sub_pos.mpr h))
  rw [exponentLog _ _ _ xp,← log_div (p _).ne' (p _).ne'] at d
  have r := (log_lt_log_iff (by positivity : 0 < (Fintype.card E : ℝ)*u/l)
    (div_pos (p (s j)) (p (s i)))).mp d
  have q := (div_lt_div_iff₀ lp (p (s i))).mp r
  rw [mul_comm _ l,mul_assoc] at q
  exact (mul_le_mul_of_nonneg_left (bounds i).2 cp.le).trans (q.le.trans (bounds j).1)

end SpatialBarrier.Frame

end

/-! ### CanonicalYield -/

section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E G : Type*} [Fintype S] [Fintype E] [Fintype G]

def expandCounts (Y : S → G → ℕ) (a : S → ℕ) (k : G) := ∑ i, a i*Y i k

omit [Fintype G] in
theorem expansionCharge (Y : S → G → ℕ) (a : S → ℕ) (V : S → ℝ)
    (D : (G → ℝ) →L[ℝ] ℝ) (h : ∀ i, 0 < a i → V i = D (fun k => (Y i k : ℝ))) :
    charge a V = D (fun k => (expandCounts Y a k : ℝ)) := by
  have e : (fun k => (expandCounts Y a k : ℝ)) =
      ∑ i, (a i : ℝ) • (fun k => (Y i k : ℝ)) := by
    ext k
    simp [expandCounts,Finset.sum_apply]
  rw [e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  rcases Nat.eq_zero_or_pos (a i) with z|z
  · simp [z]
  rw [h i z]

theorem priceTie (a b : G → ℕ) (x : G → ℝ) (xp : ∀ i, 0 < x i)
    (D : (G → ℝ) →L[ℝ] ℝ) {B : ℝ}
    (near : |log (monomial x a)-log (monomial x b)| ≤ B)
    (ab : 0 < D (castDirection (exponentGap a b)) → B < logScore x (exponentGap a b))
    (ba : 0 < D (castDirection (exponentGap b a)) → B < logScore x (exponentGap b a)) :
    D (fun k => (a k : ℝ)) = D (fun k => (b k : ℝ)) := by
  have eq (v w : G → ℕ) : castDirection (exponentGap v w) =
      (fun k => (v k : ℝ))-(fun k => (w k : ℝ)) := by
    ext k
    simp [castDirection,exponentGap]
  rw [exponentLog _ _ _ xp,eq,map_sub] at ab ba
  obtain ⟨l,u⟩ := abs_le.mp near
  exact le_antisymm (le_of_not_gt fun e => by linarith [ab (sub_pos.mpr e)])
    (le_of_not_gt fun e => (ba (sub_pos.mpr e)).not_ge u)

theorem canonicalYield (a : E → S → ℕ) (Y : S → G → ℕ) (U : Set S)
    (x : G → ℝ) (xp : ∀ i, 0 < x i) (D : (G → ℝ) →L[ℝ] ℝ) (B : ℝ)
    (V L : S → ℝ) (lp : ∀ i, 0 < L i)
    (law : ∀ i ∈ U, V i = D (fun k => (Y i k : ℝ)) ∨ ∃ r : E → ℝ, (∀ e, 0 ≤ r e) ∧
      (∑ e, r e*(charge (a e) V-V i)) = 0 ∧ (∑ e, r e*(charge (a e) L-L i)) < 0 ∧
      ∀ e, 0 < r e → (∀ j, 0 < a e j → j ∈ U) ∧
        |log (monomial x (expandCounts Y (a e)))-log (monomial x (Y i))| ≤ B)
    (sel : ∀ i e,
                   let v := exponentGap (expandCounts Y (a e)) (Y i)
                   let w := exponentGap (Y i) (expandCounts Y (a e))
                   (0 < D (castDirection v) → B < logScore x v) ∧
                   (0 < D (castDirection w) → B < logScore x w)) :
    ∀ i ∈ U, V i = D (fun k => (Y i k : ℝ)) := by
  classical
  let H := fun i => if i ∈ U then D (fun k => (Y i k : ℝ)) else V i
  have eq : V = H := by
    apply priceRigidity a V H L lp
    intro i
    by_cases hi : i ∈ U
    · rcases law i hi with z|⟨r,p,b,l,h⟩
      · exact Or.inl (by simp [H,hi,z])
      refine Or.inr ⟨r,p,b,?_,l⟩
      intro e he
      obtain ⟨sub,near⟩ := h e he
      rw [expansionCharge Y _ H D (fun j hj => ite_eq_left (sub j hj))]
      exact (priceTie _ _ x xp D near (sel i e).1 (sel i e).2).trans (ite_eq_left hi).symm
    exact Or.inl (ite_eq_right hi).symm
  exact fun i hi => (congrFun eq i).trans (ite_eq_left hi)

end SpatialBarrier.Network

end

/-! ### YieldComparison -/

section

namespace SpatialBarrier.Network

variable {S G : Type*} [Fintype S] [Fintype G] {C D T : ℝ}

def TwoWay (C D u v : ℝ) : Prop := u ≤ C*(v+D) ∧ v ≤ C*(u+D)

theorem TwoWay.trans {A B x y z : ℝ} (ab : TwoWay A D x y) (bc : TwoWay B D y z)
    (ap : 0 ≤ A) (bp : 0 ≤ B) (dp : 0 ≤ D) (xp : 0 ≤ x) (zp : 0 ≤ z) :
    TwoWay ((1+A)*(1+B)) D x z := by
  constructor
  · linarith only [ab.1,mul_le_mul_of_nonneg_left bc.1 ap,dp,zp,mul_nonneg ap zp,
      mul_nonneg bp (add_nonneg zp dp)]
  linarith only [bc.2,mul_le_mul_of_nonneg_left ab.2 bp,dp,xp,mul_nonneg bp xp,
    mul_nonneg ap (add_nonneg xp dp)]

theorem expandedMass (y : G → ℝ) (Y : S → G → ℕ) (a : S → ℕ) :
    monomial y (expandCounts Y a) = monomial (fun i => monomial y (Y i)) a := by
  simp only [monomial,expandCounts,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => by
    rw [← pow_mul,mul_comm (a i)]

theorem yieldComparison (u : S → ℝ) (y : G → ℝ) (Y : S → G → ℕ) (a : S → ℕ)
    (up : ∀ i, 0 < u i) (yp : ∀ i, 0 < y i) (cp : 0 ≤ C) (dp : 0 ≤ D) (tp : 0 ≤ T)
    (spare : ∀ i, 0 < a i → monomial u a ≤ u i*T)
    (extra : ∀ i, 0 < a i → monomial y (expandCounts Y a) ≤ monomial y (Y i)*T)
    (step : ∀ i, 0 < a i → TwoWay C D (u i) (monomial y (Y i))) :
    TwoWay (productFactor a C) (T*D) (monomial u a) (monomial y (expandCounts Y a)) := by
  have p (i) : 0 < monomial y (Y i) := Finset.prod_pos fun j _ => pow_pos (yp j) _
  rw [expandedMass] at extra ⊢
  exact ⟨spareProduct a cp dp tp up p spare (fun i h => (step i h).1),
    spareProduct a cp dp tp p up extra (fun i h => (step i h).2)⟩

end SpatialBarrier.Network

end

/-! ### CompletionCost -/

section

namespace SpatialBarrier.Network

variable {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]

inductive Completion (E : S → (S → ℕ) → Prop) (t : S → G → Prop) : S → (G → ℕ) → Prop
  | leaf {i k} : t i k → Completion E t i (Pi.single k 1)
  | node {i a Y} : E i a → (∀ j, 0 < a j → Completion E t j (Y j)) →
      Completion E t i (expandCounts Y a)

omit [Fintype G] [DecidableEq G] in
theorem stripOne (x : S → ℝ) (p : ∀ i, 0 < x i) (s : ∀ i, x i ≤ 1)
    (a : S → ℕ) (i : S) (h : 0 < a i) : monomial x a ≤ x i*1 := by
  have b := stripFactor p (M := fun _ => 1) s a i h
  simpa [monomial] using! b

omit [Fintype G] [DecidableEq G] in
theorem massSmall (x : S → ℝ) (p : ∀ i, 0 < x i) (s : ∀ i, x i ≤ 1)
    (a : S → ℕ) : monomial x a ≤ 1 := by
  exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (p i).le _)
    (fun i _ => pow_le_one₀ (p i).le (s i))

theorem Completion.cost {E : S → (S → ℕ) → Prop} {t : S → G → Prop} {i Y} {K : ℝ}
    (h : Completion E t i Y) (kp : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S → ℝ) (x : G → ℝ) (D : ℝ),
      (∀ j, 0 < u j) → (∀ j, u j ≤ 1) → (∀ k, 0 < x k) → (∀ k, x k ≤ 1) → 0 ≤ D →
      (∀ j k, t j k → TwoWay K D (u j) (x k)) →
      (∀ j a, E j a → TwoWay K D (u j) (monomial u a)) →
      TwoWay C D (u i) (monomial x Y) := by
  classical
  induction h with
  | @leaf i k l =>
    refine ⟨K,kp,?_⟩
    intro u x D _ _ _ _ _ term _
    simpa [monomial,Pi.single_apply,apply_ite] using! term i k l
  | @node i a Y e _ ih =>
    choose c cp h using fun j : {j // 0 < a j} => ih j j.property
    let H := ∑ j, c j
    have hp : 0 ≤ H := Finset.sum_nonneg fun j _ => cp j
    have z := productFactorPos a hp
    refine ⟨(1+K)*(1+productFactor a H),by positivity,?_⟩
    intro u x D up us xp xs dp term edge
    have p (b : G → ℕ) : 0 < monomial x b := Finset.prod_pos fun k _ => pow_pos (xp k) _
    refine (edge i a e).trans ?_ kp z dp (up i).le (p _).le
    have b (j) (hj : 0 < a j) : TwoWay H D (u j) (monomial x (Y j)) := by
      let k : {j // 0 < a j} := ⟨j,hj⟩
      have w := h k u x D up us xp xs dp term edge
      have le : c k ≤ H := Finset.single_le_sum (fun j _ => cp j) (Finset.mem_univ k)
      exact ⟨w.1.trans (mul_le_mul_of_nonneg_right le (add_nonneg (p _).le dp)),
        w.2.trans (mul_le_mul_of_nonneg_right le (add_nonneg (up _).le dp))⟩
    have extra (j) (hj : 0 < a j) : monomial x (expandCounts Y a) ≤ monomial x (Y j)*1 := by
      rw [expandedMass]
      exact stripOne _ (fun l => p (Y l)) (fun l => massSmall x xp xs (Y l)) a j hj
    simpa only [one_mul] using! yieldComparison u x Y a up xp hp dp zero_le_one
      (stripOne u up us a) extra b

end SpatialBarrier.Network

end

/-! ### TerminalPacking -/

section

namespace SpatialBarrier

variable {S : Type*}

/-- A singleton departure is recorded by the support of its missing
products. Multiplicities can be restored when using the tree. -/
def closedLabels (E : S → Finset S → Prop) (A : Finset S) : Prop :=
  A.Nonempty ∧ ∀ i ∈ A, ∀ B, E i B → ∃ j ∈ B, j ∈ A

def terminalGroup (E : S → Finset S → Prop) (A : Finset S) : Prop :=
  closedLabels E A ∧ ∀ B ⊆ A, closedLabels E B → B = A

def terminalFamily (E : S → Finset S → Prop) (G : Finset (Finset S)) : Prop :=
  (∀ A ∈ G, terminalGroup E A) ∧
  ∀ A ∈ G, ∀ B ∈ G, A ≠ B → ∀ i ∈ A, i ∉ B

/-- Inductive derivations are finite. At an internal node we choose
one departure and require a derivation for every product. -/
inductive Completes (E : S → Finset S → Prop) (G : Finset (Finset S)) : S → Prop
  | leaf {i A} : A ∈ G → i ∈ A → Completes E G i
  | branch {i B} : E i B → (∀ j ∈ B, Completes E G j) → Completes E G i

variable [Fintype S]

theorem terminalInside (E : S → Finset S → Prop) (A : Finset S) (ha : closedLabels E A) :
    ∃ B ⊆ A, terminalGroup E B := by
  classical
  let F := Finset.univ.filter (fun B => B ⊆ A ∧ closedLabels E B)
  have h : A ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, ha⟩
  obtain ⟨B,hB,minB⟩ := Finset.exists_min_image F Finset.card ⟨A,h⟩
  obtain ⟨sub,hc⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B,sub,hc,?_⟩
  intro C cs ch
  exact Finset.eq_of_subset_of_card_le cs
    (minB C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, cs.trans sub, ch⟩))

/-- A maximal disjoint packing leaves no label without a finite
completion. It need not contain all minimal closed sets. -/
theorem terminalPacking (E : S → Finset S → Prop) :
    ∃ G, terminalFamily E G ∧ ∀ i, Completes E G i := by
  classical
  let F := Finset.univ.filter (terminalFamily E)
  have emp : ∅ ∈ F := by simp [F, terminalFamily]
  obtain ⟨G,hG,maxG⟩ := Finset.exists_max_image F Finset.card ⟨∅,emp⟩
  have good := (Finset.mem_filter.mp hG).2
  refine ⟨G,good,?_⟩
  intro i
  by_contra no
  let R := Finset.univ.filter (fun j => ¬ Completes E G j)
  have closed : closedLabels E R := by
    refine ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩⟩,?_⟩
    intro j hj B e
    by_contra! fail
    refine (Finset.mem_filter.mp hj).2 (.branch e ?_)
    intro k hk
    by_contra nk
    exact fail k hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nk⟩)
  obtain ⟨A,sub,ta⟩ := terminalInside E R closed
  have sep (B : Finset S) (hb : B ∈ G) (j : S) (ja : j ∈ A) (jb : j ∈ B) : False :=
    (Finset.mem_filter.mp (sub ja)).2 (.leaf hb jb)
  have anew : A ∉ G := by
    obtain ⟨j,hj⟩ := ta.1.1
    exact fun h => sep A h j hj hj
  have big : terminalFamily E (insert A G) := by
    constructor
    · intro B hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact ta
      · exact good.1 B hb
    · intro B hb C hc ne j jb jc
      rcases Finset.mem_insert.mp hb with ba|bg <;>
        rcases Finset.mem_insert.mp hc with ca|cg
      · exact ne (ba.trans ca.symm)
      · exact sep C cg j (ba ▸ jb) jc
      · exact sep B bg j (ca ▸ jc) jb
      · exact good.2 B bg C cg ne j jb jc
  have contra := maxG (insert A G) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩)
  rw [Finset.card_insert_of_notMem anew] at contra
  exact Nat.not_succ_le_self _ contra

end SpatialBarrier

end

/-! ### DesignatedPath -/

section

namespace SpatialBarrier

variable {S : Type*}

/-- Minimality gives reachability even when the output choices are
arbitrary. The path stays in the group and follows designated edges. -/
theorem designatedPath (E : S → Finset S → Prop) (A : Finset S) (ha : terminalGroup E A)
    (D : S → S → Prop)
    (pick : ∀ i ∈ A, ∀ B, E i B → ∃ j ∈ B, j ∈ A ∧ D i j)
    (i j : S) (hi : i ∈ A) (hj : j ∈ A) :
    ∃ p : ℕ → S, ∃ N : ℕ, p 0 = i ∧ p N = j ∧
      ∀ k < N, p k ∈ A ∧ p (k+1) ∈ A ∧ D (p k) (p (k+1)) := by
  classical
  let R := fun x z => x ∈ A ∧ z ∈ A ∧ D x z
  let B := A.filter (Relation.ReflTransGen R i)
  have sub : B ⊆ A := Finset.filter_subset _ _
  have cb : closedLabels E B := by
    refine ⟨⟨i,Finset.mem_filter.mpr ⟨hi,.refl⟩⟩,?_⟩
    intro x hx C hc
    obtain ⟨z,hz,hza,d⟩ := pick x (sub hx) C hc
    exact ⟨z,hz,Finset.mem_filter.mpr ⟨hza,
      (Finset.mem_filter.mp hx).2.tail ⟨sub hx,hza,d⟩⟩⟩
  have bj : j ∈ B := (ha.2 B sub cb).symm ▸ hj
  have r : Relation.ReflTransGen R i j := (Finset.mem_filter.mp bj).2
  clear bj hj
  induction r with
  | refl => exact ⟨fun _ => i,0,rfl,rfl,by simp⟩
  | @tail x z _ edge ih =>
    obtain ⟨p,N,h0,hN,hp⟩ := ih
    let q := fun k => if k ≤ N then p k else z
    refine ⟨q,N+1,by simp [q,h0],by simp [q],?_⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|eq
    · simpa [q,lt.le,Nat.succ_le_of_lt lt] using! hp k lt
    · subst k
      change R (q N) (q (N+1))
      simpa only [q, ite_eq_left (le_refl N), ite_eq_right (Nat.not_succ_le_self N), hN] using! edge

/-- If every departure has a missing product, a finite completion
must have at least one terminal leaf. -/
theorem terminalNonempty [Nonempty S] [Fintype S] (E : S → Finset S → Prop)
    (products : ∀ i B, E i B → B.Nonempty) :
    ∃ G : Finset (Finset S), G.Nonempty ∧ terminalFamily E G ∧ ∀ i, Completes E G i := by
  obtain ⟨G,hG,all⟩ := terminalPacking E
  refine ⟨G,?_,hG,all⟩
  have leaf (i : S) (h : Completes E G i) : G.Nonempty := by
    induction h with
    | leaf h _ => exact ⟨_,h⟩
    | branch e _ ih =>
      obtain ⟨j,hj⟩ := products _ _ e
      exact ih j hj
  exact leaf (Classical.arbitrary S) (all _)

end SpatialBarrier

end

/-! ### CompletionPacking -/

section

namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] [DecidableEq S]

def departureSupport (E : S → (S → ℕ) → Prop) (i : S) (B : Finset S) :=
  ∃ a, E i a ∧ ∀ j, j ∈ B ↔ 0 < a j

def donorSteps (E : S → (S → ℕ) → Prop) (F : Finset (Finset S)) (i : S) (a : S → ℕ) :=
  E i a ∧ ∀ k ∈ F, i ∉ k

theorem completionPacking [Nonempty S] (E : S → (S → ℕ) → Prop)
    (nonzero : ∀ i a, E i a → ∃ j, 0 < a j) :
    ∃ F : Finset (Finset S), F.Nonempty ∧ terminalFamily (departureSupport E) F ∧
      ∃ Y : S → F → ℕ, (∀ i, Completion (donorSteps E F) (fun j (k : F) => j ∈ k.val) i (Y i)) ∧
        ∀ i (k : F), i ∈ k.val → Y i = Pi.single k 1 := by
  classical
  obtain ⟨F,ne,fam,h⟩ := terminalNonempty (departureSupport E) (by
    rintro i B ⟨a,e,b⟩
    obtain ⟨j,hj⟩ := nonzero _ _ e
    exact ⟨j,(b j).mpr hj⟩)
  let C := Completion (donorSteps E F) (fun j (k : F) => j ∈ k.val)
  have leaf (i) (k : F) (hi : i ∈ k.val) :
      ∃ y, C i y ∧ ∀ l : F, i ∈ l.val → y = Pi.single l 1 := by
    refine ⟨Pi.single k 1,.leaf hi,?_⟩
    intro l hl
    have e : k = l := Subtype.ext (by
      by_contra n
      exact fam.2 _ k.property _ l.property n i hi hl)
    rw [e]
  have all (i) (p : Completes (departureSupport E) F i) :
      ∃ y, C i y ∧ ∀ l : F, i ∈ l.val → y = Pi.single l 1 := by
    induction p with
    | @leaf i A ha hi => exact leaf i ⟨A,ha⟩ hi
    | @branch i B e _ ih =>
      by_cases t : ∃ k : F, i ∈ k.val
      · obtain ⟨k,hk⟩ := t
        exact leaf i k hk
      obtain ⟨a,q,b⟩ := e
      have get (j) : ∃ y, 0 < a j → C j y := by
        by_cases hj : 0 < a j
        · obtain ⟨y,cy,_⟩ := ih j ((b j).mpr hj)
          exact ⟨y,fun _ => cy⟩
        exact ⟨0,fun h => (hj h).elim⟩
      choose v hv using get
      exact ⟨expandCounts v a,.node ⟨q,fun k hk hi => t ⟨⟨k,hk⟩,hi⟩⟩ hv,
        fun k hi => (t ⟨k,hi⟩).elim⟩
  choose Y c z using fun i => all i (h i)
  exact ⟨F,ne,fam,Y,c,z⟩

end SpatialBarrier.Network

end

/-! ### CompletionUniform -/

section

namespace SpatialBarrier.Network

variable {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
    {E : S → (S → ℕ) → Prop} {t : S → G → Prop}

omit [Fintype G] in
theorem Completion.positive {i Y} (h : Completion E t i Y)
    (p : ∀ i a, E i a → ∃ j, 0 < a j) : ∃ k, 0 < Y k := by
  induction h with
  | @leaf i k _ => exact ⟨k,by simp⟩
  | @node i a Y e _ ih =>
    obtain ⟨j,hj⟩ := p i a e
    obtain ⟨k,hk⟩ := ih j hj
    exact ⟨k,(Nat.mul_pos hj hk).trans_le (Finset.single_le_sum
      (f := fun l => a l*Y l k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩

theorem Completion.uniform {Y : S → G → ℕ} (h : ∀ i, Completion E t i (Y i))
    (p : ∀ i a, E i a → ∃ j, 0 < a j) {K : ℝ} (kp : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S → ℝ) (x : G → ℝ) (D T : ℝ),
      (∀ j, 0 < u j) → (∀ j, u j ≤ T) → (∀ k, 0 < x k) → (∀ k, x k ≤ T) →
      0 ≤ D → 0 ≤ T → T ≤ 1 →
      (∀ j k, t j k → TwoWay K D (u j) (x k)) →
      (∀ j a, E j a → TwoWay K D (u j) (monomial u a)) →
      (∀ i, TwoWay C D (u i) (monomial x (Y i))) ∧
      ∀ a : S → ℕ, 2 ≤ ∑ i, a i → TwoWay (productFactor a C) (T*D)
        (monomial u a) (monomial x (expandCounts Y a)) := by
  choose c cp b using fun i => (h i).cost kp
  let C := ∑ i, c i
  have pos : 0 ≤ C := Finset.sum_nonneg fun i _ => cp i
  refine ⟨C,pos,?_⟩
  intro u x D T up ut xp xt dp tp tu term edge
  have yp (i) : 0 < monomial x (Y i) := Finset.prod_pos fun k _ => pow_pos (xp k) _
  have yt (i) : monomial x (Y i) ≤ T := by
    obtain ⟨k,hk⟩ := (h i).positive p
    exact (stripOne x xp (fun l => (xt l).trans tu) (Y i) k hk).trans
      ((mul_one _).trans_le (xt k))
  have steps (i) : TwoWay C D (u i) (monomial x (Y i)) := by
    have z := b i u x D up (fun l => (ut l).trans tu) xp (fun l => (xt l).trans tu) dp term edge
    have m : c i ≤ C := Finset.single_le_sum (fun l _ => cp l) (Finset.mem_univ i)
    exact ⟨z.1.trans (mul_le_mul_of_nonneg_right m (add_nonneg (yp i).le dp)),
      z.2.trans (mul_le_mul_of_nonneg_right m (add_nonneg (up i).le dp))⟩
  refine ⟨steps,fun a high => yieldComparison u x Y a up xp pos dp tp
    (highSpare a up ut tu high) ?_ (fun i _ => steps i)⟩
  rw [expandedMass]
  exact highSpare a yp yt tu high

end SpatialBarrier.Network

end

/-! ### FacePacking -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] (N : Network S E) (A : Finset S)

def restrictedCounts (a : S → ℕ) (i : A) := a i.val

def departure (i : A) (b : A → ℕ) :=
  ∃ e, restrictedCounts A (N.src e) = unitCount i ∧ restrictedCounts A (N.dst e) = b

omit [Fintype S] in
theorem departureNonzero (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (i : A) (a : A → ℕ) (h : N.departure A i a) : ∃ j, 0 < a j := by
  obtain ⟨e,s,rfl⟩ := h
  have hit : touches A (N.src e) := by
    refine ⟨i.val,i.property,?_⟩
    change restrictedCounts A (N.src e) i ≠ 0
    simp [s,unitCount]
  obtain ⟨j,hj,b⟩ := (cut e).mp hit
  exact ⟨⟨j,hj⟩,Nat.pos_of_ne_zero b⟩

omit [Fintype S] in
theorem facePacking (ne : A.Nonempty) (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e)) :
    ∃ F : Finset (Finset A), F.Nonempty ∧ terminalFamily (departureSupport (N.departure A)) F ∧
      ∃ Y : A → F → ℕ, (∀ i, Completion (donorSteps (N.departure A) F)
        (fun j (k : F) => j ∈ k.val) i (Y i)) ∧
      (∀ i (k : F), i ∈ k.val → Y i = Pi.single k 1) ∧ ∀ i, ∃ k, 0 < Y i k := by
  obtain ⟨j,hj⟩ := ne
  have : Nonempty A := ⟨⟨j,hj⟩⟩
  obtain ⟨F,p,h,Y,c,z⟩ := completionPacking _ (N.departureNonzero A cut)
  exact ⟨F,p,h,Y,c,z,fun i => (c i).positive (fun _ _ e => N.departureNonzero A cut _ _ e.1)⟩

omit [DecidableEq S] in
theorem restrictedMass (u : S → ℝ) (a : S → ℕ) :
    monomial (fun i : A => u i.val) (restrictedCounts A a) = monomial (missingPart A u) a := by
  classical
  unfold monomial
  rw [← Finset.prod_subset (Finset.subset_univ A) (f := fun i => (missingPart A u i)^a i)
    (fun i _ h => by simp [missingPart,h])]
  refine (Finset.prod_attach A (fun i => u i^a i)).trans ?_
  exact Finset.prod_congr rfl fun i hi => by simp [missingPart,hi]

end SpatialBarrier.Network

end

/-! ### BoxReturn -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] {q L M : S → ℝ} {A : Finset S}
    {N : Network S E}

theorem Balanced.returnProduction (h : N.Balanced q) (A : Finset S) (e : E) :
    ReflTransGen (N.Production A) (N.dst e) (N.src e) := by
  have z := projectedReturn N.src N.dst (N.flux q) (N.fluxPos h.1) h.2 id
    (N.src e) (N.dst e) ⟨e,rfl,rfl⟩
  refine ReflTransGen.mono ?_ _ _ z
  ·
    rintro x y ⟨a,rfl,rfl⟩
    exact ⟨a,0,fun _ _ => by simp,fun _ _ => by simp⟩

theorem Balanced.boxReturn (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : S → ℝ, (∀ i, 0 < u i) →
      (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → ∀ e, TwoWay K (N.dissipation u q)
        (monomial (missingPart A u) (N.src e)) (monomial (missingPart A u) (N.dst e)) := by
  choose c cp b using fun e => N.boxExpansion h.1 lp mp (h.returnProduction A e)
  obtain ⟨d,dp,f⟩ := N.boxArrows h.1 lp mp
  have p := Finset.sum_nonneg (s := Finset.univ) fun i _ => cp i
  refine ⟨d+∑ i, c i,add_nonneg dp p,?_⟩
  intro u up l m sm e
  have pos (a) : 0 < monomial (missingPart A u) a := by
    apply monomialPos
    intro i
    unfold missingPart
    split
    · exact up _
    exact one_pos
  have r := N.entropyPositive h.1 up
  exact ⟨(f u up l m e).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p)
    (add_nonneg (pos _).le r)), (b e u up l m sm).trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun j _ => cp j) (Finset.mem_univ e)).trans
        (le_add_of_nonneg_left dp)) (add_nonneg (pos _).le r))⟩

theorem Balanced.boxDeparture [DecidableEq S] (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : S → ℝ, (∀ i, 0 < u i) →
      (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → ∀ i a, N.departure A i a →
        TwoWay K (N.dissipation u q) (u i.val) (monomial (fun j : A => u j.val) a) := by
  obtain ⟨K,k,z⟩ := h.boxReturn lp mp
  refine ⟨K,k,?_⟩
  rintro u p l m sm i a ⟨e,s,rfl⟩
  have b := z u p l m sm e
  rw [← restrictedMass,← restrictedMass,s] at b
  simpa [monomial,unitCount,Pi.single_apply,apply_ite] using! b

end SpatialBarrier.Network

end

/-! ### TerminalTransfer -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A : Finset S} {B : Finset A}

omit [Fintype S] in
theorem departureTransfer {i j : A} {a : A → ℕ}
    (h : N.departure A i a) (p : 0 < a j) : N.Transfer A i.val j.val := by
  obtain ⟨e,l,rfl⟩ := h
  refine ⟨e,0,?_,?_⟩
  · intro k hk
    have z := congrFun l (⟨k,hk⟩ : A)
    simpa [restrictedCounts,unitCount,Pi.single_apply,Subtype.ext_iff,eq_comm] using! z.symm
  intro k hk
  by_cases z : k = j.val
  · subst k
    simpa [unitCount,restrictedCounts] using! p
  simp [unitCount,z]

omit [Fintype S] in
theorem terminalTransfer (g : terminalGroup (departureSupport (N.departure A)) B)
    (i j : A) (hi : i ∈ B) (hj : j ∈ B) : ReflTransGen (N.Transfer A) i.val j.val := by
  obtain ⟨p,n,a,b,s⟩ := designatedPath _ _ g (fun x y => N.Transfer A x.val y.val) (by
    intro x hx R e
    obtain ⟨y,hy,hb⟩ := g.1.2 x hx R e
    obtain ⟨u,l,m⟩ := e
    exact ⟨y,hy,hb,departureTransfer l ((m y).mp hy)⟩) i j hi hj
  have path (k) (h : k ≤ n) : ReflTransGen (N.Transfer A) i.val (p k).val := by
    induction k with
    | zero => rw [a]
    | succ k ih => exact (ih (Nat.le_of_succ_le h)).tail (s k h).2.2
  simpa [b] using! path n le_rfl

variable [Fintype E] {q L M : S → ℝ}

theorem Balanced.terminalCompare (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (g : terminalGroup (departureSupport (N.departure A)) B) (i j : B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : S → ℝ, (∀ k, 0 < u k) →
      (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ 1) → u i.val.val ≤ C*(u j.val.val+N.dissipation u q) := by
  obtain ⟨C,cp,z⟩ := N.boxExpansion h.1 lp mp
    (transferPath (terminalTransfer g i.val j.val i.property j.property))
  refine ⟨C,cp,?_⟩
  intro u p l m a
  have t := z u p l m a
  rwa [missingUnit _ i.val.property,missingUnit _ j.val.property] at t

end SpatialBarrier.Network

end

/-! ### CompletionEscape -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E} {A : Finset S}
  {F : Finset (Finset A)}

def donors (A : Finset S) (F : Finset (Finset A)) : Finset S :=
  A.filter fun i => ∀ k : F, ∀ j ∈ k.val, Subtype.val j ≠ i

omit [Fintype S] in
theorem projectedUnit {a : S → ℕ} {i : A} (e : restrictedCounts A a = unitCount i) :
    projection A a = unitCount i.val := by
  funext j
  by_cases b : j ∈ A
  · have t := congrFun e ⟨j,b⟩
    simpa [projection,b,restrictedCounts,unitCount,Pi.single_apply,Subtype.ext_iff] using! t
  have n : j ≠ i.val := fun h => b (h.symm ▸ i.property)
  simp [projection,b,unitCount,n]

omit [Fintype S] in
theorem completionEscape {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (B : Finset S) (ne : B.Nonempty) (sub : B ⊆ donors A F) :
    ∃ i ∈ B, ∃ e, projection A (N.src e) = unitCount i ∧
      ∀ j ∈ B, projection A (N.dst e) j = 0 := by
  by_contra! no
  have out (i : A) (y : F → ℕ) (h : Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i y) : i.val ∉ B := by
    induction h with
    | @leaf i k hi =>
      exact fun b => (Finset.mem_filter.mp (sub b)).2 k i hi rfl
    | @node i a _ edge _ ih =>
      intro b
      obtain ⟨⟨e,u,rfl⟩,_⟩ := edge
      obtain ⟨j,bj,t⟩ := no i.val b e (projectedUnit u)
      have m := (Finset.mem_filter.mp (sub bj)).1
      apply ih ⟨j,m⟩ _ bj
      exact Nat.pos_of_ne_zero (by simpa [projection,m,restrictedCounts] using! t)
  obtain ⟨i,b⟩ := ne
  exact out ⟨i,(Finset.mem_filter.mp (sub b)).1⟩ _ (c _) b

end SpatialBarrier.Network

end

/-! ### PaddedInverse -/

section

namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] [DecidableEq S] {D : Finset S} {A Q : S → S → ℝ}

noncomputable def padded (D : Finset S) (A : S → S → ℝ) (k i : S) :=
  if i ∈ D then A k i else if k = i then -1 else 0

noncomputable def lifted (D : Finset S) (A Q : S → S → ℝ) (k i : S) :=
  if i ∈ D then
    if k ∈ D then Q k i else ∑ j ∈ D, A k j*Q j i
  else if k = i then 1 else 0

theorem paddedInverse (inv : ∀ k ∈ D, ∀ i ∈ D,
    ∑ j ∈ D, Q k j*A j i = if k = i then -1 else 0) (k i : S) :
    ∑ j, lifted D A Q k j*padded D A j i = if k = i then -1 else 0 := by
  by_cases h : i ∈ D
  · simp only [padded,h,ite_true]
    rw [← Finset.sum_add_sum_compl D]
    have off : ∑ j ∈ Dᶜ, lifted D A Q k j*A j i =
        if k ∈ D then 0 else A k i := by
      calc
        _ = ∑ j ∈ Dᶜ, (if k = j then (1:ℝ) else 0)*A j i := by
          exact Finset.sum_congr rfl fun j b => by simp [lifted,Finset.mem_compl.mp b]
        _ = _ := by simp [ite_mul]
    rw [off]
    by_cases p : k ∈ D
    · rw [ite_eq_left p,add_zero,← inv k p i h]
      exact Finset.sum_congr rfl fun j b => by simp [lifted,b,p]
    have ne : k ≠ i := fun e => p (e.symm ▸ h)
    rw [ite_eq_right p,ite_eq_right ne]
    have z : (∑ j ∈ D, lifted D A Q k j*A j i) =
        ∑ j ∈ D, (∑ l ∈ D, A k l*Q l j)*A j i :=
      Finset.sum_congr rfl fun j b => by simp [lifted,b,p]
    rw [z]
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have w : (∑ l ∈ D, A k l * ∑ j ∈ D, Q l j*A j i) =
        ∑ l ∈ D, A k l * (if l = i then -1 else 0) :=
      Finset.sum_congr rfl fun l b => by rw [inv l b i h]
    rw [w]
    simp [mul_ite,h]
  simp [padded,h,mul_ite,lifted]
  split <;> norm_num

theorem terminalResponse {G : Type*} (t : S → G → ℝ)
    (z : ∀ j ∈ D, ∀ g, t j g = 0) {i : S} (h : i ∈ D) (g : G) :
    response (lifted D A Q) (fun j => t j g) i =
      ∑ l ∈ D, (∑ j, t j g*A j l)*Q l i := by
  unfold response
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := D)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases p : j ∈ D
  · simp [z j p]
  simp [lifted,h,p,Finset.mul_sum,mul_assoc]

end SpatialBarrier.Network

end

/-! ### PricedByInverse -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S I G : Type*} [Fintype S] [Fintype I] [Fintype G] [DecidableEq S]
    {s D : Finset S} {N : Network S I} {A Q : S → S → ℝ}
    {t : S → G → ℝ} {u : S → ℝ} {j : S} {X : G → ℝ} {v : ℝ}

theorem Unshifted.localize {V W V' : S → ℝ} {i : S} (h : N.Unshifted s V W i)
    (z : V' i = V i) (agree : ∀ k, N.Transfer s i k → V' k = V k) :
    N.Unshifted s V' W i := by
  obtain ⟨r,p,a,b,c⟩ := h
  refine ⟨r,p,?_,b,c⟩
  rw [← a,z]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases (p e).eq_or_lt with f|f
  · rw [← f,zero_mul,zero_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos (projection s (N.dst e) k) with y|y
  · simp [y]
  rw [agree k (N.transferOfProjection (c e f).1 y)]

noncomputable def yields (D : Finset S) (A Q : S → S → ℝ) (t : S → G → ℝ)
    (i : S) (g : G) := ∑ l ∈ D, (∑ k, t k g*A k l)*Q l i

theorem pricedByInverse (inv : ∀ k ∈ D, ∀ i ∈ D,
    ∑ l ∈ D, Q k l*A l i = if k = i then -1 else 0)
    (z : ∀ i ∈ D, ∀ g, t i g = 0) (hj : j ∈ D)
    (sm : ∀ i ∈ s, u i ≤ 1)
    (term : ∀ i ∉ D, missingPart s u i ≤ exp (∑ g, t i g*log (X g+v)))
    (cols : ∀ i ∈ D, ReflTransGen (N.Transfer s) j i →
      ∃ r : I → ℝ, (∀ e, 0 ≤ r e) ∧ (∀ k, A k i = N.arrowColumn s i r k) ∧
      ∀ e, 0 < r e → projection s (N.src e) = unitCount i ∧
        ∀ k, 0 < projection s (N.dst e) k →
          ReflTransGen (N.Transfer s) k i → projection s (N.dst e) = unitCount k) :
    N.Priced s u j X (yields D A Q t j) v := by
  classical
  let R := ReflTransGen (N.Transfer s) j
  let f := fun i => ∑ g, t i g * log (X g+v)
  let B := lifted D A Q
  let V := response B f
  let y := fun i => if R i then V i else 0
  have e (i) (p : R i) : y i = V i := ite_eq_left p
  refine ⟨y,response B (fun _ => 1),?_,?_⟩
  · rw [e j .refl]
    unfold V f B
    rw [responsePrice _ t (fun g => log (X g+v))]
    exact Finset.sum_congr rfl fun g _ => by rw [terminalResponse t z hj]; rfl
  intro i
  by_cases a : R i
  · by_cases h : i ∈ D
    · obtain ⟨r,p,c,d⟩ := cols i h a
      have l : f i = 0 := by simp [f,z i h]
      have m (k) : padded D A k i = N.arrowColumn s i r k := by simp [padded,h,c]
      exact Or.inr ((responseUnshifted (paddedInverse inv) f i l r p m d).localize
        (e i a) (fun k g => e k (a.tail g)))
    apply Or.inl
    have c (k) : padded D A k i = if k = i then -1 else 0 := by simp [padded,h]
    rw [e i a]
    unfold V B
    rw [responseFixed (paddedInverse inv) f i c]
    exact term i h
  apply Or.inl
  rw [show y i = 0 from ite_eq_right a,exp_zero]
  by_cases k : i ∈ s
  · simpa [missingPart,k] using! sm i k
  simp [missingPart,k]

end SpatialBarrier.Network

end

/-! ### MarkedBound -/

section

open Relation
namespace SpatialBarrier.Network

variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S]
    {s : Finset S} {N : Network S I} {i j l : S} {q L M : S → ℝ}

def Marked (N : Network S I) (s : Finset S) (l : S) :=
  ∃ (i : S) (e : I) (j : S), ReflTransGen (N.Transfer s) l i ∧
    projection s (N.src e) = unitCount i ∧ 0 < projection s (N.dst e) j ∧
    ReflTransGen (N.Transfer s) j i ∧ projection s (N.dst e) ≠ unitCount j

omit [Fintype S] [Fintype I] in
theorem Marked.predecessor (m : N.Marked s j) (h : ReflTransGen (N.Transfer s) l j) :
    N.Marked s l := by
  obtain ⟨a,e,b,r,z⟩ := m
  exact ⟨a,e,b,h.trans r,z⟩

omit [Fintype S] [Fintype I] in
theorem extraProduct {e : I} (src : projection s (N.src e) = unitCount i)
    (child : 0 < projection s (N.dst e) j) (ne : projection s (N.dst e) ≠ unitCount j) :
    i ∈ s ∧ ∃ k ∈ s, N.Production s (unitCount i) (unitCount j+unitCount k) := by
  have hi : i ∈ s := by
    by_contra out
    simpa [projection,unitCount,out] using! congrFun src i
  let a := projection s (N.dst e)
  have h (k) : unitCount j k ≤ a k := by
    by_cases g : k = j
    · subst k
      simpa [unitCount,a] using! child
    simp [unitCount,g]
  have w : ∃ k, unitCount j k < a k := by
    by_contra! f
    exact ne (funext fun k => le_antisymm (f k) (h k))
  obtain ⟨k,hk⟩ := w
  have m : k ∈ s := by
    by_contra out
    simp [a,projection,out] at hk
  refine ⟨hi,k,m,e,0,fun b hb => ?_,fun b hb => ?_⟩
  · simpa [projection,hb] using! (congrFun src b).symm
  by_cases eq : b = k
  · subst b
    simpa [unitCount,a,projection,m] using! hk
  simpa [unitCount,eq,a,projection,hb] using! h b

theorem markedBound (hq : ∀ a, 0 < q a) (lp : ∀ a, a ∉ s → 0 < L a)
    (mp : ∀ a, a ∉ s → 0 < M a) (hl : l ∈ s) (m : N.Marked s l) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ v : S → ℝ, (∀ a, 0 < v a) →
      (∀ a, a ∉ s → L a ≤ v a) → (∀ a, a ∉ s → v a ≤ M a) →
      (∀ a ∈ s, v a ≤ ε) → v l ≤ C*N.dissipation v q := by
  obtain ⟨i,e,j,path,src,child,back,ne⟩ := m
  obtain ⟨hi,k,hk,b⟩ := extraProduct src child ne
  exact controlledCycle hq lp mp hi hk hl b back path

end SpatialBarrier.Network

end

/-! ### UnaryClosure -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A : Finset S} {B : Finset A} {F : Finset (Finset A)}

omit [Fintype S] in
theorem restrictUnit {i : A} {a : S → ℕ} (b : projection A a = unitCount i.val) :
    restrictedCounts A a = unitCount i := by
  funext j
  by_cases e : j = i
  · subst j
    simpa [restrictedCounts,projection,i.property,unitCount] using! congrFun b i.val
  have n : j.val ≠ i.val := fun t => e (Subtype.ext t)
  simpa [restrictedCounts,projection,j.property,unitCount,e,n] using! congrFun b j.val

def singletonSet (A : Finset S) (B : Finset A) : Set (S → ℕ) :=
  {a | ∃ i ∈ B, a = unitCount i.val}

omit [Fintype S] in
theorem terminalClosed (g : terminalGroup (departureSupport (N.departure A)) B)
    (free : ∀ i ∈ B, ¬ N.Marked A i.val) :
    ∀ a b, a ∈ singletonSet A B →
      projectedArrow N.src N.dst (projection A) a b → b ∈ singletonSet A B := by
  rintro a b ⟨i,h,rfl⟩ ⟨e,s,rfl⟩
  let L := Finset.univ.filter fun j : A => 0 < restrictedCounts A (N.dst e) j
  have t : departureSupport (N.departure A) i L :=
    ⟨_,⟨e,restrictUnit s,rfl⟩,fun j => by simp [L]⟩
  obtain ⟨j,b,m⟩ := g.1.2 i h L t
  have p : 0 < projection A (N.dst e) j.val := by
    simpa [projection,j.property,restrictedCounts] using! (Finset.mem_filter.mp b).2
  refine ⟨j,m,?_⟩
  by_contra ne
  exact free i h ⟨i,e,j.val,.refl,s,p,terminalTransfer g j i m h,ne⟩

variable [Fintype E] {q : S → ℝ}

theorem Balanced.noUnary (h : N.Balanced q) (fam : terminalFamily (departureSupport (N.departure A)) F)
    (k : F) {i : S} (d : i ∈ donors A F) {j : A} (b : j ∈ k.val)
    (path : ReflTransGen (N.Transfer A) i j.val) (f : ¬ N.Marked A i) :
    ¬ ReflTransGen (fun x y => projectedArrow N.src N.dst (projection A)
      (unitCount x) (unitCount y)) i j.val := by
  have g := fam.1 _ k.property
  have free (a) (m : a ∈ k.val) : ¬ N.Marked A a.val :=
    fun t => f (t.predecessor (path.trans (terminalTransfer g j a b m)))
  apply noUnaryEntry _ (projectedReturn N.src N.dst (N.flux q) (N.fluxPos h.1) h.2
    (projection A)) _ (terminalClosed g free) unitCount i j.val _ ⟨j,b,rfl⟩
  rintro ⟨a,m,e⟩
  have ne := (Finset.mem_filter.mp d).2 k a m
  simpa [unitCount,Ne.symm ne] using! congrFun e i

end SpatialBarrier.Network

end

/-! ### NetworkActivity -/

section

open Real Relation
namespace SpatialBarrier.Network

variable {S I G : Type*} [Fintype S] [Fintype I] [Fintype G] [DecidableEq S]
    {s D : Finset S} {N : Network S I} {A Q : S → S → ℝ}
    {t : S → G → ℝ} {u L M q : S → ℝ} {i j : S} {X : G → ℝ} {v : ℝ}

def FreeColumns (N : Network S I) (s D : Finset S) (A : S → S → ℝ) :=
  ∀ i ∈ D, ¬ N.Marked s i → ∃ r : I → ℝ, (∀ e, 0 ≤ r e) ∧
    (∀ k, A k i = N.arrowColumn s i r k) ∧
    ∀ e, 0 < r e → projection s (N.src e) = unitCount i

theorem FreeColumns.priced (f : N.FreeColumns s D A)
    (inv : ∀ k ∈ D, ∀ a ∈ D, ∑ l ∈ D, Q k l*A l a = if k = a then -1 else 0)
    (z : ∀ a ∈ D, ∀ g, t a g = 0) (hj : j ∈ D) (free : ¬ N.Marked s j)
    (sm : ∀ a ∈ s, u a ≤ 1)
    (term : ∀ a ∉ D, missingPart s u a ≤ exp (∑ g, t a g*log (X g+v))) :
    N.Priced s u j X (yields D A Q t j) v := by
  apply pricedByInverse inv z hj sm term
  intro a b path
  obtain ⟨r,p,h,c⟩ := f a b (fun m => free (m.predecessor path))
  exact ⟨r,p,h,fun e ep => ⟨c e ep,fun k y back => by
    by_contra ne
    exact free ⟨a,e,k,path,c e ep,y,back,ne⟩⟩⟩

theorem networkActivity (hq : ∀ k, 0 < q k) (lp : ∀ k, k ∉ s → 0 < L k)
    (mp : ∀ k, k ∉ s → 0 < M k) (hi : i ∈ s) (hj : j ∈ s)
    (path : ReflTransGen (N.Transfer s) i j) :
    ∃ ε H : ℝ, 0 < ε ∧ 0 ≤ H ∧ ∀ (u : S → ℝ) (D : Finset S) (A Q : S → S → ℝ)
      (t : S → G → ℝ) (X : G → ℝ) (v T : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ s → L k ≤ u k) → (∀ k, k ∉ s → u k ≤ M k) →
      (∀ k ∈ s, u k ≤ ε) → 0 < v → j ∈ D → N.FreeColumns s D A →
      (∀ k ∈ D, ∀ a ∈ D, ∑ l ∈ D, Q k l*A l a = if k = a then -1 else 0) →
      (∀ a ∈ D, ∀ g, t a g = 0) →
      (∀ a ∉ D, missingPart s u a ≤ exp (∑ g, t a g*log (X g+v))) →
      0 < Correction.score X (yields D A Q t j) T v →
      u i ≤ H*(exp (-T)*v+N.dissipation u q) := by
  by_cases m : N.Marked s j
  · obtain ⟨ε,B,p,b,h⟩ := markedBound hq lp mp hi (m.predecessor path)
    refine ⟨ε,B,p,b,?_⟩
    intro y _ _ _ _ _ x _ a l r sm xp _ _ _ _ _ _
    exact (h y a l r sm).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) b)
  obtain ⟨H,p,h⟩ := activityControl (G := G) hq lp mp hi hj path (B := 0) le_rfl
  refine ⟨1,H,one_pos,p,?_⟩
  intro y U B P f Z x T a l r sm xp jU col inv z term act
  exact h y Z (yields U B P f j) x T a l r sm xp
    (Or.inr (col.priced inv z jU m sm term)) act

end SpatialBarrier.Network

end

/-! ### ExitMinimum -/

section

namespace SpatialBarrier

/-- A substochastic transfer with a path from every column to leakage
satisfies the minimum principle. Columns are sources. -/
theorem exitMinimum {ι : Type*} [Fintype ι] (P : ι → ι → ℝ)
    (pos : ∀ j i, 0 ≤ P j i) (sub : ∀ i, ∑ j, P j i ≤ 1)
    (leak : ∀ i, ∃ k, Relation.ReflTransGen (fun a b => 0 < P b a) i k ∧
      ∑ j, P j k < 1)
    (z : ι → ℝ) (supersol : ∀ i, ∑ j, z j * P j i ≤ z i) :
    ∀ i, 0 ≤ z i := by
  intro i
  by_contra! hi
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ z ⟨i, Finset.mem_univ i⟩
  have low (j : ι) := hm j (Finset.mem_univ j)
  have neg : z m < 0 := (low i).trans_lt hi
  have base (a : ι) : z m ≤ ∑ j, z m * P j a := by
    rw [← Finset.mul_sum]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr (sub a))]
  have term (a j : ι) : z m * P j a ≤ z j * P j a :=
    mul_le_mul_of_nonneg_right (low j) (pos j a)
  have propagate (k : ι) (path : Relation.ReflTransGen (fun a b => 0 < P b a) m k) :
      z k = z m := by
    induction path with
    | refl => rfl
    | @tail a b _ step ih =>
      apply le_antisymm _ (low b)
      by_contra! h
      have lt : ∑ j, z m * P j a < ∑ j, z j * P j a :=
        Finset.sum_lt_sum (fun j _ => term a j)
          ⟨b, Finset.mem_univ _, mul_lt_mul_of_pos_right h step⟩
      exact (lt_of_le_of_lt (base a) lt).not_ge ((supersol a).trans_eq ih)
  obtain ⟨k, path, hk⟩ := leak m
  have upper := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => term k j)).trans
    ((supersol k).trans_eq (propagate k path))
  rw [← Finset.mul_sum] at upper
  exact upper.not_gt (by simpa only [mul_one] using! mul_lt_mul_of_neg_left hk neg)

end SpatialBarrier

end

/-! ### ExitWeights -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def rowResidual (P : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun z i := z i - ∑ j, z j * P j i
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]

structure Leaky (P : ι → ι → ℝ) : Prop where
  pos : ∀ j i, 0 ≤ P j i
  sub : ∀ i, ∑ j, P j i ≤ 1
  leak : ∀ i, ∃ k, Relation.ReflTransGen (fun a b => 0 < P b a) i k ∧ ∑ j, P j k < 1

variable {P : ι → ι → ℝ}

theorem Leaky.injective (h : Leaky P) : Function.Injective (rowResidual P) := by
  have mono (x y : ι → ℝ) (he : rowResidual P x = rowResidual P y) : x ≤ y := by
    have hi : ∀ i, ∑ j, (y-x) j * P j i ≤ (y-x) i := by
      intro i
      have eq := congrFun he i
      change x i - ∑ j, x j * P j i = y i - ∑ j, y j * P j i at eq
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      linarith
    exact fun i => sub_nonneg.mp (exitMinimum P h.pos h.sub h.leak (y-x) hi i)
  exact fun x y e => le_antisymm (mono x y e) (mono y x e.symm)

/-- Solve all exit equations by linear algebra. The result covers
the empty state space and makes no spectral assumption. -/
theorem exitWeights {κ : Type*} [Fintype κ] (h : Leaky P) (E : κ → ι → ℝ)
    (ep : ∀ k i, 0 ≤ E k i) (mass : ∀ i, (∑ k, E k i) + ∑ j, P j i = 1) :
    ∃ W : κ → ι → ℝ, (∀ k i, 0 ≤ W k i) ∧
      (∀ k i, W k i = E k i + ∑ j, W k j * P j i) ∧ (∀ i, ∑ k, W k i = 1) ∧
      (∀ Z : κ → ι → ℝ, (∀ k i, Z k i = E k i + ∑ j, Z k j * P j i) → Z = W) := by
  have onto := LinearMap.surjective_of_injective h.injective
  choose W eq using fun k => onto (E k)
  have entry (k : κ) (i : ι) : W k i = E k i + ∑ j, W k j * P j i :=
    sub_eq_iff_eq_add.mp (congrFun (eq k) i)
  refine ⟨W,?_,entry,?_,?_⟩
  · intro k
    exact exitMinimum P h.pos h.sub h.leak (W k) (fun i => by linarith [ep k i,entry k i])
  · have one : (∑ k, W k) = (fun _ => (1 : ℝ)) := by
      apply h.injective
      rw [map_sum]
      funext i
      simp only [Finset.sum_apply, eq]
      change ∑ k, E k i = 1 - ∑ j, 1 * P j i
      simp only [one_mul]
      linarith [mass i]
    intro i
    simpa only [Finset.sum_apply] using! congrFun one i
  · intro Z hz
    funext k
    apply h.injective
    rw [eq]
    funext i
    exact sub_eq_iff_eq_add.mpr (hz k i)

end SpatialBarrier

end

/-! ### WalkLength -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def walk (P : ι → ι → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => ∑ j, walk P n j * P j i

noncomputable def walkMass (P : ι → ι → ℝ) (n : ℕ) := ∑ i, walk P n i

noncomputable def walkLength (P : ι → ι → ℝ) (n : ℕ) (i : ι) :=
  1 + ∑ k ∈ Finset.range n, walk P (k+1) i

variable {P : ι → ι → ℝ}

theorem walkPos (p : ∀ j i, 0 ≤ P j i) (n : ℕ) (i : ι) : 0 ≤ walk P n i := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih => exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (p j i)

theorem walkSubmultiplicative (p : ∀ j i, 0 ≤ P j i) (m n : ℕ) :
    walkMass P (m+n) ≤ walkMass P m * walkMass P n := by
  have bound (k : ℕ) (i : ι) : walk P (m+k) i ≤ walkMass P m * walk P k i := by
    induction k generalizing i with
    | zero =>
      rw [Nat.add_zero, show walk P 0 i = 1 from rfl, mul_one]
      exact Finset.single_le_sum (fun j _ => walkPos p m j) (Finset.mem_univ i)
    | succ k ih =>
      rw [← Nat.add_assoc, show walk P (m+k+1) i = ∑ j, walk P (m+k) j * P j i from rfl,
        show walk P (k+1) i = ∑ j, walk P k j * P j i from rfl, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih j) (p j i)
  unfold walkMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => bound n i

theorem longWalk (p : ∀ j i, 0 ≤ P j i) (n : ℕ) (i : ι)
    (big : 1/4 ≤ walk P (n+1) i) :
    (n : ℝ) ≤ 2 * ∑ j, walkLength P n j := by
  have hi : 1/4 ≤ walkMass P (n+1) := big.trans
    (Finset.single_le_sum (fun j _ => walkPos p _ j) (Finset.mem_univ i))
  let f := fun k => walkMass P (k+1)
  have pair (k : ℕ) (hk : k ∈ Finset.range n) : 1 ≤ f k + f (n-1-k) := by
    have lt := Finset.mem_range.mp hk
    have eq : n+1 = (k+1)+(n-1-k+1) := by omega
    rw [eq] at hi
    have up : 1/4 ≤ f k * f (n-1-k) := hi.trans (walkSubmultiplicative p _ _)
    have pos (a : ℕ) : 0 ≤ f a := Finset.sum_nonneg fun j _ => walkPos p _ j
    nlinarith only [up, pos k, pos (n-1-k), sq_nonneg (f k - f (n-1-k))]
  have l := Finset.sum_le_sum pair
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect f, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, ← two_mul] at l
  refine l.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold f walkMass
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left zero_le_one

theorem walkResidual (P : ι → ι → ℝ) (n : ℕ) (i : ι) :
    walkLength P n i - ∑ j, walkLength P n j * P j i = 1 - walk P (n+1) i := by
  induction n with
  | zero => simp [walkLength, walk]
  | succ n ih =>
    have step (j : ι) : walkLength P (n+1) j = walkLength P n j + walk P (n+1) j := by
      unfold walkLength
      rw [Finset.sum_range_succ, add_assoc]
    simp_rw [step, add_mul, Finset.sum_add_distrib]
    rw [show walk P (n+1+1) i = ∑ j, walk P (n+1) j * P j i from rfl]
    linarith

end SpatialBarrier

end

/-! ### WalkShift -/

section

open Real

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def walkShift (P : ι → ι → ℝ) (n : ℕ) (i : ι) :=
  walk P (n+1) i * smoothTransition (4 * walk P (n+1) i - 1) / walkLength P n i

noncomputable def shiftedRow (P : ι → ι → ℝ) (k v : ι → ℝ) (i : ι) :=
  (1 + k i) * v i - ∑ j, v j * P j i

variable {P : ι → ι → ℝ}

theorem walkLengthOne (p : ∀ j i, 0 ≤ P j i) (n : ℕ) (i : ι) :
    1 ≤ walkLength P n i :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => walkPos p _ _)

theorem shiftNonneg (p : ∀ j i, 0 ≤ P j i) (n : ℕ) (i : ι) :
    0 ≤ walkShift P n i := div_nonneg (mul_nonneg (walkPos p _ _) (smoothTransition.nonneg _))
      (zero_le_one.trans (walkLengthOne p n i))

theorem shiftLarge (p : ∀ j i, 0 ≤ P j i) (n : ℕ) (i : ι) (h : 0 < walkShift P n i) :
    (n : ℝ) ≤ 2 * ∑ j, walkLength P n j := by
  apply longWalk p n i
  by_contra! small
  have eq := smoothTransition.zero_of_nonpos (show 4 * walk P (n+1) i - 1 ≤ 0 by linarith)
  simp [walkShift,eq] at h

theorem shiftedLength (p : ∀ j i, 0 ≤ P j i) (n : ℕ) (i : ι) :
    1/2 ≤ shiftedRow P (walkShift P n) (walkLength P n) i ∧
      shiftedRow P (walkShift P n) (walkLength P n) i ≤ 1 := by
  have pos := walkPos p (n+1) i
  have nz := (zero_lt_one.trans_le (walkLengthOne p n i)).ne'
  have h := walkResidual P n i
  unfold shiftedRow walkShift
  rw [add_mul, one_mul, div_mul_cancel₀ _ nz]
  constructor
  · rcases le_total (walk P (n+1) i) (1/2) with l|l
    · linarith only [h,l,mul_nonneg pos (smoothTransition.nonneg (4 * walk P (n+1) i - 1))]
    rw [smoothTransition.one_of_one_le (by linarith)]
    linarith
  · linarith only [h, mul_le_of_le_one_right pos (smoothTransition.le_one (4 * walk P (n+1) i - 1))]

end SpatialBarrier

end

/-! ### ShiftedInverse -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def shiftOp (P : ι → ι → ℝ) (k : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := shiftedRow P k
  map_add' x y := by
    ext i
    simp only [shiftedRow, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    ext i
    simp only [shiftedRow, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
      mul_assoc]
    ring

variable {P : ι → ι → ℝ} {k L : ι → ℝ}

theorem shiftedMinimum (p : ∀ j i, 0 ≤ P j i) (lp : ∀ i, 0 < L i)
    (h : ∀ i, 0 < shiftedRow P k L i) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ shiftedRow P k v i) : ∀ i, 0 ≤ v i := by
  intro i
  by_contra! neg
  obtain ⟨m,_,lo⟩ := Finset.exists_min_image Finset.univ (fun j => v j / L j)
    ⟨i,Finset.mem_univ i⟩
  let a := v m / L m
  have an : a < 0 := (lo i (Finset.mem_univ i)).trans_lt (div_neg_of_neg_of_pos neg (lp i))
  have low (j : ι) : a * L j ≤ v j := (le_div_iff₀ (lp j)).mp (lo j (Finset.mem_univ j))
  have le := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_right (low j) (p j m)
  have eq : a * L m = v m := div_mul_cancel₀ _ (lp m).ne'
  have gt := mul_neg_of_neg_of_pos an (h m)
  have ge := hv m
  unfold shiftedRow at gt ge
  simp_rw [mul_assoc] at le
  rw [← Finset.mul_sum] at le
  rw [mul_sub,mul_left_comm,eq] at gt
  linarith only [le,gt,ge]

theorem shiftedBijective (p : ∀ j i, 0 ≤ P j i) (lp : ∀ i, 0 < L i)
    (h : ∀ i, 0 < shiftedRow P k L i) : Function.Bijective (shiftOp P k) := by
  have inj : Function.Injective (shiftOp P k) := by
    have le (x y : ι → ℝ) (e : shiftOp P k x = shiftOp P k y) : x ≤ y := by
      have zero : shiftOp P k (y-x) = 0 := by rw [map_sub,e,sub_self]
      have nn := shiftedMinimum p lp h (y-x) (fun i => le_of_eq (congrFun zero i).symm)
      exact fun i => sub_nonneg.mp (nn i)
    exact fun x y e => le_antisymm (le x y e) (le y x e.symm)
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

theorem walkSolution (p : ∀ j i, 0 ≤ P j i) (n : ℕ) (b : ι → ℝ) (bn : ∀ i, 0 ≤ b i) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ shiftedRow P (walkShift P n) v = b ∧
      ∀ w, shiftedRow P (walkShift P n) w = b → w = v := by
  have lp (i : ι) := zero_lt_one.trans_le (walkLengthOne p n i)
  have h (i : ι) := (by norm_num : (0:ℝ) < 1/2).trans_le (shiftedLength p n i).1
  have bij := shiftedBijective p lp h
  obtain ⟨v,eq⟩ := bij.2 b
  refine ⟨v,shiftedMinimum p lp h v ?_,eq,fun w hw => bij.1 (hw.trans eq.symm)⟩
  intro i
  exact (bn i).trans_eq (congrFun eq i).symm

end SpatialBarrier

end

/-! ### BlockMinimum -/

section

open Relation
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def blockOf (R : ι → ι → Prop) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun j => ReflTransGen R i j ∧ ReflTransGen R j i

theorem memBlock {R : ι → ι → Prop} {i j : ι} :
    j ∈ blockOf R i ↔ ReflTransGen R i j ∧ ReflTransGen R j i := by
  classical
  simp [blockOf]

def afterBlock (R : ι → ι → Prop) (j i : ι) :=
  ReflTransGen R i j ∧ ¬ReflTransGen R j i

theorem blockOrder (R : ι → ι → Prop) : WellFounded (afterBlock R) := by
  have : Std.Irrefl (afterBlock R) := ⟨fun _ h => h.2 .refl⟩
  have : IsTrans ι (afterBlock R) :=
    ⟨fun _ _ _ a b => ⟨b.1.trans a.1,fun c => a.2 (c.trans b.1)⟩⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem blockMinimum (R : ι → ι → Prop) (P : ι → ι → ℝ) (k : ι → ℝ)
    (p : ∀ j i, 0 ≤ P j i) (edges : ∀ j i, 0 < P j i → R i j)
    (blocks : ∀ i, ∀ z : blockOf R i → ℝ,
      (∀ a, 0 ≤ shiftedRow (fun j l => P j.val l.val) (fun j => k j.val) z a) →
      ∀ a, 0 ≤ z a)
    (v : ι → ℝ) (h : ∀ i, 0 ≤ shiftedRow P k v i) : ∀ i, 0 ≤ v i := by
  classical
  intro i
  induction i using (blockOrder R).induction with
  | h i ih =>
    refine blocks i (fun j => v j.val) ?_ ⟨i,memBlock.mpr ⟨.refl,.refl⟩⟩
    intro a
    have sub : (∑ j ∈ blockOf R i, v j*P j a.val) ≤ ∑ j, v j*P j a.val := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro j _ off
      rcases (p j a.val).eq_or_lt with e|e
      · rw [← e,mul_zero]
      have reach := (memBlock.mp a.property).1.tail (edges j _ e)
      exact mul_nonneg (ih j ⟨reach,fun b => off (memBlock.mpr ⟨reach,b⟩)⟩) e.le
    have t := sub.trans (sub_nonneg.mp (h a.val))
    exact sub_nonneg.mpr ((Finset.sum_attach _ (fun j => v j*P j a.val)).trans_le t)

end SpatialBarrier

end

/-! ### MixedShift -/

section

open Relation
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def blockPart (R : ι → ι → Prop) (P : ι → ι → ℝ) (j i : ι) : ℝ := by
  classical
  exact if j ∈ blockOf R i then P j i else 0

noncomputable def mixedShift (R : ι → ι → Prop) (C : ι → Prop)
    (P : ι → ι → ℝ) (n : ℕ) (i : ι) : ℝ := by
  classical
  exact if C i then walkShift (blockPart R P) n i else 0

variable {R : ι → ι → Prop} {C : ι → Prop} {P : ι → ι → ℝ}

theorem blockPartNonneg (R : ι → ι → Prop) (p : ∀ j i, 0 ≤ P j i) :
    ∀ j i, 0 ≤ blockPart R P j i := by
  intro j i
  unfold blockPart
  split
  · exact p _ _
  · exact le_rfl

theorem blockSum (P : ι → ι → ℝ) (v : ι → ℝ) {i : ι} (a : blockOf R i) :
    ∑ j, v j * blockPart R P j a.val =
    ∑ j : blockOf R i, v j.val * P j.val a.val := by
  classical
  obtain ⟨x,y⟩ := memBlock.mp a.property
  have eq : blockOf R a.val = blockOf R i := by
    ext j
    rw [memBlock,memBlock]
    exact ⟨fun h => ⟨x.trans h.1,h.2.trans y⟩, fun h => ⟨y.trans h.1,h.2.trans x⟩⟩
  refine Eq.trans ?_ (Finset.sum_attach (blockOf R i) (fun j => v j * P j a.val)).symm
  simp [blockPart,eq]

structure MixedBlocks (R : ι → ι → Prop) (C : ι → Prop) (P : ι → ι → ℝ) : Prop where
  pos : ∀ j i, 0 ≤ P j i
  edges : ∀ j i, 0 < P j i → R i j
  stable : ∀ i j, j ∈ blockOf R i → (C j ↔ C i)
  leak : ∀ i, ¬ C i → Leaky (fun j l : blockOf R i => P j.val l.val)

theorem MixedBlocks.minimum (h : MixedBlocks R C P) (n : ℕ) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ shiftedRow P (mixedShift R C P n) v i) : ∀ i, 0 ≤ v i := by
  classical
  refine blockMinimum R P _ h.pos h.edges ?_ v hv
  intro i z hz
  by_cases c : C i
  · have p := blockPartNonneg R h.pos
    refine shiftedMinimum (ι := ↥(blockOf R i)) (P := fun j l => P j.val l.val)
      (k := fun j => mixedShift R C P n j.val) (fun j l => h.pos j.val l.val)
      (L := fun j => walkLength (blockPart R P) n j.val)
      (fun a => zero_lt_one.trans_le (walkLengthOne p n a.val)) ?_ z hz
    intro a
    have t := (by norm_num : (0:ℝ) < 1/2).trans_le (shiftedLength p n a.val).1
    unfold shiftedRow at t ⊢
    rw [blockSum P _ a] at t
    simpa only [mixedShift,ite_eq_left ((h.stable i _ a.property).mpr c)] using! t
  · have l := h.leak i c
    refine exitMinimum (fun j l : blockOf R i => P j.val l.val) l.pos l.sub l.leak z ?_
    intro a
    have off := mt (h.stable i _ a.property).mp c
    simpa [mixedShift,off] using! sub_nonneg.mp (hz a)

theorem MixedBlocks.bijective (h : MixedBlocks R C P) (n : ℕ) :
    Function.Bijective (shiftOp P (mixedShift R C P n)) := by
  let A := shiftOp P (mixedShift R C P n)
  have le (x y : ι → ℝ) (e : A x = A y) : x ≤ y := by
    have zero : A (y-x) = 0 := by rw [map_sub,e,sub_self]
    have nn := h.minimum n (y-x) (fun i => le_of_eq (congrFun zero i).symm)
    exact fun i => sub_nonneg.mp (nn i)
  have inj : Function.Injective A := fun x y e => le_antisymm (le x y e) (le y x e.symm)
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

end SpatialBarrier

end

/-! ### BlockLeak -/

section

open Relation
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] {R : ι → ι → Prop} {P : ι → ι → ℝ}

theorem blockPath {i : ι} (a b : blockOf R i) :
    ReflTransGen (fun x y : blockOf R i => R x.val y.val) a b := by
  have r := (memBlock.mp a.property).2.trans (memBlock.mp b.property).1
  suffices ∀ j, ReflTransGen R a.val j → ∀ h : j ∈ blockOf R i,
      ReflTransGen (fun x y : blockOf R i => R x.val y.val) a ⟨j,h⟩ from this b.val r b.property
  intro j path
  induction path with
  | refl => exact fun _ => .refl
  | @tail x y t e ih =>
    intro h
    have u : x ∈ blockOf R i := memBlock.mpr
      ⟨(memBlock.mp a.property).1.trans t,(memBlock.mp h).2.head e⟩
    exact (ih u).tail e

theorem blockLeaky (p : ∀ j i, 0 ≤ P j i) (edges : ∀ i j, R i j → 0 < P j i)
    (i : ι) (sub : ∀ a ∈ blockOf R i, ∑ j ∈ blockOf R i, P j a ≤ 1)
    (leak : ∃ a ∈ blockOf R i, ∑ j ∈ blockOf R i, P j a < 1) :
    Leaky (fun j l : blockOf R i => P j.val l.val) := by
  obtain ⟨a,ha,t⟩ := leak
  refine ⟨fun _ _ => p _ _,fun b => (Finset.sum_attach _ (fun j => P j b.val)).trans_le
    (sub b.val b.property),?_⟩
  intro b
  refine ⟨⟨a,ha⟩,?_,(Finset.sum_attach _ (fun j => P j a)).trans_lt t⟩
  exact (blockPath b ⟨a,ha⟩).lift (p := fun x y : blockOf R i => 0 < P y.val x.val) id
    (fun x y e => edges x.val y.val e)

end SpatialBarrier

end

/-! ### DonorRouting -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
  {A D : Finset S} {r : S → E → ℝ} {d : ℝ}

def route (N : Network S E) (A D : Finset S) (i j : S) :=
  i = j ∨ i ∈ D ∧ ∃ e, projection A (N.src e) = unitCount i ∧ 0 < projection A (N.dst e) j

noncomputable def routing (N : Network S E) (A D : Finset S) (r : S → E → ℝ)
    (d : ℝ) (j i : S) :=
  (if j = i then 1 else 0) + padded D (fun l k => N.arrowColumn A k (r k) l) j i / d

structure Routed (N : Network S E) (A D : Finset S) (r : S → E → ℝ) (d : ℝ) : Prop where
  large : 1 < d
  pos : ∀ i ∈ D, ∀ e, 0 ≤ r i e
  support : ∀ i ∈ D, ∀ e, 0 < r i e ↔ projection A (N.src e) = unitCount i
  bound : ∀ i ∈ D, ∑ e, r i e < d

omit [Fintype S] [Fintype E] in
theorem routeTransfer {i j : S} (h : ReflTransGen (N.route A D) i j) :
    ReflTransGen (N.Transfer A) i j := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    rcases e with rfl|⟨_,_,u,b⟩
    · exact ih
    exact ih.tail (N.transferOfProjection u b)

omit [Fintype S] [Fintype E] in
theorem routeFixed {i j : S} (x : i ∉ D) (h : ReflTransGen (N.route A D) i j) :
    j = i := by
  induction h with
  | refl => rfl
  | tail _ e ih =>
    rcases e with rfl|⟨y,_⟩
    · exact ih
    exact (x (ih ▸ y)).elim

omit [Fintype S] in
theorem Routed.diagonal (h : N.Routed A D r d) (i : S) :
    0 < N.routing A D r d i i := by
  have dp := zero_lt_one.trans h.large
  unfold routing padded
  rw [ite_eq_left rfl,ite_eq_left rfl]
  by_cases b : i ∈ D
  · rw [ite_eq_left b,add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ dp]
    have t : -(∑ e, r i e) ≤ N.arrowColumn A i (r i) i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      simp only [ite_true,mul_sub,mul_one]
      linarith only [mul_nonneg (h.pos i b e)
        (Nat.cast_nonneg (α := ℝ) (projection A (N.dst e) i))]
    exact lt_of_lt_of_le (by linarith [h.bound i b]) t
  rw [ite_eq_right b,add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ dp]
  linarith [h.large]

end SpatialBarrier.Network

end

/-! ### ResidentRates -/

section

open scoped ContDiff
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] (N : Network S E)
    (A : Finset S) {u M : S → ℝ}

noncomputable def singletonRates (u : S → ℝ) (i : S) (e : E) : ℝ := by
  classical
  exact if projection A (N.src e) = unitCount i then N.flux (residentPart A u) e else 0

noncomputable def rateScale (M : S → ℝ) := 2 + ∑ e, N.flux (residentPart A M) e

theorem physicalRouting (D : Finset S) (p : ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ i, i ∉ A → u i ≤ M i) :
    N.Routed A D (N.singletonRates A u) (N.rateScale A M) := by
  classical
  have t := N.fluxPos (residentPos A p)
  have m := N.fluxPos (residentPos A (L := M) (fun i b => (p i b).trans_le (ub i b)))
  have q := Finset.sum_nonneg (s := Finset.univ) fun e _ => (m e).le
  refine ⟨by unfold rateScale; linarith,?_,?_,?_⟩
  · intro i _ e
    unfold singletonRates
    split
    · exact (t e).le
    · exact le_rfl
  · intro i _ e
    by_cases b : projection A (N.src e) = unitCount i
    · simp [singletonRates,b,t e]
    simp [singletonRates,b]
  intro i _
  refine lt_of_le_of_lt (Finset.sum_le_sum fun e _ => ?_)
    (show ∑ e, N.flux (residentPart A M) e < N.rateScale A M by unfold rateScale; linarith)
  unfold singletonRates
  split
  · apply mul_le_mul_of_nonneg_left _ (N.positive e).le
    refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (residentPos A p j).le _)
      (fun j _ => pow_le_pow_left₀ (residentPos A p j).le ?_ _)
    by_cases h : j ∈ A
    · simp [residentPart,h]
    simpa [residentPart,h] using! ub j h
  exact (m e).le

theorem singletonSmooth : ContDiff ℝ ∞ (N.singletonRates A) := by
  classical
  have a : ContDiff ℝ ∞ (residentPart A) := by
    apply contDiff_pi.mpr
    intro i
    by_cases b : i ∈ A
    · simp only [residentPart,ite_eq_left b]
      exact contDiff_const
    simp only [residentPart,ite_eq_right b]
    fun_prop
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro e
  by_cases b : projection A (N.src e) = unitCount i
  · simp only [singletonRates,ite_eq_left b,flux,monomial]
    fun_prop
  simp only [singletonRates,ite_eq_right b]
  exact contDiff_const

end SpatialBarrier.Network

end

/-! ### AnchoredRates -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

/-- The last term fixes the constant mode and lets us recover
stationary weights by evaluation at a single reference state. -/
noncomputable def anchored (J : ι → ι → ℝ) (r : ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun z i := (∑ j, J j i * (z i - z j)) + z r
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

structure StrongRates (J : ι → ι → ℝ) : Prop where
  pos : ∀ j i, 0 ≤ J j i
  path : ∀ i j, Relation.ReflTransGen (fun a b => 0 < J b a) i j

variable {J : ι → ι → ℝ}

theorem StrongRates.anchorNonneg (h : StrongRates J) (r : ι) (z : ι → ℝ)
    (hz : ∀ i, 0 ≤ anchored J r z i) : 0 ≤ z r := by
  obtain ⟨m,_,low⟩ := Finset.exists_min_image Finset.univ z ⟨r, Finset.mem_univ r⟩
  have le : ∑ j, J j m * (z m - z j) ≤ 0 := Finset.sum_nonpos fun j hj =>
    mul_nonpos_of_nonneg_of_nonpos (h.pos j m) (sub_nonpos.mpr (low j hj))
  have hm : 0 ≤ (∑ j, J j m * (z m - z j)) + z r := hz m
  linarith

theorem StrongRates.anchorBijective (h : StrongRates J) (r : ι) :
    Function.Bijective (anchored J r) := by
  have ker (z : ι → ℝ) (hz : anchored J r z = 0) : z = 0 := by
    have zr : z r = 0 := by
      have a := h.anchorNonneg r z (by simp [hz])
      have b := h.anchorNonneg r (-z) (by simp [hz])
      exact le_antisymm (neg_nonneg.mp b) a
    obtain ⟨m,_,low⟩ := Finset.exists_min_image Finset.univ z ⟨r, Finset.mem_univ r⟩
    have same (i : ι) (p : Relation.ReflTransGen (fun a b => 0 < J b a) m i) :
        z i = z m := by
      induction p with
      | refl => rfl
      | @tail a b _ e ih =>
        refine le_antisymm ?_ (low b (Finset.mem_univ _))
        by_contra! bad
        have zero : (∑ j, J j a * (z a - z j)) + z r = 0 := congrFun hz a
        have lt : (∑ j, J j a * (z a - z j)) < ∑ _j : ι, (0 : ℝ) := by
          refine Finset.sum_lt_sum ?_ ⟨b,Finset.mem_univ _,?_⟩
          · intro j hj
            exact mul_nonpos_of_nonneg_of_nonpos (h.pos _ _) (sub_nonpos.mpr (ih.trans_le (low j hj)))
          · exact mul_neg_of_pos_of_neg e (sub_neg.mpr (ih.trans_lt bad))
        rw [Finset.sum_const_zero] at lt
        linarith
    funext i
    exact (same i (h.path m i)).trans ((same r (h.path m r)).symm.trans zr)
  have inj : Function.Injective (anchored J r) := by
    intro x y eq
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub, eq, sub_self]))
  exact ⟨inj, LinearMap.surjective_of_injective inj⟩

end SpatialBarrier

end

/-! ### StationaryRates -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def imbalance (J : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :=
  (∑ j, J j i) * u i - ∑ j, J i j * u j

/-- Pair the balance defect with an arbitrary test on states. -/
theorem defectPair (J : ι → ι → ℝ) (r : ι) (z u : ι → ℝ) :
    ∑ i, u i * anchored J r z i =
      (∑ i, z i * imbalance J u i) + (∑ i, u i) * z r := by
  have cross : (∑ i, ∑ j, u i * (J j i * z j)) = ∑ i, ∑ j, z i * (J i j * u j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  change (∑ i, u i * ((∑ j, J j i * (z i - z j)) + z r)) = _
  simp only [imbalance, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [cross]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {J : ι → ι → ℝ}

/-- The reference row of the inverse of the anchored operator
represents evaluation at the reference on the original test. -/
theorem StrongRates.stationary (h : StrongRates J) (r : ι) :
    ∃ statLaw : ι → ℝ, (∀ i, 0 < statLaw i) ∧ (∑ i, statLaw i) = 1 ∧
      (∀ i, imbalance J statLaw i = 0) ∧
      (∀ u, (∀ i, imbalance J u i = 0) → ∀ i, u i = (∑ j, u j) * statLaw i) := by
  classical
  let A := LinearEquiv.ofBijective (anchored J r) (h.anchorBijective r)
  let e := fun i : ι => fun j => if i = j then (1 : ℝ) else 0
  let z := fun i => A.symm (e i)
  let statLaw := fun i => z i r
  have inv (i : ι) : anchored J r (z i) = e i := A.apply_symm_apply (e i)
  have nn (i : ι) : 0 ≤ statLaw i := by
    apply h.anchorNonneg r (z i)
    rw [inv]
    intro j
    unfold e
    split <;> norm_num
  have ev (f : ι → ℝ) : ∑ i, statLaw i * f i = A.symm f r := by
    have decomp : (∑ i, f i • e i) = f := by
      ext j
      simp [Finset.sum_apply, e, mul_ite]
    conv => rhs; rw [← decomp, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have repr (v : ι → ℝ) : ∑ i, statLaw i * anchored J r v i = v r :=
    (ev _).trans (congrFun (A.symm_apply_apply v) r)
  have mass : ∑ i, statLaw i = 1 := by
    simpa [anchored] using! repr (fun _ => 1)
  have bal (i : ι) : imbalance J statLaw i = 0 := by
    have b := repr (e i)
    rw [defectPair, mass, one_mul] at b
    simpa [e, ite_mul] using! b
  have positive : ∃ i, 0 < statLaw i := by
    by_contra! no
    have q := Finset.sum_nonpos (s := Finset.univ) (fun i _ => no i)
    linarith
  obtain ⟨a,ha⟩ := positive
  refine ⟨statLaw,?_,mass,bal,?_⟩
  · intro i
    have step (k : ι) (p : Relation.ReflTransGen (fun x y => 0 < J y x) a k) :
        0 < statLaw k := by
      induction p with
      | refl => exact ha
      | @tail b c _ e ih =>
        have l := Finset.single_le_sum (f := fun j => J c j * statLaw j)
          (fun j _ => mul_nonneg (h.pos c j) (nn j)) (Finset.mem_univ b)
        have t := bal c
        unfold imbalance at t
        by_contra! bad
        rw [le_antisymm bad (nn c), mul_zero] at t
        linarith [mul_pos e ih]
    exact step i (h.path a i)
  · intro u hu i
    have b := defectPair J r (z i) u
    rw [inv] at b
    simpa [e,mul_ite,hu,statLaw] using! b

end SpatialBarrier

end

/-! ### SmoothStationary -/

section

open scoped ContDiff
open ContinuousLinearMap

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def rateOp (J : ι → ι → ℝ) (r : ι) :=
  LinearMap.toContinuousLinearMap (anchored J r)

private noncomputable def rateLinear (r : ι) :
    (ι → ι → ℝ) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun J := rateOp J r - rateOp 0 r
  map_add' P Q := by
    ext z i
    simp [rateOp, anchored, add_mul, Finset.sum_add_distrib]
  map_smul' a J := by
    ext z i
    simp [rateOp, anchored, Finset.mul_sum, mul_assoc]

theorem rateOpSmooth (r : ι) : ContDiff ℝ ∞ (fun J => rateOp J r) := by
  have eq : (fun J => rateOp J r) = (fun J => LinearMap.toContinuousLinearMap
      (rateLinear r) J + rateOp 0 r) := by
    funext J
    exact (sub_add_cancel _ _).symm
  rw [eq]
  exact (LinearMap.toContinuousLinearMap (rateLinear r)).contDiff.add contDiff_const

variable {J : ι → ι → ℝ}

theorem StrongRates.invertible (h : StrongRates J) (r : ι) : (rateOp J r).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (anchored J r) (h.anchorBijective r)).toContinuousLinearEquiv, rfl⟩

variable [DecidableEq ι]

noncomputable def ratePotential (J : ι → ι → ℝ) (r i : ι) :=
  (rateOp J r).inverse (fun j => if i = j then 1 else 0)

theorem StrongRates.potentialSmooth (h : StrongRates J) (r i : ι) :
    ContDiffAt ℝ ∞ (fun P => ratePotential P r i) J := by
  have k : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (rateOp J r) :=
    (h.invertible r).contDiffAt_map_inverse
  have a : ContDiffAt ℝ ∞ (fun P => (rateOp P r).inverse) J :=
    ContDiffAt.fun_comp (g := ContinuousLinearMap.inverse)
      (f := fun P => rateOp P r) J k (rateOpSmooth r).contDiffAt
  exact a.clm_apply contDiffAt_const

/-- The same smooth inverse gives the probability and the precise
linear error in the stationary approximation. -/
theorem StrongRates.potentialIdentity (h : StrongRates J) (r i : ι) (u : ι → ℝ) :
    u i - (∑ j, u j) * ratePotential J r i r =
      ∑ j, ratePotential J r i j * imbalance J u j := by
  have eq : anchored J r (ratePotential J r i) = fun j => if i = j then 1 else 0 :=
    (h.invertible r).self_apply_inverse _
  have a := defectPair J r (ratePotential J r i) u
  rw [eq] at a
  exact sub_eq_iff_eq_add.mpr (by simpa [mul_ite] using! a)

end SpatialBarrier

end

/-! ### StationaryError -/

section

open Real

namespace SpatialBarrier

theorem rootCancel (u M p K : ℝ) (hu : 0 ≤ u) (hm : 0 ≤ M)
    (hp : 0 < p) (hk : 0 ≤ K) (err : |u - M*p| ≤ K * √M) :
    |√(u/p) - √M| ≤ K / p := by
  rcases hm.eq_or_lt with h|h
  · subst M
    have z : u = 0 := by simpa [abs_eq_zero] using! err
    rw [z, zero_div, sqrt_zero, sub_zero, abs_zero]
    exact div_nonneg hk hp.le
  have eq : |√(u/p) - √M| * (√(u/p) + √M) = |u - M*p| / p := by
    calc
      _ = |(√(u/p) - √M) * (√(u/p) + √M)| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ √(u/p) + √M by positivity)]
      _ = |(u - M*p)/p| := by
        rw [show (√(u/p) - √M) * (√(u/p) + √M) = (√(u/p))^2 - (√M)^2 by ring,
          sq_sqrt (by positivity), sq_sqrt hm]
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos hp]
  apply le_of_mul_le_mul_right _ (show 0 < √M by positivity)
  calc
    _ ≤ |√(u/p) - √M| * (√(u/p) + √M) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) (abs_nonneg _)
    _ = |u - M*p| / p := eq
    _ ≤ K * √M / p := div_le_div_of_nonneg_right err hp.le
    _ = _ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ι → ι → ℝ}

noncomputable def stationaryWeight (J : ι → ι → ℝ) (r i : ι) := ratePotential J r i r

theorem StrongRates.weightLaw (h : StrongRates J) (r : ι) :
    (∀ i, 0 < stationaryWeight J r i) ∧ (∑ i, stationaryWeight J r i) = 1 ∧
      ∀ i, imbalance J (stationaryWeight J r) i = 0 := by
  obtain ⟨statLaw,hp,mass,hb,_⟩ := h.stationary r
  have eq : statLaw = stationaryWeight J r := by
    ext i
    have a := h.potentialIdentity r i statLaw
    simpa [mass,hb,stationaryWeight,sub_eq_zero] using! a
  rw [← eq]
  exact ⟨hp,mass,hb⟩

/-- The numerator in the root error vanishes at zero group mass.
The inverse row norm is explicit and continuous on strongly connected rates. -/
theorem StrongRates.rootError (h : StrongRates J) (r i : ι) (u : ι → ℝ)
    (hu : ∀ j, 0 ≤ u j) (D : ℝ) (hd : 0 ≤ D)
    (err : ∀ j, |imbalance J u j| ≤ D * √(∑ k, u k)) :
    |√(u i / stationaryWeight J r i) - √(∑ k, u k)| ≤
      ((∑ j, |ratePotential J r i j|) * D) / stationaryWeight J r i := by
  have hm : 0 ≤ ∑ k, u k := Finset.sum_nonneg fun k _ => hu k
  refine rootCancel _ _ _ _ (hu i) hm ((h.weightLaw r).1 i) (by positivity) ?_
  unfold stationaryWeight
  rw [h.potentialIdentity, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (err j) (abs_nonneg _)

/-- Uniform version on a compact set of rate arrays. The set need
not have a common list of positive entries. -/
theorem uniformRootError (A : Set (ι → ι → ℝ)) (ha : IsCompact A)
    (strong : ∀ J ∈ A, StrongRates J) (r i : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J ∈ A, ∀ u : ι → ℝ, (∀ j, 0 ≤ u j) →
      ∀ D : ℝ, 0 ≤ D → (∀ j, |imbalance J u j| ≤ D * √(∑ k, u k)) →
      |√(u i / stationaryWeight J r i) - √(∑ k, u k)| ≤ C * D := by
  let F := fun P => (∑ j, |ratePotential P r i j|) / stationaryWeight P r i
  have cf : ContinuousOn F A := by
    intro P hp
    have h := strong P hp
    have a (j : ι) : ContinuousAt (fun Q => ratePotential Q r i j) P :=
      (continuous_apply j).continuousAt.comp (h.potentialSmooth r i).continuousAt
    apply ContinuousAt.continuousWithinAt
    have c : ContinuousAt (fun Q => ∑ j, |ratePotential Q r i j|) P := by
      fun_prop
    exact c.div (a r) ((h.weightLaw r).1 i).ne'
  obtain ⟨B,hB⟩ := ha.exists_bound_of_continuousOn cf
  refine ⟨|B|, abs_nonneg _,?_⟩
  intro P hp u hu D hd he
  refine ((strong P hp).rootError r i u hu D hd he).trans ?_
  have b : F P ≤ |B| := (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans ((hB P hp).trans (le_abs_self B)))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right b hd

end SpatialBarrier

end

/-! ### TerminalPick -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {u : S → ℝ}

def Picks (N : Network S E) (A : Finset S) (B : Finset A) (p : E → B) :=
  ∀ i : B, ∀ e, projection A (N.src e) = unitCount i.val.val →
    0 < projection A (N.dst e) (p e).val.val

omit [Fintype S] [Fintype E] in
theorem terminalPick (g : terminalGroup (departureSupport (N.departure A)) B) :
    ∃ p, N.Picks A B p := by
  classical
  have h (e : E) : ∃ j : B, ∀ i : B, projection A (N.src e) = unitCount i.val.val →
      0 < projection A (N.dst e) j.val.val := by
    by_cases s : ∃ i : B, projection A (N.src e) = unitCount i.val.val
    · obtain ⟨i,a⟩ := s
      let L := Finset.univ.filter fun j : A => 0 < restrictedCounts A (N.dst e) j
      have t : departureSupport (N.departure A) i.val L :=
        ⟨_,⟨e,restrictUnit a,rfl⟩,fun j => by simp [L]⟩
      obtain ⟨j,b,m⟩ := g.1.2 i.val i.property L t
      refine ⟨⟨j,m⟩,fun _ _ => ?_⟩
      simpa [projection,j.property,restrictedCounts] using! (Finset.mem_filter.mp b).2
    obtain ⟨j,b⟩ := g.1.1
    exact ⟨⟨j,b⟩,fun i a => (s ⟨i,a⟩).elim⟩
  choose p hp using h
  exact ⟨p,fun i e => hp e i⟩

noncomputable def chosenRates (N : Network S E) (A : Finset S) (B : Finset A)
    (p : E → B) (u : S → ℝ) (j i : B) :=
  ∑ e, if p e = j then N.singletonRates A u i.val.val e else 0

open scoped ContDiff in
theorem chosenSmooth (N : Network S E) (A : Finset S) (B : Finset A) (p : E → B) :
    ContDiff ℝ ∞ (N.chosenRates A B p) := by
  have z := N.singletonSmooth A
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro i
  simp only [chosenRates,← Finset.sum_filter]
  fun_prop

end SpatialBarrier.Network

end

/-! ### GroupReturn -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B}

noncomputable def atUnit (A : Finset S) (i : S) (a : S → ℕ) : ℝ := by
  classical
  exact if projection A a = unitCount i then 1 else 0

omit [Fintype E] in
theorem singletonFlux (N : Network S E) (A : Finset S) (u : S → ℝ) (i : A) (e : E) :
    N.singletonRates A u i.val e * u i.val = N.flux u e * atUnit A i.val (N.src e) := by
  classical
  by_cases b : projection A (N.src e) = unitCount i.val
  · simp only [singletonRates,atUnit,ite_eq_left b,mul_one,flux]
    have z := splitMass A u (N.src e)
    rw [← projectMass A u (N.src e),b,missingUnit u i.property] at z
    rw [mul_assoc,z]
  simp [singletonRates,atUnit,b]

omit [Fintype S] [Fintype E] in
theorem freeOutput (h : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (free : ∀ i ∈ B, ¬ N.Marked A i.val)
    {j : B} {e : E} (b : projection A (N.src e) = unitCount j.val.val) :
    projection A (N.dst e) = unitCount (p e).val.val := by
  by_contra ne
  exact free j.val j.property ⟨j.val.val,e,(p e).val.val,.refl,b,h j e b,
    terminalTransfer g _ _ (p e).property j.property,ne⟩

theorem Balanced.groupReturn {q : S → ℝ} (h : N.Balanced q)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (free : ∀ i ∈ B, ¬ N.Marked A i.val)
    {j : B} {e : E} (b : projection A (N.dst e) = unitCount j.val.val) :
    ∃ i : B, projection A (N.src e) = unitCount i.val.val := by
  have r := projectedReturn N.src N.dst (N.flux q) (N.fluxPos h.1) h.2 (projection A)
    _ _ ⟨e,rfl,rfl⟩
  have stay (x y) (t : ReflTransGen (projectedArrow N.src N.dst (projection A)) x y)
      (a : x ∈ singletonSet A B) : y ∈ singletonSet A B := by
    induction t with
    | refl => exact a
    | tail _ u ih => exact terminalClosed g free _ _ ih u
  obtain ⟨i,m,z⟩ := stay _ _ r ⟨j.val,j.property,b⟩
  exact ⟨⟨i,m⟩,z⟩

end SpatialBarrier.Network

end

/-! ### GroupDrift -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {q : S → ℝ}

omit [Fintype S] in
theorem unitSeparate {i j : B} (e : unitCount i.val.val = unitCount j.val.val) : i = j := by
  by_contra n
  have w : i.val.val ≠ j.val.val := fun t => n (Subtype.ext (Subtype.ext t))
  simpa [unitCount,w] using! congrFun e i.val.val

theorem Balanced.groupFlow (h : N.Balanced q) (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (free : ∀ i ∈ B, ¬ N.Marked A i.val)
    (u : S → ℝ) (i : B) (e : E) :
    (∑ j : B, (if p e = i then N.singletonRates A u j.val.val e else 0) * u j.val.val) =
      N.flux u e * atUnit A i.val.val (N.dst e) := by
  classical
  by_cases s : ∃ j : B, projection A (N.src e) = unitCount j.val.val
  · obtain ⟨j,b⟩ := s
    have a := freeOutput pick g free (j := j) b
    rw [Finset.sum_eq_single j]
    · by_cases z : p e = i
      · rw [ite_eq_left z,singletonFlux]
        simp [atUnit,b,a,z]
      have t : unitCount (p e).val.val ≠ unitCount i.val.val :=
        fun l => z (unitSeparate (i := p e) (j := i) l)
      simp [z,atUnit,a,t]
    · intro k _ n
      have t : projection A (N.src e) ≠ unitCount k.val.val :=
        fun w => n (unitSeparate (i := k) (j := j) (w.symm.trans b))
      simp [singletonRates,t]
    simp
  have y : projection A (N.dst e) ≠ unitCount i.val.val :=
    fun t => s (h.groupReturn g free (j := i) t)
  have x (j : B) : projection A (N.src e) ≠ unitCount j.val.val := fun t => s ⟨j,t⟩
  simp [singletonRates,x,atUnit,y]

theorem Balanced.groupDrift (h : N.Balanced q) (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (free : ∀ i ∈ B, ¬ N.Marked A i.val) (u : S → ℝ) (i : B) :
    -imbalance (N.chosenRates A B p u) (fun j => u j.val.val) i =
      ∑ e, N.flux u e * (atUnit A i.val.val (N.dst e) - atUnit A i.val.val (N.src e)) := by
  unfold imbalance chosenRates
  rw [neg_sub,Finset.sum_comm (s := Finset.univ (α := ↥B))]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := ↥B))]
  simp_rw [h.groupFlow pick g free u i]
  simp [ite_mul,singletonFlux,mul_sub,Finset.sum_sub_distrib]

end SpatialBarrier.Network

end

/-! ### LocalLinkage -/

section

open Real
namespace SpatialBarrier

variable {I V : Type*} [Fintype I]

theorem localLinkageError (s t : I → V) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (bal : ∀ f : V → ℝ, ∑ i, w i * f (s i) = ∑ i, w i * f (t i))
    (a y : V → ℝ) (M : ℝ) (hs : ∀ i, 0 < a (s i)) (ht : ∀ i, 0 < a (t i))
    (mp : 0 ≤ M) (small : ∀ i, y (t i) ≠ 0 → a (s i) ≤ M ∧ a (t i) ≤ M) :
    (∑ i, w i * a (s i) * (y (t i) - y (s i)))^2 ≤
      (∑ i, w i * (y (t i))^2) * (4*M * ∑ i, w i * directedCost (a (s i)) (a (t i))) := by
  let X := fun i => √(w i) * y (t i)
  let Z := fun i => if y (t i) = 0 then 0 else √(w i) * (a (s i) - a (t i))
  have eq : ∑ i, w i * a (s i) * (y (t i) - y (s i)) = ∑ i, X i * Z i := by
    have e (i : I) : X i * Z i = w i * a (s i) * y (t i) - w i * (a (t i)*y (t i)) := by
      unfold X Z
      by_cases z : y (t i) = 0
      · simp [z]
      rw [ite_eq_right z,mul_mul_mul_comm, mul_self_sqrt (hw i)]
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
    by_cases z : y (t i) = 0
    · rw [ite_eq_left z,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (mul_nonneg (by norm_num) mp) (mul_nonneg (hw i)
        ((sq_nonneg _).trans (rootEntropy (hs i) (ht i))))
    rw [ite_eq_right z,mul_pow, sq_sqrt (hw i), mul_left_comm (4*M)]
    exact mul_le_mul_of_nonneg_left (activityError (hs i) (ht i) (small i z).1 (small i z).2) (hw i)
  rw [eq, ← xeq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X Z).trans
    (mul_le_mul_of_nonneg_left ze (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end SpatialBarrier

end

/-! ### GroupCap -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {q M u : S → ℝ}

noncomputable def groupTotal (A : Finset S) (B : Finset A) (u : S → ℝ) :=
  ∑ i : B, u i.val.val

omit [Fintype S] [DecidableEq S] in
theorem groupPos (A : Finset S) (B : Finset A) (up : ∀ j, 0 < u j) :
    0 ≤ groupTotal A B u := Finset.sum_nonneg fun i _ => (up i.val.val).le

theorem unitCap (a : E → S → ℕ) (A : Finset S) (B : Finset A)
    (qp : ∀ j, 0 < q j) (M : S → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : S → ℝ, (∀ j, 0 < u j) → u ≤ M → ∀ e (i : B),
      projection A (a e) = unitCount i.val.val →
      monomial (u/q) (a e) ≤ K * groupTotal A B u := by
  let C := fun z : E × B =>
    monomial (M/q) (a z.1) / (M/q) z.2.val.val / q z.2.val.val
  refine ⟨∑ z, |C z|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro v vp b e i t
  have w : 0 < a e i.val.val := by
    have z : a e i.val.val = 1 := by simpa [projection,i.val.property,unitCount] using! congrFun t i.val.val
    rw [z]; exact Nat.zero_lt_one
  have f (j) : 0 < (v/q) j := div_pos (vp j) (qp j)
  have s : v/q ≤ M/q := fun j => div_le_div_of_nonneg_right (b j) (qp j).le
  have l := stripFactor (u := v/q) f s (a e) i.val.val w
  have z : C (e,i) * v i.val.val =
      monomial (M/q) (a e) / (M/q) i.val.val * (v/q) i.val.val := by
    simp only [C,Pi.div_apply]
    ring
  rw [← z] at l
  have k := (le_abs_self (C (e,i))).trans
    (Finset.single_le_sum (s := Finset.univ) (fun j _ => abs_nonneg (C j)) (Finset.mem_univ (e,i)))
  exact l.trans (mul_le_mul k (Finset.single_le_sum
    (f := fun j : B => v j.val.val) (fun j _ => (vp _).le) (Finset.mem_univ i))
    (vp _).le (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end SpatialBarrier.Network

end

/-! ### GroupError -/

section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {q : S → ℝ}

theorem Balanced.groupError (h : N.Balanced q) (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (free : ∀ i ∈ B, ¬ N.Marked A i.val) (M : S → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : S → ℝ, (∀ j, 0 < u j) → u ≤ M → ∀ i : B,
      |imbalance (N.chosenRates A B p u) (fun j => u j.val.val) i| ≤
        K * √(N.dissipation u q) * √(groupTotal A B u) := by
  classical
  obtain ⟨C,cp,a⟩ := unitCap N.src A B h.1 M
  obtain ⟨D,dp,b⟩ := unitCap N.dst A B h.1 M
  let W := ∑ e, N.flux q e
  have wp : 0 ≤ W := Finset.sum_nonneg fun e _ => (N.fluxPos h.1 e).le
  refine ⟨√(W*(4*(C+D))),sqrt_nonneg _,?_⟩
  intro u up l i
  have t := groupPos A B up
  have de := N.entropyPositive h.1 up
  let y := fun a => atUnit A i.val.val a
  have z (j) : 0 < (u/q) j := div_pos (up j) (h.1 j)
  have m := localLinkageError N.src N.dst (N.flux q) (fun e => (N.fluxPos h.1 e).le)
    h.2 (monomial (u/q)) y ((C+D)*groupTotal A B u)
    (fun _ => monomialPos z _) (fun _ => monomialPos z _) (by positivity) (by
      intro e he
      have r : projection A (N.dst e) = unitCount i.val.val := by
        by_contra w
        simp [y,atUnit,w] at he
      obtain ⟨j,s⟩ := h.groupReturn g free (j := i) r
      exact ⟨(a u up l e j s).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dp) t),
        (b u up l e i r).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left cp) t)⟩)
  have w : ∑ e, N.flux q e * (y (N.dst e))^2 ≤ W := by
    refine Finset.sum_le_sum fun e _ => mul_le_of_le_one_right (N.fluxPos h.1 e).le ?_
    unfold y atUnit
    split <;> norm_num
  simp only [N.fluxScale u q h.1,y,← h.groupDrift pick g free u i,neg_sq] at m
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt t,sq_sqrt de,sq_sqrt (by positivity : 0 ≤ W*(4*(C+D)))]
  refine m.trans ?_
  change _ * (4*((C+D)*groupTotal A B u)*N.dissipation u q) ≤ _
  rw [show W*(4*(C+D))*N.dissipation u q*groupTotal A B u =
      W*(4*((C+D)*groupTotal A B u)*N.dissipation u q) by ring]
  exact mul_le_mul_of_nonneg_right w (by positivity)

end SpatialBarrier.Network

end

/-! ### PickedStrong -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {u : S → ℝ} {p : E → B}

theorem Picks.strong (h : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (up : ∀ j, j ∉ A → 0 < u j) : StrongRates (N.chosenRates A B p u) := by
  classical
  let J := N.chosenRates A B p u
  have s := N.fluxPos (residentPos A up)
  have nn (j i : B) (e : E) : 0 ≤ if p e = j then N.singletonRates A u i.val.val e else 0 := by
    unfold singletonRates
    split
    · split
      · exact (s e).le
      · exact le_rfl
    exact le_rfl
  refine ⟨fun j i => Finset.sum_nonneg fun e _ => nn j i e,?_⟩
  intro i j
  let T : A → A → Prop := fun x y => ∃ a b : B, a.val = x ∧ b.val = y ∧ 0 < J b a
  have edge (x : A) (b : x ∈ B) (L : Finset A) (l : departureSupport (N.departure A) x L) :
      ∃ y ∈ L, y ∈ B ∧ T x y := by
    obtain ⟨_,⟨e,z,rfl⟩,m⟩ := l
    have w := projectedUnit z
    refine ⟨(p e).val,(m _).mpr ?_,(p e).property,⟨x,b⟩,p e,rfl,rfl,?_⟩
    · simpa [restrictedCounts,projection,(p e).val.property] using! h ⟨x,b⟩ e w
    exact Finset.sum_pos' (fun t _ => nn (p e) ⟨x,b⟩ t)
      ⟨e,Finset.mem_univ _,by simpa [singletonRates,w] using! s e⟩
  obtain ⟨v,n,a,b,t⟩ := designatedPath _ _ g T edge i.val j.val i.property j.property
  have path (k) (l : k ≤ n) : ∀ y : B, y.val = v k →
      ReflTransGen (fun x z => 0 < J z x) i y := by
    induction k with
    | zero =>
      intro y e
      rw [show y = i from Subtype.ext (e.trans a)]
    | succ k ih =>
      intro y e
      obtain ⟨x,z,w,q,r⟩ := (t k l).2.2
      rw [show y = z from Subtype.ext (e.trans q.symm)]
      exact (ih (Nat.le_of_succ_le l) x w).tail r
  exact path n le_rfl j b.symm

end SpatialBarrier.Network

end

/-! ### GroupRoot -/

section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {q u : S → ℝ}

noncomputable def groupWeight (N : Network S E) (A : Finset S) (B : Finset A)
    (p : E → B) (r : B) (u : S → ℝ) := stationaryWeight (N.chosenRates A B p u) r

theorem Picks.weight (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (up : ∀ j, j ∉ A → 0 < u j) (r : B) :
    (∀ i, 0 < N.groupWeight A B p r u i) ∧
    (∑ i, N.groupWeight A B p r u i) = 1 ∧
    (∀ i, imbalance (N.chosenRates A B p u) (N.groupWeight A B p r u) i = 0) ∧
    ContDiffAt ℝ ∞ (N.groupWeight A B p r) u := by
  have s := pick.strong g up
  obtain ⟨a,b,c⟩ := s.weightLaw r
  refine ⟨a,b,c,contDiffAt_pi.mpr fun i => ?_⟩
  have t := (s.potentialSmooth r i).comp u (N.chosenSmooth A B p).contDiffAt
  exact contDiffAt_pi.mp t r

theorem Balanced.freeRoot (h : N.Balanced q) (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (free : ∀ i ∈ B, ¬ N.Marked A i.val) (M : S → ℝ)
    (U : Set (S → ℝ)) (c : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (r i : B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ U, (∀ j, 0 < v j) → v ≤ M →
      |√(v i.val.val / N.groupWeight A B p r v i) - √(groupTotal A B v)| ≤
        C * √(N.dissipation v q) := by
  obtain ⟨K,kp,a⟩ := h.groupError pick g free M
  have s : ∀ J ∈ (N.chosenRates A B p) '' U, StrongRates J := by
    rintro _ ⟨x,m,rfl⟩
    exact pick.strong g (pos x m)
  obtain ⟨D,dp,b⟩ := uniformRootError _ (c.image (N.chosenSmooth A B p).continuous) s r i
  refine ⟨D*K,mul_nonneg dp kp,?_⟩
  intro v m vp uM
  rw [mul_assoc]
  exact b _ ⟨v,m,rfl⟩ (fun j => v j.val.val) (fun j => (vp _).le)
    _ (mul_nonneg kp (sqrt_nonneg _)) (a v vp uM)

end SpatialBarrier.Network

end

/-! ### MarkedGroup -/

section

open Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {q L M : S → ℝ}

theorem Balanced.markedTotal (h : N.Balanced q)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (mark : ∃ j ∈ B, N.Marked A j.val)
    (lp : ∀ a, a ∉ A → 0 < L a) (mp : ∀ a, a ∉ A → 0 < M a) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ u : S → ℝ, (∀ j, 0 < u j) →
      (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
      (∀ j ∈ A, u j ≤ ε) → groupTotal A B u ≤ C * N.dissipation u q := by
  obtain ⟨j,b,m⟩ := mark
  choose e K ep kp a using fun i : B => markedBound h.1 lp mp i.val.property
    (m.predecessor (terminalTransfer g i.val j i.property b))
  obtain ⟨ε,t,w⟩ := Frame.commonSmall e ep
  refine ⟨ε,∑ i, K i,t,Finset.sum_nonneg fun i _ => kp i,?_⟩
  intro u up l r sm
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => a i u up l r (fun x s => (sm x s).trans (w i).le)

theorem Picks.uniformWeight (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (U : Set (S → ℝ)) (c : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) (r : B) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ u ∈ U, ∀ i : B,
      0 < N.groupWeight A B p r u i ∧ N.groupWeight A B p r u i ≤ 1 ∧
      1 ≤ W*N.groupWeight A B p r u i := by
  let z := N.groupWeight A B p r
  have a (i : B) : ContinuousOn (fun u => (z u i)⁻¹) U := by
    intro u b
    obtain ⟨l,_,_,d⟩ := pick.weight g (pos u b) r
    exact ((continuous_apply i).continuousAt.comp d.continuousAt).inv₀
      (l i).ne' |>.continuousWithinAt
  choose K h using fun i => c.exists_bound_of_continuousOn (a i)
  have t := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (K i)
  refine ⟨1+∑ i, |K i|,le_add_of_nonneg_right t,?_⟩
  intro u b i
  obtain ⟨l,m,_⟩ := pick.weight g (pos u b) r
  refine ⟨l i,(Finset.single_le_sum (fun j _ => (l j).le) (Finset.mem_univ i)).trans_eq m,?_⟩
  rw [← div_le_iff₀ (l i),one_div]
  exact (le_abs_self _).trans (((h i u b).trans (le_abs_self _)).trans
    ((Finset.single_le_sum (fun j _ => abs_nonneg (K j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)))

end SpatialBarrier.Network

end

/-! ### BalancedHeight -/

section

namespace SpatialBarrier

variable {E V : Type*} [Fintype E] [Fintype V]

theorem balancedHeight (s t : E → V) (w a : E → ℝ) (h : V → ℝ)
    (wp : ∀ i, 0 ≤ w i)
    (bal : ∀ f : V → ℝ, (∑ i, w i*(f (t i)-f (s i))) = 0)
    (ord : ∀ i j, h (s i) < h (s j) → a j ≤ a i) :
    0 ≤ ∑ i, (w i*a i)*(h (t i)-h (s i)) := by
  classical
  refine heightCut s t _ h ?_ (Finset.univ.image h) (fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v))
  intro c
  let f := fun v => if c < h v then (1:ℝ) else 0
  let A := Finset.univ.filter fun i => c < h (s i)
  by_cases hn : A.Nonempty
  · obtain ⟨j,hj,m⟩ := Finset.exists_max_image A a hn
    have jp := (Finset.mem_filter.mp hj).2
    have zero : (∑ i, (w i*a j)*(f (t i)-f (s i))) = 0 := by
      simp_rw [mul_comm (w _) (a j),mul_assoc]
      rw [← Finset.mul_sum,bal f,mul_zero]
    refine zero.ge.trans (Finset.sum_le_sum fun i _ => ?_)
    change w i*a j*(f (t i)-f (s i)) ≤ w i*a i*(f (t i)-f (s i))
    by_cases e : c < h (s i)
    · have d : f (t i)-f (s i) ≤ 0 := by
        simp only [f,ite_eq_left e]
        split <;> norm_num
      exact mul_le_mul_of_nonpos_right
        (mul_le_mul_of_nonneg_left (m i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩)) (wp i)) d
    have d : 0 ≤ f (t i)-f (s i) := by
      simp only [f,ite_eq_right e]
      split <;> norm_num
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ord i j ((le_of_not_gt e).trans_lt jp)) (wp i)) d
  have e (i) : ¬ c < h (s i) := fun u => hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩
  have z : ∀ i, w i*(f (t i)-f (s i)) = 0 := by
    have q (i) : 0 ≤ w i*(f (t i)-f (s i)) := by
      apply mul_nonneg (wp i)
      simp only [f,ite_eq_right (e i)]
      split <;> norm_num
    exact fun i => le_antisymm ((Finset.single_le_sum (fun k _ => q k) (Finset.mem_univ i)).trans
      (bal f).le) (q i)
  change 0 ≤ ∑ i, (w i*a i)*(f (t i)-f (s i))
  simp_rw [mul_comm (w _) (a _),mul_assoc,z,mul_zero]
  simp

end SpatialBarrier

end

/-! ### HarmonicHeight -/

section

namespace SpatialBarrier

variable {V I : Type*} [Fintype V] [Fintype I]

noncomputable def rateChange {X : Type*} [Fintype X] (J : X → X → ℝ) (f : X → ℝ) (x : X) :=
  ∑ y, J y x*(f y-f x)

theorem stationaryChange {X : Type*} [Fintype X] (J : X → X → ℝ) (statLaw f : X → ℝ)
    (bal : ∀ i, imbalance J statLaw i = 0) :
    ∑ i, statLaw i*rateChange J f i = 0 := by
  by_cases e : Nonempty X
  · obtain ⟨x⟩ := e
    have q := defectPair J x f statLaw
    simp only [bal,mul_zero,Finset.sum_const_zero,zero_add] at q
    change (∑ i, statLaw i*((∑ j, J j i*(f i-f j))+f x)) = (∑ i, statLaw i)*f x at q
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at q
    have h (i) : (∑ j, J j i*(f i-f j)) = -rateChange J f i := by
      unfold rateChange
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h,mul_neg,Finset.sum_neg_distrib] at q
    linarith
  have : IsEmpty X := not_nonempty_iff.mp e
  simp

noncomputable def exitLift (W : V → V ⊕ I → ℝ) (f : V → ℝ) (x : V ⊕ I) :=
  ∑ v, W v x*f v

theorem harmonicHeight (J : V ⊕ I → V ⊕ I → ℝ) (jp : ∀ i j, 0 ≤ J i j)
    (statLaw : V ⊕ I → ℝ) (pp : ∀ i, 0 ≤ statLaw i) (bal : ∀ i, imbalance J statLaw i = 0)
    (W : V → V ⊕ I → ℝ) (wp : ∀ v x, 0 ≤ W v x) (mass : ∀ x, ∑ v, W v x = 1)
    (bd : ∀ f v, exitLift W f (.inl v) = f v)
    (harm : ∀ f i, rateChange J (exitLift W f) (.inr i) = 0)
    (a h : V → ℝ) (ord : ∀ i j, h i < h j → a j ≤ a i) :
    0 ≤ ∑ i, (statLaw (.inl i)*a i)*rateChange J (exitLift W h) (.inl i) := by
  let w := fun p : V × (V ⊕ I) × V => statLaw (.inl p.1)*J p.2.1 (.inl p.1)*W p.2.2 p.2.1
  have eq (f b : V → ℝ) :
      (∑ p, w p*b p.1*(f p.2.2-f p.1)) =
        ∑ i, (statLaw (.inl i)*b i)*rateChange J (exitLift W f) (.inl i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type,rateChange,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [bd]
    have d : exitLift W f y-f i = ∑ v, W v y*(f v-f i) := by
      simp only [exitLift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul]
    rw [d,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by unfold w; dsimp; ring
  rw [← eq h a]
  refine balancedHeight Prod.fst (fun p => p.2.2) w (fun p => a p.1) h
    (fun p => mul_nonneg (mul_nonneg (pp _) (jp _ _)) (wp _ _)) ?_ (fun i j => ord _ _)
  intro f
  have z := stationaryChange J statLaw (exitLift W f) bal
  rw [Fintype.sum_sum_type] at z
  have q := eq f (fun _ => 1)
  simp only [mul_one] at q
  exact q.trans (by simpa only [harm,mul_zero,Finset.sum_const_zero,add_zero] using! z)

end SpatialBarrier

end

/-! ### BoundaryMap -/

section

namespace SpatialBarrier

variable {V I : Type*} [Fintype V] [Fintype I]
    (J : V ⊕ I → V ⊕ I → ℝ)

noncomputable def boundaryMap : (V ⊕ I → ℝ) →ₗ[ℝ] (V ⊕ I → ℝ) where
  toFun f := Sum.elim (fun v => f (.inl v)) (fun i => -rateChange J f (.inr i))
  map_add' f g := by
    ext x
    cases x with
    | inl => rfl
    | inr i =>
      simp only [Sum.elim_inr,Pi.add_apply,rateChange,add_sub_add_comm,mul_add,
        Finset.sum_add_distrib,neg_add]
  map_smul' a f := by
    ext x
    cases x with
    | inl => rfl
    | inr i =>
      simp only [Sum.elim_inr,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,rateChange,
        ← mul_sub,mul_neg,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring

variable {J}

theorem StrongRates.boundaryPositive (h : StrongRates J) (v : V)
    (z : V ⊕ I → ℝ) (p : ∀ i, 0 ≤ boundaryMap J z i) : ∀ i, 0 ≤ z i := by
  intro i
  by_contra! hi
  obtain ⟨m,_,low⟩ := Finset.exists_min_image Finset.univ z ⟨i,Finset.mem_univ i⟩
  have neg := (low i (Finset.mem_univ _)).trans_lt hi
  have same (k) (q : Relation.ReflTransGen (fun a b => 0 < J b a) m k) : z k = z m := by
    induction q with
    | refl => rfl
    | @tail a b _ e ih =>
      refine le_antisymm ?_ (low b (Finset.mem_univ _))
      by_contra! bad
      have pos : 0 < rateChange J z a := by
        have lt : (∑ _ : V ⊕ I, (0:ℝ)) < ∑ j, J j a*(z j-z a) := by
          refine Finset.sum_lt_sum ?_ ⟨b,Finset.mem_univ _,?_⟩
          · exact fun j hj => mul_nonneg (h.pos _ _) (sub_nonneg.mpr (ih.trans_le (low j hj)))
          exact mul_pos e (sub_pos.mpr (ih.trans_lt bad))
        rwa [Finset.sum_const_zero] at lt
      cases a with
      | inl x => exact (ih.trans_lt neg).not_ge (p (.inl x))
      | inr x => exact pos.not_ge (neg_nonneg.mp (p (.inr x)))
  exact ((same (.inl v) (h.path _ _)).trans_lt neg).not_ge (p (.inl v))

theorem StrongRates.boundaryBijective (h : StrongRates J) (v : V) :
    Function.Bijective (boundaryMap J) := by
  have ker (z) (e : boundaryMap J z = 0) : z = 0 := by
    have a := h.boundaryPositive v z (by simp [e])
    have b := h.boundaryPositive v (-z) (by simp [e])
    exact funext fun i => le_antisymm (neg_nonneg.mp (b i)) (a i)
  have inj : Function.Injective (boundaryMap J) := fun x y e =>
    sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

end SpatialBarrier

end

/-! ### HarmonicSign -/

section

namespace SpatialBarrier

variable {V I : Type*} [Fintype V] [Fintype I] {J : V ⊕ I → V ⊕ I → ℝ}

theorem StrongRates.harmonicSign (h : StrongRates J) (v : V)
    (statLaw : V ⊕ I → ℝ) (pp : ∀ i, 0 ≤ statLaw i) (bal : ∀ i, imbalance J statLaw i = 0)
    (a : V → ℝ) (H : V ⊕ I → ℝ)
    (harm : ∀ i, rateChange J H (.inr i) = 0)
    (ord : ∀ i j, H (.inl i) < H (.inl j) → a j ≤ a i) :
    0 ≤ ∑ i, (statLaw (.inl i)*a i)*rateChange J H (.inl i) := by
  classical
  let A := LinearEquiv.ofBijective (boundaryMap J) (h.boundaryBijective v)
  let e := fun (i : V) => Sum.elim (fun j : V => if i = j then (1:ℝ) else 0) (fun _ : I => 0)
  let W := fun i => A.symm (e i)
  have eq (i) : boundaryMap J (W i) = e i := A.apply_symm_apply _
  have wp (i) : ∀ j, 0 ≤ W i j := by
    apply h.boundaryPositive v
    rw [eq]
    intro j
    cases j <;> simp [e]
    split <;> norm_num
  have image (f : V → ℝ) : boundaryMap J (exitLift W f) = Sum.elim f (fun _ : I => 0) := by
    have r : exitLift W f = ∑ i, f i • W i := by
      ext x
      simp [exitLift,Finset.sum_apply,mul_comm]
    rw [r,map_sum]
    simp_rw [map_smul,eq]
    funext x
    cases x <;> simp [e,Finset.sum_apply]
  have bd (f : V → ℝ) (i : V) : exitLift W f (.inl i) = f i :=
    congrFun (image f) (.inl i)
  have hm (f : V → ℝ) (i : I) : rateChange J (exitLift W f) (.inr i) = 0 :=
    neg_eq_zero.mp (congrFun (image f) (.inr i))
  have recover (F : V ⊕ I → ℝ) (q : ∀ i, rateChange J F (.inr i) = 0) :
      exitLift W (fun i => F (.inl i)) = F := by
    apply (h.boundaryBijective v).1
    rw [image]
    funext x
    cases x with
    | inl => rfl
    | inr i => exact (show (0:ℝ) = -rateChange J F (.inr i) by rw [q,neg_zero])
  have mass (x) : ∑ i, W i x = 1 := by
    simpa [exitLift] using! congrFun (recover (fun _ => 1) (by simp [rateChange])) x
  have z := harmonicHeight J h.pos statLaw pp bal W wp mass bd hm a (fun i => H (.inl i)) ord
  rwa [recover H harm] at z

end SpatialBarrier

end

/-! ### HarmonicSelector -/

section

open Real
namespace SpatialBarrier.Frame

variable {V I S : Type*} [Fintype V] [Fintype I] [Fintype S] {J : V ⊕ I → V ⊕ I → ℝ}

theorem harmonicSelector (h : StrongRates J) (v : V)
    (prob : V ⊕ I → ℝ) (pp : ∀ i, 0 < prob i) (bal : ∀ i, imbalance J prob i = 0)
    (a : V → ℝ) (H : V ⊕ I → ℝ)
    (harm : ∀ i, rateChange J H (.inr i) = 0)
    (w : V → S → ℕ) (x : S → ℝ) (xp : ∀ i, 0 < x i) (D : (S → ℝ) →L[ℝ] ℝ)
    (height : ∀ i, H (.inl i) = D (fun j => (w i j : ℝ)))
    {l u B : ℝ} (lp : 0 < l) (up : 0 < u) (size : log (u/l) ≤ B)
    (bounds : ∀ i, l*Network.monomial x (w i) ≤ a i/prob (.inl i) ∧
      a i/prob (.inl i) ≤ u*Network.monomial x (w i))
    (sel : ∀ i j, 0 < D (castDirection (exponentGap (w i) (w j))) →
      B < logScore x (exponentGap (w i) (w j))) :
    0 ≤ ∑ i, a i*rateChange J H (.inl i) := by
  let m := fun i => Network.monomial x (w i)
  have p (i) : 0 < m i := Finset.prod_pos fun j _ => pow_pos (xp j) _
  have ord (i j) (e : H (.inl i) < H (.inl j)) : a j/prob (.inl j) ≤ a i/prob (.inl i) := by
    have q : castDirection (exponentGap (w j) (w i)) =
        (fun k => (w j k : ℝ)) - (fun k => (w i k : ℝ)) := by
      ext k
      simp [castDirection,exponentGap]
    have d := size.trans_lt (sel j i (by rw [q,map_sub,← height,← height]; exact sub_pos.mpr e))
    rw [exponentLog _ _ _ xp,← log_div (p _).ne' (p _).ne'] at d
    have b := (div_lt_div_iff₀ lp (p j)).mp
      ((log_lt_log_iff (div_pos up lp) (div_pos (p i) (p j))).mp d)
    rw [mul_comm _ l] at b
    exact (bounds j).2.trans (b.le.trans (bounds i).1)
  have q := h.harmonicSign v prob (fun i => (pp i).le) bal (fun i => a i/prob (.inl i)) H harm ord
  simpa only [mul_div_cancel₀ _ (pp _).ne'] using! q

end SpatialBarrier.Frame

end

/-! ### TraceHighLink -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q u : S → ℝ} {r : S → ℕ}

def linked (N : Network S E) (A : Finset S) :=
  ReflTransGen (projectedArrow N.src N.dst (projection A))

noncomputable def linkage (N : Network S E) (A : Finset S) (r : S → ℕ) : Finset (S → ℕ) := by
  classical
  exact (insert r (Finset.univ.image (projection A ∘ N.dst))).filter (N.linked A r)

theorem memLinkage {a : S → ℕ} : a ∈ N.linkage A r ↔ N.linked A r a := by
  classical
  unfold linkage
  rw [Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro p
  cases p with
  | refl => exact Finset.mem_insert_self _ _
  | tail _ e =>
    obtain ⟨i,_,rfl⟩ := e
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem Balanced.linkSymm (h : N.Balanced q) {a b : S → ℕ} (l : N.linked A a b) :
    N.linked A b a := by
  induction l with
  | refl => exact .refl
  | tail _ e ih =>
    exact (projectedReturn N.src N.dst (N.flux q) (N.fluxPos h.1) h.2
      (projection A) _ _ e).trans ih

noncomputable def linkRates (N : Network S E) (A : Finset S) (x : X → S → ℕ)
    (u : S → ℝ) (j i : X) : ℝ := by
  classical
  exact ∑ e, if projection A (N.src e) = x i ∧ projection A (N.dst e) = x j
    then N.flux (residentPart A u) e else 0

theorem Balanced.linkStrong (h : N.Balanced q)
    (f : X ≃ ↥(N.linkage A r)) (up : ∀ i, i ∉ A → 0 < u i) :
    StrongRates (N.linkRates A (fun i => (f i).val) u) := by
  classical
  let J := N.linkRates A (fun i => (f i).val) u
  let R := fun i j => 0 < J j i
  have p := N.fluxPos (residentPos A up)
  have a (i j : X) (e : E) : 0 ≤ if projection A (N.src e) = (f i).val ∧
      projection A (N.dst e) = (f j).val then N.flux (residentPart A u) e else 0 := by
    split
    · exact (p e).le
    exact le_rfl
  have step (i j) (t : projectedArrow N.src N.dst (projection A) (f i).val (f j).val) :
      R i j := by
    obtain ⟨e,b,c⟩ := t
    exact Finset.sum_pos' (fun k _ => a i j k) ⟨e,Finset.mem_univ _,by simpa [b,c] using! p e⟩
  refine ⟨fun j i => Finset.sum_nonneg fun e _ => a i j e,?_⟩
  intro i j
  have m (k : X) : N.linked A r (f k).val := memLinkage.mp (f k).property
  have liftPath (b : S → ℕ) (z : N.linked A (f i).val b) :
      ∃ k, (f k).val = b ∧ ReflTransGen R i k := by
    induction z with
    | refl => exact ⟨i,rfl,.refl⟩
    | @tail y z t e ih =>
      obtain ⟨k,bk,path⟩ := ih
      obtain ⟨v,bv⟩ := f.surjective ⟨z,memLinkage.mpr ((m i).trans (t.tail e))⟩
      have ce : (f v).val = z := congrArg Subtype.val bv
      exact ⟨v,ce,path.tail (step k v (by rw [bk,ce]; exact e))⟩
  obtain ⟨k,bk,path⟩ := liftPath _ ((h.linkSymm (m i)).trans (m j))
  exact (show k = j from f.injective (Subtype.ext bk)) ▸ path

end SpatialBarrier.Network

end

/-! ### BlockPropagation -/

section

open Relation

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] {P : ι → ι → ℝ}

theorem walkShiftBound (p : ∀ j i, 0 ≤ P j i) (K : ℝ)
    (sum : ∀ i, ∑ j, P j i ≤ K) (n : ℕ) (i : ι) : walkShift P n i ≤ K := by
  have kp := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => p j i)).trans (sum i)
  have step (m : ℕ) (j : ι) : walk P (m+1) j ≤ K * walk P m j := by
    induction m generalizing j with
    | zero => simpa [walk] using! sum j
    | succ m ih =>
      change ∑ a, walk P (m+1) a * P a j ≤ K * ∑ a, walk P m a * P a j
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih a) (p a j)
  have l : walk P n i ≤ walkLength P n i := by
    cases n with
    | zero => exact walkLengthOne p _ _
    | succ n =>
      unfold walkLength
      rw [Finset.sum_range_succ,← add_assoc]
      exact le_add_of_nonneg_left (zero_le_one.trans (walkLengthOne p n i))
  unfold walkShift
  rw [div_le_iff₀ (zero_lt_one.trans_le (walkLengthOne p n i))]
  exact (mul_le_of_le_one_right (walkPos p _ _) (Real.smoothTransition.le_one _)).trans
    ((step n i).trans (mul_le_mul_of_nonneg_left l kp))

/-- Uniform propagation, with an additive defect, for all nonnegative
matrices containing the prescribed edges with a fixed lower bound.
R is oriented from the summand to the column. -/
theorem blockPropagation (R : ι → ι → Prop) (conn : ∀ i j, ReflTransGen R i j)
    (K δ : ℝ) (hk : 0 ≤ K) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ι → ι → ℝ) (k w : ι → ℝ) (a : ℝ),
      (∀ j i, 0 ≤ P j i) → (∀ j i, R j i → δ ≤ P j i) → (∀ i, k i ≤ K) →
      (∀ i, 0 ≤ w i) → 0 ≤ a → (∀ i, -a ≤ shiftedRow P k w i) →
      ∀ j i, w j ≤ C * (w i + a) := by
  classical
  let L := (1+K)/δ
  have lp : 0 ≤ L := by unfold L; positivity
  choose c cp h using fun j i => donorPath R R j i (conn j i) L lp
  let D := ∑ j, ∑ i, c j i
  have nn (j : ι) : 0 ≤ ∑ i, c j i := Finset.sum_nonneg fun i _ => (cp j i).le
  have dn : 0 ≤ D := Finset.sum_nonneg fun j _ => nn j
  refine ⟨D+1,by positivity,?_⟩
  intro P k w a p low up wn an defect j i
  have edge (s t : ι) (e : R s t) : w s ≤ L * (w t + a) := by
    have v := (mul_le_mul_of_nonneg_left (low s t e) (wn s)).trans
      (Finset.single_le_sum (fun b _ => mul_nonneg (wn b) (p b t)) (Finset.mem_univ s))
    have b := defect t
    unfold shiftedRow at b
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith only [v,b,mul_le_mul_of_nonneg_right (up t) (wn t),mul_nonneg hk an]
  have l := (h j i w 1 a wn zero_le_one le_rfl an edge
    (fun _ _ r ne => False.elim (ne r))).1
  have bound : c j i ≤ D :=
    (Finset.single_le_sum (fun t _ => (cp j t).le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun b _ => nn b) (Finset.mem_univ j))
  exact l.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (wn i) an))

end SpatialBarrier

end

/-! ### ShiftAmplification -/

section

open Relation

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

/-- Every positive diagonal correction forces all inverse entries in
its irreducible block to grow at least linearly in the horizon. -/
theorem shiftAmplification (R : ι → ι → Prop) (conn : ∀ i j, ReflTransGen R i j)
    (K δ : ℝ) (hk : 0 ≤ K) (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : ι → ι → ℝ) (n : ℕ) (V : ι → ℝ),
      (∀ j i, 0 ≤ P j i) → (∀ j i, R j i → δ ≤ P j i) → (∀ i, ∑ j, P j i ≤ K) →
      (∀ i, 0 ≤ shiftedRow P (walkShift P n) V i) →
      (∃ i, 0 < walkShift P n i) →
      ∀ j i, (n : ℝ) * shiftedRow P (walkShift P n) V j ≤ D * V i := by
  classical
  obtain ⟨C,hc,prop⟩ := blockPropagation R conn K δ hk hd
  let E := (1+K)*C + 1
  let M := (Fintype.card ι : ℝ) + 1
  have ep : 0 < E := by unfold E; positivity
  have mp : 0 < M := by unfold M; positivity
  refine ⟨2*M*C*E,by positivity,?_⟩
  intro P n V p low sum h active j i
  let k := walkShift P n
  let L := walkLength P n
  have lp (s : ι) : 0 < L s := zero_lt_one.trans_le (walkLengthOne p n s)
  have lh (s : ι) := shiftedLength p n s
  have pn (s : ι) : 0 < shiftedRow P k L s :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (lh s).1
  have up := walkShiftBound p K sum n
  have vn := shiftedMinimum p lp pn V h
  obtain ⟨m,_,lo⟩ := Finset.exists_min_image Finset.univ (fun s => V s / L s)
    ⟨i,Finset.mem_univ i⟩
  let a := V m / L m
  have an : 0 ≤ a := div_nonneg (vn m) (lp m).le
  have le (s : ι) : a*L s ≤ V s := (le_div_iff₀ (lp s)).mp (lo s (Finset.mem_univ s))
  let w := V - a • L
  have wn (s : ι) : 0 ≤ w s := sub_nonneg.mpr (le s)
  have zero : w m = 0 := by
    change V m - V m / L m * L m = 0
    rw [div_mul_cancel₀ _ (lp m).ne',sub_self]
  have eq (s : ι) : shiftedRow P k w s = shiftedRow P k V s - a * shiftedRow P k L s := by
    change shiftOp P k (V - a • L) s = _
    rw [map_sub,map_smul]
    rfl
  have defect (s : ι) : -a ≤ shiftedRow P k w s := by
    rw [eq]
    have e : a * shiftedRow P k L s ≤ a := mul_le_of_le_one_right an (lh s).2
    have b : 0 ≤ shiftedRow P k V s := h s
    linarith only [e,b]
  have small := prop P k w a p low up wn an defect j m
  rw [zero,zero_add] at small
  have price : shiftedRow P k V j ≤ E*a := by
    have ll : a * shiftedRow P k L j ≤ a := mul_le_of_le_one_right an (lh j).2
    have b : shiftedRow P k w j ≤ (1+K)*(C*a) :=
      (sub_le_self _ (Finset.sum_nonneg fun s _ => mul_nonneg (wn s) (p s j))).trans
        (mul_le_mul (add_le_add le_rfl (up j)) small (wn j) (by linarith))
    rw [eq] at b
    unfold E
    linarith only [ll,b]
  have len (s : ι) : L s ≤ C * L i := by
    have e := prop P k L 0 p low up (fun t => (lp t).le) le_rfl
      (fun t => by rw [neg_zero]; exact (pn t).le) s i
    rwa [add_zero] at e
  obtain ⟨r,hr⟩ := active
  have z : (∑ s, L s) ≤ M * (C * L i) := by
    apply (Finset.sum_le_sum (s := Finset.univ) fun s _ => len s).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hc.le (lp i).le)
  have nle : (n:ℝ) ≤ 2*(M*(C*L i)) := (shiftLarge p n r hr).trans
    (mul_le_mul_of_nonneg_left z (by norm_num))
  refine (mul_le_mul nle price (h j) (by have := lp i; positivity)).trans ?_
  calc
    _ = 2*M*C*E*(a*L i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le i) (by positivity)

end SpatialBarrier

end

/-! ### BlockWalk -/

section

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] {R : ι → ι → Prop} {P : ι → ι → ℝ} {C : ι → Prop}
  {i : ι}

noncomputable def innerMatrix (R : ι → ι → Prop) (i : ι) (P : ι → ι → ℝ)
    (a b : blockOf R i) := P a.val b.val

theorem blockWalk (P : ι → ι → ℝ) (n : ℕ) (a : blockOf R i) :
    walk (blockPart R P) n a.val = walk (innerMatrix R i P) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [walk]
    rw [blockSum P (walk (blockPart R P) n) a]
    exact Finset.sum_congr rfl fun j _ => by rw [ih]; rfl

theorem blockShift (h : MixedBlocks R C P) (c : C i) (n : ℕ) (a : blockOf R i) :
    mixedShift R C P n a.val = walkShift (innerMatrix R i P) n a := by
  classical
  unfold mixedShift
  rw [ite_eq_left ((h.stable i _ a.property).mpr c)]
  simp only [walkShift,walkLength,blockWalk P _ a]

theorem insideBudget [DecidableEq ι] (h : MixedBlocks R C P) (c : C i) (n : ℕ) (v : ι → ℝ)
    (a : blockOf R i) :
    shiftedRow P (mixedShift R C P n) v a.val +
      ∑ j ∈ (blockOf R i)ᶜ, v j * P j a.val =
    shiftedRow (innerMatrix R i P) (walkShift (innerMatrix R i P) n)
      (fun j => v j.val) a := by
  classical
  unfold shiftedRow
  rw [blockShift h c n a,← Finset.sum_add_sum_compl (blockOf R i)
    (fun j => v j * P j a.val),sub_add_eq_sub_sub,sub_add_cancel]
  congr 1
  exact (Finset.sum_attach _ (fun j => v j * P j a.val)).symm

end SpatialBarrier

end

/-! ### BlockGain -/

section

open Relation
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

theorem blockGain (R : ι → ι → Prop) (i : ι) (K δ : ℝ) (hk : 0 ≤ K) (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (C : ι → Prop) (P : ι → ι → ℝ) (n : ℕ) (v : ι → ℝ),
      MixedBlocks R C P → (∀ l, ∑ j, P j l ≤ K) → (∀ l j, R l j → δ ≤ P j l) →
      (∀ j, 0 ≤ shiftedRow P (mixedShift R C P n) v j) →
      (∃ a ∈ blockOf R i, 0 < mixedShift R C P n a) →
      ∀ a ∈ blockOf R i, ∀ b ∈ blockOf R i, ∀ j ∉ blockOf R i,
        (n : ℝ) * (v j * P j a) ≤ D * v b := by
  classical
  let T : blockOf R i → blockOf R i → Prop := fun a b => R b.val a.val
  have conn (a b : blockOf R i) : ReflTransGen T a b := by
    have e := blockPath b a
    induction e with
    | refl => exact .refl
    | tail _ t ih => exact ih.head t
  obtain ⟨D,p,g⟩ := shiftAmplification T conn K δ hk hd
  refine ⟨D,p,?_⟩
  intro C P n v h s l hv act a ha b hb j hj
  obtain ⟨x,hx,r⟩ := act
  have c : C i := by
    apply (h.stable i x hx).mp
    by_contra w
    simp [mixedShift,w] at r
  have vp := h.minimum n v hv
  let U := innerMatrix R i P
  let V : blockOf R i → ℝ := fun a => v a.val
  have sum (a : blockOf R i) : ∑ y, U y a ≤ K :=
    (Finset.sum_attach _ (fun y => P y a.val)).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => h.pos y a.val)).trans (s a.val))
  have out (a y : ι) : 0 ≤ v y * P y a := mul_nonneg (vp y) (h.pos y a)
  have nn (a : blockOf R i) : 0 ≤ shiftedRow U (walkShift U n) V a := by
    unfold V U
    rw [← insideBudget h c n v a]
    exact add_nonneg (hv _) (Finset.sum_nonneg fun y _ => out _ y)
  have xx : 0 < walkShift U n ⟨x,hx⟩ := by
    unfold U
    rw [← blockShift h c n]
    exact r
  have t := g U n V (fun y a => h.pos y.val a.val)
    (fun y a => l a.val y.val) sum nn ⟨⟨x,hx⟩,xx⟩ ⟨a,ha⟩ ⟨b,hb⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) t
  unfold V U
  rw [← insideBudget h c n v ⟨a,ha⟩]
  exact le_add_of_nonneg_of_le (hv a) (Finset.single_le_sum (fun y _ => out a y)
    (Finset.mem_compl.mpr hj))

end SpatialBarrier

end

/-! ### SmoothShift -/

section

open scoped ContDiff
open ContinuousLinearMap Real

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

theorem walkSmooth (n : ℕ) (i : ι) : ContDiff ℝ ∞ (fun P : ι → ι → ℝ => walk P n i) := by
  induction n generalizing i with
  | zero => exact contDiff_const
  | succ n ih =>
    change ContDiff ℝ ∞ (fun P : ι → ι → ℝ => ∑ j, walk P n j * P j i)
    fun_prop

theorem walkShiftSmooth {P : ι → ι → ℝ} (p : ∀ j i, 0 ≤ P j i) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun Q => walkShift Q n) P := by
  apply contDiffAt_pi.mpr
  intro i
  have s : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have w (m : ℕ) := walkSmooth m i
  have a : ContDiff ℝ ∞ (fun Q : ι → ι → ℝ =>
      walk Q (n+1) i * smoothTransition (4 * walk Q (n+1) i - 1)) := by fun_prop
  have d : ContDiff ℝ ∞ (fun Q : ι → ι → ℝ => walkLength Q n i) := by
    unfold walkLength
    fun_prop
  exact a.contDiffAt.div d.contDiffAt (zero_lt_one.trans_le (walkLengthOne p n i)).ne'

private noncomputable def pairOp (x : (ι → ι → ℝ) × (ι → ℝ)) :=
  LinearMap.toContinuousLinearMap (shiftOp x.1 x.2)

private noncomputable def pairLinear :
    ((ι → ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun x := pairOp x - pairOp 0
  map_add' x y := by
    ext v i
    simp [pairOp,shiftOp,shiftedRow,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    ext v i
    simp [pairOp,shiftOp,shiftedRow,← Finset.mul_sum,mul_left_comm]
    ring

noncomputable def walkOp (P : ι → ι → ℝ) (n : ℕ) :=
  LinearMap.toContinuousLinearMap (shiftOp P (walkShift P n))

theorem walkOpSmooth {P : ι → ι → ℝ} (p : ∀ j i, 0 ≤ P j i) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun Q => walkOp Q n) P := by
  have eq : (fun Q => walkOp (ι := ι) Q n) = (fun Q =>
      LinearMap.toContinuousLinearMap pairLinear (Q,walkShift Q n) + pairOp 0) := by
    funext Q
    exact (sub_add_cancel _ _).symm
  rw [eq]
  have a := walkShiftSmooth p n
  fun_prop

theorem walkInverseSmooth {P : ι → ι → ℝ} (p : ∀ j i, 0 ≤ P j i) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun Q => (walkOp Q n).inverse) P := by
  have bij := shiftedBijective p (fun i => zero_lt_one.trans_le (walkLengthOne p n i))
    (fun i => (by norm_num : (0:ℝ) < 1/2).trans_le (shiftedLength p n i).1)
  have inv : (walkOp P n).IsInvertible :=
    ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv,rfl⟩
  exact ContDiffAt.fun_comp (g := ContinuousLinearMap.inverse) (f := fun Q => walkOp Q n)
    P inv.contDiffAt_map_inverse (walkOpSmooth p n)

end SpatialBarrier

end

/-! ### MixedInverse -/

section

open scoped ContDiff
open ContinuousLinearMap

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] {R : ι → ι → Prop} {C : ι → Prop} {P : ι → ι → ℝ}

theorem mixedShiftSmooth (R : ι → ι → Prop) (C : ι → Prop)
    (p : ∀ j i, 0 ≤ P j i) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun Q => mixedShift R C Q n) P := by
  classical
  have b : ContDiff ℝ ∞ (blockPart R) := by
    apply contDiff_pi.mpr
    intro j
    apply contDiff_pi.mpr
    intro i
    by_cases e : j ∈ blockOf R i
    · simp only [blockPart,ite_eq_left e]
      fun_prop
    · simp only [blockPart,ite_eq_right e]
      exact contDiff_const
  have d := (walkShiftSmooth (blockPartNonneg R p) n).comp P b.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  by_cases e : C i
  · simp only [mixedShift,ite_eq_left e]
    exact contDiffAt_pi.mp d i
  · simp only [mixedShift,ite_eq_right e]
    exact contDiffAt_const

private noncomputable def jointOp (x : (ι → ι → ℝ) × (ι → ℝ)) :=
  LinearMap.toContinuousLinearMap (shiftOp x.1 x.2)

private noncomputable def jointLinear :
    ((ι → ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun x := jointOp x - jointOp 0
  map_add' x y := by
    ext v i
    simp [jointOp,shiftOp,shiftedRow,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    ext v i
    simp [jointOp,shiftOp,shiftedRow,← Finset.mul_sum,mul_left_comm]
    ring

noncomputable def mixedOp (R : ι → ι → Prop) (C : ι → Prop) (P : ι → ι → ℝ) (n : ℕ) :=
  LinearMap.toContinuousLinearMap (shiftOp P (mixedShift R C P n))

theorem MixedBlocks.invertible (h : MixedBlocks R C P) (n : ℕ) :
    (mixedOp R C P n).IsInvertible :=
  ⟨(LinearEquiv.ofBijective _ (h.bijective n)).toContinuousLinearEquiv,rfl⟩

theorem MixedBlocks.smooth (h : MixedBlocks R C P) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun Q => (mixedOp R C Q n).inverse) P := by
  apply ContDiffAt.fun_comp (g := ContinuousLinearMap.inverse) (f := fun Q => mixedOp R C Q n)
    P (h.invertible n).contDiffAt_map_inverse
  have eq : (fun Q => mixedOp R C Q n) = (fun Q =>
      LinearMap.toContinuousLinearMap jointLinear (Q,mixedShift R C Q n) + jointOp 0) := by
    funext Q
    exact (sub_add_cancel _ _).symm
  rw [eq]
  have a := mixedShiftSmooth R C h.pos n
  fun_prop

theorem MixedBlocks.solve (h : MixedBlocks R C P) (n : ℕ) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    shiftedRow P (mixedShift R C P n) ((mixedOp R C P n).inverse b) = b ∧
    ∀ i, 0 ≤ (mixedOp R C P n).inverse b i := by
  have eq := (h.invertible n).self_apply_inverse b
  exact ⟨eq,h.minimum n _ fun i => (hb i).trans_eq (congrFun eq i).symm⟩

end SpatialBarrier

end

/-! ### MixedSupport -/

section

open Relation
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι] {R : ι → ι → Prop} {C : ι → Prop} {P : ι → ι → ℝ}

theorem MixedBlocks.off (h : MixedBlocks R C P) (n : ℕ) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (i : ι) (absent : ∀ j, ReflTransGen R i j → b j = 0) :
    (mixedOp R C P n).inverse b i = 0 := by
  classical
  let v := (mixedOp R C P n).inverse b
  let z := fun j => if ReflTransGen R i j then -v j else 0
  obtain ⟨e,p⟩ := h.solve n b hb
  have a : ∀ l, 0 ≤ shiftedRow P (mixedShift R C P n) z l := by
    intro l
    unfold shiftedRow
    by_cases r : ReflTransGen R i l
    · have eq : ∑ j, z j * P j l = -∑ j, v j * P j l := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases (h.pos j l).eq_or_lt with t|t
        · rw [← t,mul_zero,mul_zero,neg_zero]
        simp only [z,ite_eq_left (r.tail (h.edges j l t)),neg_mul]
      have f : (1 + mixedShift R C P n l)*v l - ∑ j, v j*P j l = 0 :=
        (congrFun e l).trans (absent l r)
      rw [eq,show z l = -v l from ite_eq_left r,mul_neg]
      linarith only [f]
    · rw [show z l = 0 from ite_eq_right r,mul_zero]
      apply sub_nonneg.mpr
      refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg ?_ (h.pos j l)
      unfold z
      split
      · exact neg_nonpos.mpr (p j)
      · exact le_rfl
  have t := h.minimum n z a i
  rw [show z i = -v i from ite_eq_left ReflTransGen.refl] at t
  exact le_antisymm (neg_nonneg.mp t) (p i)

theorem mixedBounds (R : ι → ι → Prop) (C : ι → Prop) (p : ∀ j i, 0 ≤ P j i)
    (K : ℝ) (sum : ∀ i, ∑ j, P j i ≤ K) (n : ℕ) (i : ι) :
    0 ≤ mixedShift R C P n i ∧ mixedShift R C P n i ≤ K := by
  have q := blockPartNonneg R p
  unfold mixedShift
  split
  · refine ⟨shiftNonneg q n i,walkShiftBound q K ?_ n i⟩
    intro l
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum l)
    unfold blockPart
    split
    · exact le_rfl
    · exact p _ _
  · exact ⟨le_rfl,(Finset.sum_nonneg fun j _ => p j i).trans (sum i)⟩

end SpatialBarrier

end

/-! ### MixedFloor -/

section

open Relation
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

theorem mixedFloor (R : ι → ι → Prop) (K δ : ℝ) (hk : 0 ≤ K) (hd : 0 < δ)
    (i j : ι) (r : ReflTransGen R i j) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : ι → Prop) (P : ι → ι → ℝ) (n : ℕ) (b : ι → ℝ),
      MixedBlocks R C P → (∀ l, ∑ a, P a l ≤ K) → (∀ l a, R l a → δ ≤ P a l) →
      (∀ l, 0 ≤ b l) → c * b j ≤ (mixedOp R C P n).inverse b i := by
  induction r using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨1/(1+K),by positivity,?_⟩
    intro C P n b h s _ hb
    obtain ⟨e,p⟩ := h.solve n b hb
    have eq := congrFun e j
    unfold shiftedRow at eq
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 1 + K),← eq]
    exact (sub_le_self _ (Finset.sum_nonneg fun l _ => mul_nonneg (p l) (h.pos l j))).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mixedBounds R C h.pos K s n j).2) (p j))
  | @head l a edge _ ih =>
    obtain ⟨c,cp,t⟩ := ih
    refine ⟨(δ*c)/(1+K),by positivity,?_⟩
    intro C P n b h s low hb
    obtain ⟨e,p⟩ := h.solve n b hb
    have bound := sub_nonneg.mp (show 0 ≤ shiftedRow P (mixedShift R C P n)
        ((mixedOp R C P n).inverse b) l by rw [e]; exact hb l)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1 + K),mul_assoc,mul_comm δ,
      mul_comm _ (1+K)]
    exact (mul_le_mul (t C P n b h s low hb) (low l a edge) hd.le (p a)).trans
      ((Finset.single_le_sum (fun q _ => mul_nonneg (p q) (h.pos q l))
        (Finset.mem_univ a)).trans (bound.trans (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mixedBounds R C h.pos K s n l).2) (p l))))

end SpatialBarrier

end

/-! ### ExitGain -/

section

open Relation
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem exitStep {R : ι → ι → Prop} (B : Finset ι) {i y : ι} (r : ReflTransGen R i y)
    (b : i ∈ B) (o : y ∉ B) :
    ∃ a ∈ B, ∃ j ∉ B, R a j ∧ ReflTransGen R j y := by
  induction r using ReflTransGen.head_induction_on with
  | refl => exact (o b).elim
  | @head l a e t ih =>
    by_cases h : a ∈ B
    · exact ih h
    exact ⟨l,b,a,h,e,t⟩

theorem exitGain (R : ι → ι → Prop) (K δ : ℝ) (hk : 0 ≤ K) (hd : 0 < δ)
    (i y : ι) (r : ReflTransGen R i y) (o : ¬ ReflTransGen R y i) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : ι → Prop) (P : ι → ι → ℝ) (n : ℕ) (b : ι → ℝ),
      MixedBlocks R C P → (∀ a, ∑ j, P j a ≤ K) → (∀ a j, R a j → δ ≤ P j a) →
      (∀ j, 0 ≤ b j) → (∃ a ∈ blockOf R i, 0 < mixedShift R C P n a) →
      c * n * b y ≤ (mixedOp R C P n).inverse b i := by
  have bi : i ∈ blockOf R i := memBlock.mpr ⟨.refl,.refl⟩
  obtain ⟨a,ha,j,hj,e,t⟩ := exitStep _ r bi (fun f => o (memBlock.mp f).2)
  obtain ⟨c,cp,s⟩ := mixedFloor R K δ hk hd j y t
  obtain ⟨D,dp,g⟩ := blockGain R i K δ hk hd
  refine ⟨c*δ/D,by positivity,?_⟩
  intro C P n b h sum l p act
  obtain ⟨eq,vp⟩ := h.solve n b p
  have z := g C P n ((mixedOp R C P n).inverse b) h sum l
    (fun k => by rw [eq]; exact p k) act a ha i bi j hj
  have w := mul_le_mul (s C P n b h sum l p) (l a j e) hd.le (vp j)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ dp,mul_comm _ D]
  exact (show c * δ * n * b y = n * (c * b y * δ) by ring).trans_le
    ((mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans z)

end SpatialBarrier

end

/-! ### GainHorizon -/

section

open Relation Filter
namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

noncomputable def reachableCost (R : ι → ι → Prop) (f : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ y, if ReflTransGen R i y then f y else 0

theorem gainHorizon (R : ι → ι → Prop) (K δ A : ℝ) (hk : 0 ≤ K) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (C : ι → Prop) (P : ι → ι → ℝ) (b : ι → ℝ),
      MixedBlocks R C P → (∀ a, ∑ j, P j a ≤ K) → (∀ a j, R a j → δ ≤ P j a) →
      (∀ j, 0 ≤ b j) → ∀ i, (∀ y ∈ blockOf R i, b y = 0) →
      (∃ a ∈ blockOf R i, 0 < mixedShift R C P n a) →
      A * reachableCost R b i ≤ (mixedOp R C P n).inverse b i := by
  classical
  let M : ℝ := Fintype.card ι + 1
  have mp : 0 < M := by unfold M; positivity
  have e : ∀ᶠ n : ℕ in atTop, ∀ i y, ReflTransGen R i y → ¬ReflTransGen R y i →
      ∀ (C : ι → Prop) (P : ι → ι → ℝ) (b : ι → ℝ), MixedBlocks R C P →
      (∀ a, ∑ j, P j a ≤ K) → (∀ a j, R a j → δ ≤ P j a) →
      (∀ j, 0 ≤ b j) → (∃ a ∈ blockOf R i, 0 < mixedShift R C P n a) →
      M*A*b y ≤ (mixedOp R C P n).inverse b i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun y => ?_
    by_cases r : ReflTransGen R i y ∧ ¬ReflTransGen R y i
    · obtain ⟨c,cp,g⟩ := exitGain R K δ hk hd i y r.1 r.2
      obtain ⟨N,t⟩ := exists_nat_gt (M*A/c)
      filter_upwards [eventually_ge_atTop N] with n hn
      intro _ _ C P b h s l p a
      have u := (div_le_iff₀ cp).mp (t.le.trans (Nat.cast_le.mpr hn))
      rw [mul_comm (n : ℝ)] at u
      exact (mul_le_mul_of_nonneg_right u (p y)).trans (g C P n b h s l p a)
    exact Eventually.of_forall fun _ x z => (r ⟨x,z⟩).elim
  filter_upwards [e] with n g
  intro C P b h s l p i off act
  let v := (mixedOp R C P n).inverse b i
  have vp : 0 ≤ v := (h.solve n b p).2 i
  apply le_of_mul_le_mul_left _ mp
  rw [← mul_assoc,reachableCost,Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => v) ?_).trans ?_
  · intro y _
    split
    · rename_i r
      by_cases t : ReflTransGen R y i
      · rw [off y (memBlock.mpr ⟨r,t⟩),mul_zero]
        exact vp
      exact g i y r t C P b h s l p act
    rw [mul_zero]
    exact vp
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) vp

end SpatialBarrier

end
