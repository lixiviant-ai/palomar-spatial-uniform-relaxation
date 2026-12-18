module

public import SpatialRelaxation.SelectorExterior

/- Adapted from Spatial.Parts 13–17 of spatial-global-attractor (Apache-2.0).
The plateau estimate only needs the uniform ceiling for means in the tube. -/
@[expose] public section

/-! ### ChartBridgeExpense (Part15) -/


section

open Filter Topology Set
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


theorem hitBounds (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (lp : ∀ i, i ∉ A → 0 < L i) (M : S → ℝ) :
    ∀ᶠ C in atTop, ∀ o : N.hitAtoms A F, ∀ u ∈ shelf A L M, hitCoeff u o ∈ Icc 0 C := by
  refine eventually_all.mpr fun o => ?_
  have a : Continuous (residentPart A) := by
    apply continuous_pi
    intro i
    by_cases b : i ∈ A <;> simp only [residentPart,b,↓reduceIte] <;> fun_prop
  have b : Continuous (fun u => hitCoeff u o) := by
    unfold hitCoeff flux monomial
    fun_prop
  obtain ⟨B,w⟩ := (show IsCompact (shelf A L M) from isCompact_Icc).exists_bound_of_continuousOn
    b.continuousOn
  filter_upwards [eventually_ge_atTop B] with C bc
  intro u z
  exact ⟨mul_nonneg (N.fluxPos (residentPos A (shelfPos lp z)) _).le (Nat.cast_nonneg _),
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (w u z).trans bc)⟩

theorem hitMassPos (up : ∀ i, 0 < u i) (o : N.hitAtoms A F) : 0 < hitMass u o := by
  apply monomialPos
  intro i
  by_cases b : i ∈ A <;> simp [missingPart,b,up i]

noncomputable def donorExpense (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (C : ℝ) :=
  let H := edgeCost (N.inverseField A F M n u) (N.yieldField A F M n u) C
  (∑ k : donors A F, ∑ j : donors A F, max (N.faceMatrix A F u M n j.val k.val) 0*H j) +
    (∑ o : N.hitAtoms A F, C*H o.2.val) +
    Fintype.card ↥(donors A F)*(Fintype.card ↥(donors A F)*correctionCost (Fintype.card ↥F) C)

set_option maxHeartbeats 500000 in
theorem expenseBound {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (M : S → ℝ) (n : ℕ) (C : ℝ) :
    ∃ D ≥ (0:ℝ), ∀ u ∈ shelf A L M, N.donorExpense A F u M n C ≤ D := by
  have k : IsCompact (shelf A L M) := isCompact_Icc
  have b : ContinuousOn (fun u => N.donorExpense A F u M n C) (shelf A L M) := by
    intro u z
    have p := shelfPos lp z
    have r := fun i (_ : i ∉ A) => z.2 i
    have y := (faceSmooth c p r n).continuousAt
    have v := (physicalInverse c p r n).2.1.continuousAt
    have g := (matrixSmooth (N := N) (donors A F) p r n).continuousAt
    apply ContinuousAt.continuousWithinAt
    let f (a : (S → S → ℝ) × (S → S → ℝ) × (S → F → ℝ)) :=
      let H := edgeCost (fun j i : donors A F => a.2.1 j.val i.val)
        (fun j : donors A F => a.2.2 j.val) C
      (∑ k : donors A F, ∑ j : donors A F, max (a.1 j.val k.val) 0 * H j) +
        (∑ o : N.hitAtoms A F, C*H o.2.val) +
        Fintype.card ↥(donors A F)*(Fintype.card ↥(donors A F)*correctionCost (Fintype.card ↥F) C)
    have cf : Continuous f := by
      dsimp only [f,edgeCost]
      fun_prop
    have t := cf.continuousAt.comp (g.prodMk (v.prodMk y))
    exact t
  obtain ⟨H,h⟩ := k.exists_bound_of_continuousOn b
  refine ⟨|H|,abs_nonneg _,fun u z => (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  exact (h u z).trans (le_abs_self _)

end SpatialBarrier.Network

end


/-! ### RowSupply (Part15) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ} {i j : S}

theorem faceEdge (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (t : N.faceMatrix A F u M n j i ≠ 0) :
    N.route A (donors A F) i j := by
  have h := N.physicalRouting A (donors A F) p ub
  by_cases e : j = i
  · exact .inl e.symm
  apply (h.graph i j).mp
  apply (h.nonneg j i).lt_of_ne
  intro z
  apply t
  unfold faceMatrix donorMatrix drift
  rw [ite_eq_right e,← z,sub_zero,mul_zero]

theorem rowSupply (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (k : F) (b : i ∈ donors A F) :
    N.rowOutput A F u M n k i = ∑ e, N.singletonRates A u i e *
      charge (projection A (N.dst e)) (fun j => tag A F j k) := by
  have h := N.physicalRouting A (donors A F) p ub
  have eq := columnCharge (N := N) (s := A) i (N.singletonRates A u i) (fun j => tag A F j k)
  simp only [tagOff i b,sub_zero] at eq
  refine Eq.trans ?_ eq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [faceMatrix,h.column n b]
  by_cases e : j = i
  · simp [e,tagOff i b]
  rw [ite_eq_right e,sub_zero]

theorem rowAbsent (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (k : F) (b : i ∈ donors A F) (m : i ∉ N.capableRow A F k) :
    N.rowOutput A F u M n k i = 0 ∧
    ∀ j ∈ N.capableRow A F k, N.faceMatrix A F u M n j i = 0 := by
  classical
  have a : ¬ N.reachesGroup A F i k := fun w => m (Finset.mem_filter.mpr ⟨b,w⟩)
  constructor
  · refine Finset.sum_eq_zero fun y _ => ?_
    by_cases z : N.faceMatrix A F u M n y i = 0
    · rw [z,mul_zero]
    have t : tag A F y k = 0 := by
      unfold tag
      apply ite_eq_right
      rintro ⟨x,l,rfl⟩
      exact a ⟨x,l,ReflTransGen.single (faceEdge p ub n z)⟩
    rw [t,zero_mul]
  intro j l
  obtain ⟨x,r,path⟩ := (Finset.mem_filter.mp l).2
  by_contra z
  exact a ⟨x,r,path.head (faceEdge p ub n z)⟩

end SpatialBarrier.Network

end


/-! ### ChartBridgeArrival (Part15) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


def donorArrival (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (q L M : S → ℝ)
    (C s : ℝ) :=
  ∀ u, DriftBox A L M s u → ∀ (n : ℕ) (T : ℝ) (e : E) (j : donors A F),
    0 < N.dst e j.val →
      Arrival (N.inverseField A F M n u) (totals A F u) (N.yieldField A F M n u)
        T C (N.dissipation u q) (exp (-T)) j (monomial (missingPart A u) (N.src e)) (u j.val)

theorem arrivalLate {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (hq : ∀ i, 0 < q i) (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∀ᶠ C in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), N.donorArrival A F q L M C s := by
  have h : ∀ᶠ C in atTop, ∀ (e : E) (k : S),
      N.flux q e ≤ N.flux (residentPart A L) e*C ∧
      monomial (M/q) (N.dst e)/(M/q) k/q k ≤ C ∧
      1 ≤ N.flux q e*C ∧ N.incoming q M e k ≤ N.flux (residentPart A L) e*C := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun k => ?_
    have b := N.fluxPos (residentPos A lp) e
    have t := N.fluxPos hq e
    filter_upwards [eventually_ge_atTop (N.flux q e / N.flux (residentPart A L) e),
      eventually_ge_atTop (monomial (M/q) (N.dst e)/(M/q) k/q k),
      eventually_ge_atTop (1 / N.flux q e),
      eventually_ge_atTop (N.incoming q M e k / N.flux (residentPart A L) e)] with C a d r z
    exact ⟨(div_le_iff₀' b).mp a,d,(div_le_iff₀' t).mp r,(div_le_iff₀' b).mp z⟩
  filter_upwards [h,activeLate fam c hq lp mp] with C a b
  filter_upwards [b] with s act
  intro u box m T e j t
  obtain ⟨w,x,y,z⟩ := a e j.val
  refine N.physicalArrival A lp box.lower hq box.pos box.upper e j.val j t w x y z ?_
  intro k p v r g
  have vp : 0 < v := by
    rcases r with rfl|rfl
    · apply monomialPos
      intro i
      by_cases l : i ∈ A <;> simp [missingPart,l,box.pos i]
    exact box.pos j.val
  exact (act j k u box m p T v vp g).1

theorem donorArrival.off {s C : ℝ} (h : N.donorArrival A F q L M C s)
    (box : DriftBox A L M s u) (n : ℕ) (T : ℝ) (j k : donors A F) (ne : j ≠ k)
    (pos : 0 < N.faceMatrix A F u M n j.val k.val) :
    Arrival (N.inverseField A F M n u) (totals A F u) (N.yieldField A F M n u)
      T C (N.dissipation u q) (exp (-T)) j (u k.val) (u j.val) := by
  obtain l|⟨_,e,src,dst⟩ := faceEdge (fun i _ => box.pos i) (fun i _ => box.upper i) n pos.ne'
  · exact (ne (Subtype.ext l.symm)).elim
  have r := h u box n T e j (by
    simpa only [projection,ite_eq_left (Finset.mem_filter.mp j.property).1] using! dst)
  rwa [← projectMass A u (N.src e),src,missingUnit u (Finset.mem_filter.mp k.property).1] at r

end SpatialBarrier.Network

end


/-! ### ChartBridgeGrowth (Part15) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


omit [DecidableEq S] in
theorem missingGrowth (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (M : S → ℝ) :
    ∃ H ≥ (0:ℝ), ∀ u, (∀ i, 0 < u i) → u ≤ M →
      missing A (N.field u) ≤ H*missing A u := by
  let c e := ∑ i ∈ A, |N.outgoing M e i|
  let H := ∑ i ∈ A, ∑ e, c e*(N.dst e i : ℝ)
  have p (e) : 0 ≤ c e := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun e _ =>
    mul_nonneg (p e) (Nat.cast_nonneg _)
  refine ⟨H,hp,?_⟩
  intro u up ub
  unfold H missing field
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  have f := N.fluxPos up e
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg (N.src e i))) f.le).trans
  rw [mul_right_comm (c e)]
  rcases Nat.eq_zero_or_pos (N.dst e i) with z|z
  · simp [z]
  obtain ⟨j,b,t⟩ := (cut e).mpr ⟨i,hi,z.ne'⟩
  have a : N.flux u e ≤ N.outgoing M e j * u j := by
    unfold flux outgoing
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (stripFactor up ub _ _ (Nat.pos_of_ne_zero t)) (N.positive e).le
  have w : N.outgoing M e j ≤ c e := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |N.outgoing M e i|) (fun _ _ => abs_nonneg _) b)
  exact mul_le_mul_of_nonneg_right (a.trans
    (mul_le_mul w (Finset.single_le_sum (f := u) (fun k _ => (up k).le) b)
      (up j).le (p e))) (Nat.cast_nonneg _)

omit [DecidableEq S] in
theorem fieldLowerLate (N : Network S E) (M : S → ℝ) :
    ∀ᶠ C in atTop, ∀ u, (∀ i, 0 < u i) → u ≤ M →
      ∀ B : Finset S, -(C*missing B u) ≤ missing B (N.field u) := by
  have h : ∀ᶠ C in atTop, ∀ i, ∀ u, (∀ j, 0 < u j) → u ≤ M →
      -(N.field u i) ≤ C*u i := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨b,_,a⟩ := Entry.ownLoss N i M
    filter_upwards [eventually_ge_atTop b] with C l
    intro u up ub
    exact (a u (fun j => (up j).le) ub).trans (mul_le_mul_of_nonneg_right l (up i).le)
  filter_upwards [h] with C z
  intro u up ub B
  unfold missing
  rw [neg_le,Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => z i u up ub

end SpatialBarrier.Network

end


/-! ### ChartBridgeDrift (Part15) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


structure DriftBounds (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (q L M : S → ℝ)
    (n : ℕ) (J C s : ℝ) : Prop where
  cp : 1 ≤ C
  su : s ≤ 1
  small : (C+1)*C*s ≤ 1/2
  slow : ∀ u, DriftBox A L M s u → -C ≤ J * -(missing A (N.field u) / missing A u)
  active : ∀ i j, N.donorActive A F q L M C s i j
  arrive : N.donorArrival A F q L M C s
  hit : ∀ o : N.hitAtoms A F, ∀ u ∈ shelf A L M, hitCoeff u o ∈ Set.Icc 0 C
  lower : ∀ u, (∀ i, 0 < u i) → u ≤ M → ∀ B : Finset S,
    -(C*missing B u) ≤ missing B (N.field u)
  rates : ∀ u ∈ shelf A L M, (∀ i, 0 < u i) →
    (∀ j i, N.rateBound q C (fun y => N.inverseField A F M n y j i) u) ∧
    (∀ j k, N.rateBound q C (fun y => N.yieldField A F M n y j k) u)

theorem driftBoundsLate {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (h : N.Balanced q) (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (n : ℕ) {J : ℝ} (jp : 1 ≤ J) :
    ∀ᶠ C in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), N.DriftBounds A F q L M n J C s := by
  obtain ⟨H,_,w⟩ := missingGrowth cut M
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (J*H),
    activeLate fam c h.1 lp mp,arrivalLate fam c h.1 lp mp,hitBounds N A F lp M,
    fieldLowerLate N M,ratesLate c h lp M n] with C cp big a b d f g
  have z : ∀ᶠ s in 𝓝[>] (0:ℝ), (C+1)*C*s ≤ 1/2 := by
    have y : Continuous (fun s : ℝ => (C+1)*C*s) := by fun_prop
    exact (y.continuousWithinAt.eventually (gt_mem_nhds
      (show (C+1)*C*(0:ℝ) < 1/2 by norm_num))).mono fun _ t => t.le
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos),z,a,b]
    with s su sm act arr
  refine ⟨cp,su.le,sm,?_,act,arr,d,f,g⟩
  intro u box
  have r := (div_le_iff₀ box.nonempty).mpr (w u box.pos box.upper)
  rw [mul_neg,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left r (zero_le_one.trans jp)).trans big

end SpatialBarrier.Network

end


/-! ### ChartBridgeTiny (Part15) -/


section

open Real
namespace SpatialBarrier.Correction

variable {G O : Type*} [Fintype G] [Fintype O] {K v σ : ℝ}
    {X w : G → ℝ} {Y : O → G → ℝ} {Q : O → O → ℝ}

theorem feeMass (vp : 0 < v) (vu : v ≤ 1) (sp : 0 < σ) (su : σ ≤ 1)
    (p : ∀ i, 0 ≤ X i) (q : ∀ i, 0 ≤ w i) (k : 4*(∑ i, w i) ≤ K) :
    v*fee X w (K*(-log σ)) v ≤ K*σ := by
  have z := Finset.sum_nonneg (s := Finset.univ) (fun i _ => q i)
  have kp : 0 ≤ K := by linarith
  by_cases b : fee X w (K*(-log σ)) v = 0
  · rw [b,mul_zero]; positivity
  have a := feeActive (.inl b)
  have f := feeSmall vp vu sp su p q k a
  have l : √v ≤ σ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨sp.le,f.le.trans (pow_le_pow_of_le_one sp.le su (by norm_num))⟩
  have e : (∑ i, w i) * log v ≤ ∑ i, w i*log (X i+v) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (log_le_log vp (le_add_of_nonneg_left (p i))) (q i)
  have t := (rampRange (score X w (K*(-log σ)) v)).2.2
  rw [max_eq_left a.le] at t
  have z' : fee X w (K*(-log σ)) v ≤ (∑ i, w i)*(-log v) := by
    unfold score at t
    unfold fee score
    linarith only [t,e,log_nonpos vp.le vu,
      mul_nonneg kp (neg_nonneg.mpr (log_nonpos sp.le su))]
  calc
    _ ≤ v*((∑ i, w i)*(-log v)) := mul_le_mul_of_nonneg_left z' vp.le
    _ = (∑ i, w i)*√v*(√v*(-log v)) := by
      linear_combination (∑ i, w i)*log v * sq_sqrt vp.le
    _ ≤ (∑ i, w i)*√v*2 := mul_le_mul_of_nonneg_left (Frame.rootLogBound vp) (by positivity)
    _ ≤ (∑ i, w i)*σ*2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l z) (by norm_num)
    _ ≤ K*σ := by linarith only [mul_le_mul_of_nonneg_right k sp.le,mul_nonneg z sp.le]

theorem reachMass (vp : 0 < v) (vu : v ≤ 1) (sp : 0 < σ) (su : σ ≤ 1)
    (p : ∀ i, 0 ≤ X i) (q : ∀ j i, 0 ≤ Y j i) (k : ∀ j, 4*(∑ i, Y j i) ≤ K)
    (kp : 0 ≤ K) (Q : O → O → ℝ) (j : O) :
    v * reachableFees Q X Y (K*(-log σ)) j v ≤ Fintype.card O*(K*σ) := by
  unfold reachableFees
  rw [Finset.mul_sum,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact feeMass vp vu sp su p (q i) (k i)
  rw [mul_zero]
  positivity

end SpatialBarrier.Correction

end


/-! ### ChartBridgeContract (Part15) -/


section

open Filter Topology Set Real MeasureTheory
namespace SpatialBarrier.Network.PatchData
open SpatialBarrier.Frame Correction

universe us uo
variable {S : Type us} {E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q d : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)

omit [Fintype S] in
theorem terminalFacts (A : Finset S) (F : Finset (Finset A)) :
    (∀ z, terminalSet A F z ⊆ A) ∧ (∀ i : donors A F, i.val ∈ A) ∧
    (∀ (i : donors A F) z, i.val ∉ terminalSet A F z) := by
  refine ⟨?_,fun i => (Finset.mem_filter.mp i.property).1,?_⟩
  · intro z i t
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp t
    exact a.property
  intro i z t
  obtain ⟨a,b,w⟩ := Finset.mem_image.mp t
  exact (Finset.mem_filter.mp i.property).2 z a b w

end SpatialBarrier.Network.PatchData

end


/-! ### ChartBridgeLine (Part15) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


omit [Fintype S] [DecidableEq S] in
theorem missingAlong (B : Finset S) (u v : S → ℝ) :
    HasDerivAt (fun t : ℝ => missing B (u + t • v)) (missing B v) 0 := by
  have h : (fun t : ℝ => missing B (u+t • v)) = fun t => missing B u + t * missing B v := by
    funext t
    simp [missing,Finset.sum_add_distrib,Finset.mul_sum]
  rw [h]
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (missing B v)).const_add (missing B u))

omit [Fintype S] in
theorem totalsEq (A : Finset S) (F : Finset (Finset A)) (u : S → ℝ) (k : F) :
    totals A F u k = missing (terminalSet A F k) u := by
  unfold totals groupTotal missing terminalSet
  rw [Finset.sum_image (Subtype.val_injective.injOn)]
  exact Finset.sum_attach k.val (fun i => u i.val)

omit [Fintype S] in
theorem totalsAlong (A : Finset S) (F : Finset (Finset A)) (u v : S → ℝ) (k : F) :
    HasDerivAt (fun t : ℝ => totals A F (u+t • v) k) (totals A F v k) 0 := by
  simp only [totalsEq]
  exact missingAlong _ _ _

omit [Fintype S] in
theorem totalDonor (h : ∀ i, 0 < u i) (k : F) (i : donors A F) :
    totals A F u k + u i.val ≤ missing A u := by
  obtain ⟨sub,mem,out⟩ := PatchData.terminalFacts A F
  rw [totalsEq,add_comm,missing,← Finset.sum_insert (out i k)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset (mem i) (sub k))
    (fun j _ _ => (h j).le)

noncomputable def feeLevel (A : Finset S) (J : ℝ) (v : S → ℝ) :=
  J*(-log (missing A v))

omit [Fintype S] [DecidableEq S] in
theorem feeLevelAlong {J : ℝ} (p : 0 < missing A u) (v : S → ℝ) :
    HasDerivAt (fun t : ℝ => feeLevel A J (u+t • v))
      (J * -(missing A v / missing A u)) 0 := by
  simpa [feeLevel] using! (((missingAlong A u v).log (by simpa using! p.ne')).neg.const_mul J)

omit [Fintype S] [DecidableEq S] in
theorem feeSmall {J C s : ℝ} (jp : 1 ≤ J) (cp : 1 ≤ C)
    (small : (C+1)*C*s ≤ 1/2) (box : DriftBox A L M s u) (su : s ≤ 1) :
    0 ≤ feeLevel A J u ∧ C*exp (-feeLevel A J u) ≤ 1/2 ∧
      (C+1)*C*exp (-feeLevel A J u) ≤ 1/2 := by
  have p := box.nonempty
  have x := log_nonpos p.le (box.tiny.trans su)
  have z : -log (missing A u) ≤ feeLevel A J u := le_mul_of_one_le_left (by linarith) jp
  have b : exp (-feeLevel A J u) ≤ s := by
    exact (exp_le_exp.mpr (show -feeLevel A J u ≤ log (missing A u) by linarith)).trans
        ((exp_log p).trans_le box.tiny)
  have a := (mul_le_mul_of_nonneg_left b (show 0 ≤ (C+1)*C by
    have : 0 ≤ C := by linarith
    positivity)).trans small
  exact ⟨by linarith, (mul_le_mul_of_nonneg_right
    (show C ≤ (C+1)*C by nlinarith) (exp_pos _).le).trans a,a⟩

end SpatialBarrier.Network

end


/-! ### ChartBridgeCore (Part15) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


noncomputable def donorCore (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (J : ℝ) (u : S → ℝ) :=
  potential (N.inverseField A F M n u) (totals A F u) (N.yieldField A F M n u)
    (feeLevel A J u) (fun i : donors A F => u i.val)

noncomputable def extraCharge (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (J : ℝ) :=
  ∑ i : donors A F, price (N.inverseField A F M n u) (totals A F u)
    (N.yieldField A F M n u) (feeLevel A J u) i (u i.val)*N.extraInput A F u M n i

noncomputable def donorBill (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u q M : S → ℝ) (n : ℕ) (J B D : ℝ) :=
  -N.feeTotal A F u M n (totals A F u) (feeLevel A J u) +
    B*(∑ e ∈ N.highSources A, N.inlet A F u M n (totals A F u) (feeLevel A J u) e) +
    D*N.dissipation u q + N.extraCharge A F u M n J

theorem donorCoreEq (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (J : ℝ) :
    N.donorCore A F M n J = physical (N.inverseField A F M n) (N.yieldField A F M n)
      J A (terminalSet A F) Subtype.val := by
  funext y
  have eq : totals A F y = fun k => ∑ i ∈ terminalSet A F k, y i := funext (totalsEq A F y)
  unfold donorCore
  rw [eq]
  rfl

omit [Fintype S] [DecidableEq S] in
theorem alongCoord (u v : S → ℝ) (i : S) :
    HasDerivAt (fun t : ℝ => (u+t • v) i) (v i) 0 := by
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (u i))

omit [DecidableEq S] in
theorem alongSmooth (u v : S → ℝ) (f : (S → ℝ) → ℝ) (s : SmoothNear f u) :
    HasDerivAt (fun t : ℝ => f (u+t • v)) (fderiv ℝ f u v) 0 := by
  simpa using! Entry.lineAt f u v 0 (by simpa using! s.self_of_nhds.differentiableAt (by decide))

end SpatialBarrier.Network

end


/-! ### ChartBridgeOffers (Part15) -/


section

open Filter Topology Set
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


noncomputable def diagCoeff (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (i : donors A F) (u : S → ℝ) :=
  N.rateScale A M * N.toll A (donors A F) (N.singletonRates A u) (N.rateScale A M) n i.val

noncomputable def feedCoeff (N : Network S E) (A : Finset S) (e : E) (i : S) (u : S → ℝ) :=
  N.flux (residentPart A u) e * (N.dst e i : ℝ)

noncomputable def feedMass (N : Network S E) (A : Finset S) (e : E) (u : S → ℝ) :=
  monomial (missingPart A u) (N.src e)

omit [Fintype E] [DecidableEq S] in
theorem feedSplit (N : Network S E) (A : Finset S) (e : E) (i : S) (u : S → ℝ) :
    N.flux u e * (N.dst e i : ℝ) = N.feedCoeff A e i u * N.feedMass A e u := by
  unfold feedCoeff feedMass flux
  rw [mul_right_comm _ (N.dst e i : ℝ),mul_assoc (N.k e) (monomial (residentPart A u) _),splitMass]

omit [Fintype E] in
theorem feedSize (N : Network S E) {s : ℝ} (box : DriftBox A L M s u) (su : s ≤ 1) (e : E) :
    N.feedMass A e u ∈ Ioc 0 1 := by
  constructor
  · apply monomialPos
    intro i
    by_cases b : i ∈ A <;> simp [missingPart,b,box.pos i]
  have h := missingMono (s := A) (a := N.src e) (b := fun _ => 0) box.pos
    (fun i hi => (box.point i hi).trans su) (fun _ _ => Nat.zero_le _)
  simpa [feedMass,monomial] using! h

theorem feedLate (N : Network S E) (A : Finset S) (lp : ∀ i, i ∉ A → 0 < L i) (M : S → ℝ) :
    ∀ᶠ C in atTop, ∀ e i, ∀ u ∈ shelf A L M, N.feedCoeff A e i u ∈ Icc 0 C := by
  refine eventually_all.mpr fun e => eventually_all.mpr fun i => ?_
  have a : Continuous (residentPart A) := by
    apply continuous_pi
    intro l
    by_cases b : l ∈ A <;> simp only [residentPart,b,↓reduceIte] <;> fun_prop
  have b : Continuous (N.feedCoeff A e i) := by
    unfold feedCoeff flux monomial
    fun_prop
  obtain ⟨B,w⟩ := (show IsCompact (shelf A L M) from isCompact_Icc).exists_bound_of_continuousOn
    b.continuousOn
  filter_upwards [eventually_ge_atTop B] with C bc
  intro u z
  exact ⟨mul_nonneg (N.fluxPos (residentPos A (shelfPos lp z)) _).le (Nat.cast_nonneg _),
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (w u z).trans bc)⟩

theorem diagonalLate (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (lp : ∀ i, i ∉ A → 0 < L i) (M : S → ℝ) (n : ℕ) :
    ∀ᶠ C in atTop, ∀ i, ∀ u ∈ shelf A L M, N.diagCoeff A F M n i u ≤ C := by
  refine eventually_all.mpr fun i => ?_
  have b : ContinuousOn (N.diagCoeff A F M n i) (shelf A L M) := by
    intro u z
    let D := donors A F
    have h := N.physicalRouting A D (shelfPos lp z) (fun l _ => z.2 l)
    have t := (mixedShiftSmooth (N.route A D) (N.controlledDonor A D) h.nonneg n).comp u
      (N.routingSmooth A D M).contDiffAt
    exact (continuousAt_const.mul (contDiffAt_pi.mp t i.val).continuousAt).continuousWithinAt
  obtain ⟨B,w⟩ := (show IsCompact (shelf A L M) from isCompact_Icc).exists_bound_of_continuousOn b
  filter_upwards [eventually_ge_atTop B] with C bc
  exact fun _ z => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (w _ z).trans bc)

end SpatialBarrier.Network

end


/-! ### ChartBridgeSparse (Part15) -/


section

open Filter Topology Set
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


def quietRows (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (L M : S → ℝ)
    (n : ℕ) (J : ℝ) :=
  ∀ u ∈ shelf A L M, (∀ i, 0 < u i) → ∀ j, 4*(∑ k, N.yieldField A F M n u j k) ≤ J

theorem quietLate {Y : A → F → ℕ} (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (h : N.Balanced q) (lp : ∀ i, i ∉ A → 0 < L i) (M : S → ℝ) (n : ℕ) :
    ∀ᶠ J in atTop, N.quietRows A F L M n J := by
  obtain ⟨W,b⟩ := (ratesLate c h lp M n).exists
  filter_upwards [eventually_ge_atTop (4*(∑ _ : F, W))] with J w
  intro u z p j
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => ((b u z p).2 j k).1.2) (by norm_num : (0:ℝ) ≤ 4)).trans w

structure SparseBounds (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (q L M : S → ℝ)
    (n : ℕ) (J C s : ℝ) : Prop extends N.DriftBounds A F q L M n J C s where
  jp : 1 ≤ J
  qp : ∀ i, 0 < q i
  rows : N.quietRows A F L M n J
  coef : ∀ e i, ∀ u ∈ shelf A L M, N.feedCoeff A e i u ∈ Icc 0 C
  dia : ∀ i, ∀ u ∈ shelf A L M, N.diagCoeff A F M n i u ≤ C

theorem sparseLate {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (h : N.Balanced q) (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (n : ℕ) :
    ∀ᶠ J in atTop, ∀ᶠ C in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), N.SparseBounds A F q L M n J C s := by
  filter_upwards [quietLate c h lp M n,eventually_ge_atTop (1:ℝ)] with J y jp
  filter_upwards [driftBoundsLate fam c cut h lp mp n jp,feedLate N A lp M,
    diagonalLate N A F lp M n] with C w e b
  filter_upwards [w] with s d
  exact ⟨d,jp,h.1,y,e,b⟩

theorem countPay {ι : Type*} {f : ι → ℝ} {P H : ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, f i ≤ P*H) : ∑ i ∈ s, f i ≤ s.card * P * H := by
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

variable {J C s : ℝ}

theorem SparseBounds.atom (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) (i : donors A F) {v : ℝ} (a : v ∈ Ioc (0:ℝ) 1) :
    v * reachableFees (N.inverseField A F M n u) (totals A F u) (N.yieldField A F M n u)
      (feeLevel A J u) i v ≤ Fintype.card ↥(donors A F)*J*missing A u := by
  rw [mul_assoc]
  exact reachMass a.1 a.2 box.nonempty (box.tiny.trans w.su)
    (fun _ => Finset.sum_nonneg fun _ _ => (box.pos _).le)
    (fun j k => (((w.rates u box.shelfMem box.pos).2 j k).1.1))
    (w.rows u box.shelfMem box.pos) (zero_le_one.trans w.jp) _ _

theorem SparseBounds.incoming (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) :
    ∑ e ∈ N.highSources A, N.inlet A F u M n (totals A F u) (feeLevel A J u) e ≤
      Fintype.card (N.hitAtoms A F)*(Fintype.card ↥(donors A F)*J)*missing A u := by
  rw [← hitBill]
  simpa only [Finset.card_univ] using! countPay Finset.univ (fun (o : N.hitAtoms A F) _ =>
    w.atom box o.2.val (N.feedSize box w.su o.1.val))

end SpatialBarrier.Network

end


/-! ### ChartBridgeBoundPay (Part15) -/


section

open Filter Topology Set
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


noncomputable def costMax (A : Finset S) (F : Finset (Finset A)) (J C : ℝ) :=
  (Fintype.card ↥(donors A F)*(C*(1+J)))*(C*(C+C*(2*((C+1)*C+C)))+2*((C+1)*C+C))

omit [Fintype S] in
theorem costPos (A : Finset S) (F : Finset (Finset A)) {J C : ℝ} (jp : 0 ≤ J) (cp : 0 ≤ C) :
    0 ≤ costMax A F J C := by unfold costMax; positivity

variable {J C s : ℝ}

theorem SparseBounds.edgeCap (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) (i : donors A F) :
    edgeCost (N.inverseField A F M n u) (N.yieldField A F M n u) C i ≤ costMax A F J C := by
  have cp := zero_le_one.trans w.cp
  have b := w.rates u box.shelfMem box.pos
  unfold edgeCost costMax
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have l (j) : (∑ k, N.yieldField A F M n u j k) ≤ J := by
    have z := Finset.sum_nonneg (s := Finset.univ) (fun k _ => ((b.2 j k).1.1))
    linarith only [z,w.rows u box.shelfMem box.pos j]
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => mul_le_mul ((b.1 j i).1.2) (add_le_add le_rfl (l j))
    (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ((b.2 j k).1.1))) cp

noncomputable def donorFee (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (J : ℝ) (i : donors A F) :=
  price (N.inverseField A F M n u) (totals A F u)
    (N.yieldField A F M n u) (feeLevel A J u) i (u i.val)

theorem SparseBounds.priceCap (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) (i : donors A F) :
    0 ≤ N.donorFee A F u M n J i ∧
    u i.val * N.donorFee A F u M n J i ≤ C*(Fintype.card ↥(donors A F)*J)*missing A u := by
  have r := priceRange (X := totals A F u) (T := feeLevel A J u) (w := N.yieldField A F M n u)
    (fun j i => ((w.rates u box.shelfMem box.pos).1 j i).1) i (u i.val)
  have a := w.atom box i (v := u i.val)
    ⟨box.pos _,(box.point _ (Finset.mem_filter.mp i.property).1).trans w.su⟩
  refine ⟨r.1,(mul_le_mul_of_nonneg_left r.2 (box.pos _).le).trans ?_⟩
  rw [mul_left_comm,mul_assoc C]
  exact mul_le_mul_of_nonneg_left a (zero_le_one.trans w.cp)

theorem SparseBounds.coreCap (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) :
    0 ≤ N.donorCore A F M n J u ∧ N.donorCore A F M n J u ≤
      Fintype.card ↥(donors A F)*(C*(Fintype.card ↥(donors A F)*J))*missing A u := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (box.pos _).le (w.priceCap box i).1,?_⟩
  simpa only [Finset.card_univ] using! countPay Finset.univ (fun i _ => (w.priceCap box i).2)

end SpatialBarrier.Network

end


/-! ### ChartBridgeWitness (Part15) -/


section

open Real
namespace SpatialBarrier.Correction

variable {G O : Type*} [Fintype G] [Fintype O]
    {X w : G → ℝ} {N : O → O → ℝ} {Y : O → G → ℝ} {σ v K C : ℝ}

noncomputable def excessLog (σ v x : ℝ) := max (-log (x+v)+2*log σ) 0

theorem feeWitness (sp : 0 < σ) (su : σ ≤ 1) (vp : 0 < v) (vu : v ≤ 1)
    (p : ∀ i, 0 ≤ w i) (k : 4*(∑ i, w i) ≤ K) (kp : 0 < K)
    (f : 0 < fee X w (K*(-log σ)) v) :
    ∃ i, 0 < w i ∧ fee X w (K*(-log σ)) v ≤ K*excessLog σ v (X i) := by
  let R := fee X w (K*(-log σ)) v
  by_contra! z
  have u : ∑ i, w i*(-log (X i+v)+2*log σ) ≤ R/4 := by
    apply le_trans (b := ∑ i, w i*(R/K))
    · refine Finset.sum_le_sum fun i _ => ?_
      rcases (p i).eq_or_lt with e|e
      · simp [← e]
      apply mul_le_mul_of_nonneg_left _ e.le
      exact (le_max_left _ _).trans ((le_div_iff₀' kp).mpr (z i e).le)
    rw [← Finset.sum_mul]
    have l := mul_le_mul_of_nonneg_right k (div_nonneg f.le kp.le)
    rw [mul_div_cancel₀ _ kp.ne'] at l
    unfold R
    linarith only [l]
  have e : ∑ i, w i*(-log (X i+v)+2*log σ) =
      -(∑ i, w i*log (X i+v)) + (∑ i, w i)*(2*log σ) := by
    simp only [mul_add,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_mul]
  rw [e] at u
  have a := (rampRange (score X w (K*(-log σ)) v)).2.2
  rw [max_eq_left (feeActive (.inl f.ne')).le] at a
  have t : 2*(∑ i, w i) ≤ K := by linarith only [k,kp]
  have r := mul_le_mul_of_nonneg_right t (neg_nonneg.mpr (log_nonpos sp.le su))
  unfold R fee score at u
  unfold fee score at f
  unfold score at a
  linarith only [r,u,a,f,log_nonpos vp.le vu]

theorem priceWitness (sp : 0 < σ) (su : σ ≤ 1) (vp : 0 < v) (vu : v ≤ 1)
    (p : ∀ j i, 0 ≤ Y j i) (k : ∀ j, 4*(∑ i, Y j i) ≤ K) (kp : 0 < K)
    (q : ∀ j i, N j i ∈ Set.Icc 0 C) (i : O)
    (f : 0 < price N X Y (K*(-log σ)) i v) :
    ∃ j g, 0 < N j i ∧ 0 < Y j g ∧
      price N X Y (K*(-log σ)) i v ≤
        Fintype.card O*(C*K)*excessLog σ v (X g) := by
  classical
  let t := fun j => N j i * fee X (Y j) (K*(-log σ)) v
  obtain ⟨j,_,b⟩ := Finset.exists_max_image Finset.univ t ⟨i,Finset.mem_univ _⟩
  have z : price N X Y (K*(-log σ)) i v ≤ Fintype.card O*t j := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun r h => b r h)
  have tj : 0 < t j := pos_of_mul_pos_right (f.trans_le z) (Nat.cast_nonneg _)
  have s := pos_of_mul_pos_left tj (rampRange _).1
  have a := pos_of_mul_pos_right tj (q j i).1
  obtain ⟨g,h,e⟩ := feeWitness sp su vp vu (p j) (k j) kp a
  refine ⟨j,g,s,h,z.trans ?_⟩
  rw [mul_assoc (Fintype.card O : ℝ),mul_assoc C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (q j i).2 e a.le ((q j i).1.trans (q j i).2))
    (Nat.cast_nonneg _)

end SpatialBarrier.Correction

end


/-! ### ChartBridgeReach (Part15) -/


section

open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


theorem capablePath {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (j i : donors A F) (g : F) (pos : 0 < N.inverseField A F M n u j i)
    (yp : 0 < N.yieldField A F M n u j g) : i.val ∈ N.capableRow A F g := by
  classical
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  let f := fun a => if j.val = a then (1:ℝ) else 0
  have z (a) : 0 ≤ f a := by unfold f; split <;> norm_num
  have path : ReflTransGen (N.route A (donors A F)) i.val j.val := by
    by_contra no
    have e := m.off n f z i.val (fun a r => ite_eq_right (fun t : j.val = a => no (t.symm ▸ r)))
    apply pos.ne'
    unfold inverseField donorInverse resolventRow
    unfold f at e
    rw [e,zero_div]
  have r : N.reachesGroup A F j.val g :=
    Classical.byContradiction fun off => yp.ne' ((yieldSupport c p ub n j.property g).2 off)
  obtain ⟨a,b,w⟩ := r
  exact Finset.mem_filter.mpr ⟨i.property,a,b,path.trans w⟩

variable {J C s : ℝ}

theorem SparseBounds.trigger (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) (i : donors A F) (p : 0 < N.donorFee A F u M n J i) :
    u i.val ≤ (missing A u)^4 := by
  by_contra! high
  apply p.ne'
  unfold donorFee price
  refine Finset.sum_eq_zero fun j _ => mul_eq_zero.mpr (.inr ?_)
  by_contra z
  have h := ((box.point i.val (Finset.mem_filter.mp i.property).1).trans w.su)
  have b := Correction.feeSmall (box.pos i.val) h box.nonempty (box.tiny.trans w.su)
    (fun k => show 0 ≤ totals A F u k from Finset.sum_nonneg fun _ _ => (box.pos _).le)
    (fun g => (((w.rates u box.shelfMem box.pos).2 j g).1.1))
    (w.rows u box.shelfMem box.pos j) (feeActive (.inl z))
  exact high.not_ge b.le

theorem SparseBounds.priceRow {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) (i : donors A F) (p : 0 < N.donorFee A F u M n J i) :
    ∃ g : F, i.val ∈ N.capableRow A F g ∧
      N.donorFee A F u M n J i ≤ Fintype.card ↥(donors A F)*(C*J)*
        excessLog (missing A u) (u i.val) (totals A F u g) := by
  have b := w.rates u box.shelfMem box.pos
  obtain ⟨j,g,jp,gp,f⟩ := priceWitness (X := totals A F u) box.nonempty (box.tiny.trans w.su)
    (box.pos i.val) ((box.point i.val (Finset.mem_filter.mp i.property).1).trans w.su)
    (fun j k => (b.2 j k).1.1) (w.rows u box.shelfMem box.pos)
    (zero_lt_one.trans_le w.jp) (fun j l => (b.1 j l).1) i p
  exact ⟨g,capablePath c (fun l _ => box.pos l) (fun l _ => box.upper l) n j i g jp gp,f⟩

end SpatialBarrier.Network

end


/-! ### ChartBridgeFeed (Part15) -/


section

open Filter Topology Set
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


variable {J C s : ℝ}

noncomputable def spreadCap (A : Finset S) (F : Finset (Finset A)) (J C : ℝ) :=
  C*C*(Fintype.card ↥(donors A F)*J)+C*costMax A F J C

omit [Fintype S] in
theorem spreadPos (A : Finset S) (F : Finset (Finset A)) (jp : 0 ≤ J) (cp : 0 ≤ C) :
    0 ≤ spreadCap A F J C := by
  have := costPos A F jp cp
  unfold spreadCap
  positivity

theorem SparseBounds.feed (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) (i : donors A F) (e : E) :
    N.donorFee A F u M n J i * (N.flux u e * (N.dst e i.val : ℝ)) ≤
      spreadCap A F J C * (missing A u + N.dissipation u q) := by
  have cp := zero_le_one.trans w.cp
  have jp := zero_le_one.trans w.jp
  have dp := N.entropyPositive w.qp box.pos
  have sp := box.nonempty
  rcases Nat.eq_zero_or_pos (N.dst e i.val) with z|z
  · simp only [z,Nat.cast_zero,mul_zero]
    exact mul_nonneg (spreadPos A F jp cp) (add_nonneg sp.le dp)
  obtain ⟨_,_,ap,bp,src,dst,cost,carry,tree⟩ := w.arrive u box n (feeLevel A J u) e i z
  have v := N.feedSize box w.su e
  have a := w.rates u box.shelfMem box.pos
  have t := feeSmall w.jp w.cp w.small box w.su
  have pay := priceEdge ap bp v.1 (box.pos i.val) cp src dst dp cost
    (fun _ => Finset.sum_nonneg fun _ _ => (box.pos _).le)
    (fun j k => ((a.2 j k).1.1)) i (fun j => ((a.1 j i).1.1))
    (exp_pos (-(feeLevel A J u))).le carry t.2.2 tree
  have r := incomingFee (fun j i => (a.1 j i).1) i
    (w.coef e i.val u box.shelfMem) v.1.le pay
  rw [feedSplit]
  refine r.trans ?_
  have p := mul_le_mul_of_nonneg_left (w.atom box i v) (mul_self_nonneg C)
  have l := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (w.edgeCap box i) cp) dp
  refine (add_le_add p l).trans ?_
  unfold spreadCap
  rw [add_mul,← mul_assoc (C*C)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dp) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left sp.le)
    (mul_nonneg cp (costPos A F jp cp))

theorem SparseBounds.diagonal (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) (i : donors A F) :
    N.donorFee A F u M n J i * N.diagonalLoss A F u M n i ≤
      spreadCap A F J C * (missing A u + N.dissipation u q) := by
  have cp := zero_le_one.trans w.cp
  have jp := zero_le_one.trans w.jp
  have dp := N.entropyPositive w.qp box.pos
  have sp := box.nonempty
  obtain ⟨p,a⟩ := w.priceCap box i
  change _ * (N.diagCoeff A F M n i u * u i.val) ≤ _
  rw [mul_comm,mul_assoc]
  refine (mul_le_mul (w.dia i u box.shelfMem) a (mul_nonneg (box.pos _).le p) cp).trans ?_
  unfold spreadCap
  rw [← mul_assoc C,← mul_assoc C]
  exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg cp (costPos A F jp cp)))
    (le_add_of_nonneg_right dp) sp.le (spreadPos A F jp cp)



noncomputable def extraCap (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (J C : ℝ) :=
  (Fintype.card ↥(donors A F) : ℝ) *
    (spreadCap A F J C + (N.extraSources A F).card * spreadCap A F J C)

omit [Fintype S] in
theorem extraCapPos (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (jp : 0 ≤ J) (cp : 0 ≤ C) :
    0 ≤ N.extraCap A F J C := by
  have := spreadPos A F jp cp
  unfold extraCap
  positivity

theorem SparseBounds.extraCap (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) :
    N.extraCharge A F u M n J ≤ N.extraCap A F J C * (missing A u + N.dissipation u q) := by
  have z (i : donors A F) :
      N.donorFee A F u M n J i * N.extraInput A F u M n i ≤
        (spreadCap A F J C + (N.extraSources A F).card * spreadCap A F J C) *
        (missing A u + N.dissipation u q) := by
    unfold extraInput
    rw [mul_add,Finset.mul_sum,add_mul]
    exact add_le_add (w.diagonal box i) (countPay _ fun e _ => w.feed box i e)
  have r := countPay Finset.univ (fun i _ => z i)
  rw [Finset.card_univ] at r
  exact r

noncomputable def billCap (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (J C B D : ℝ) :=
  B*(Fintype.card (N.hitAtoms A F)*(Fintype.card ↥(donors A F)*J))+D+N.extraCap A F J C

omit [Fintype S] in
theorem billCapPos (N : Network S E) (A : Finset S) (F : Finset (Finset A)) {B D : ℝ}
    (jp : 0 ≤ J) (cp : 0 ≤ C) (bp : 0 ≤ B) (dp : 0 ≤ D) :
    0 ≤ N.billCap A F J C B D := by
  have := N.extraCapPos A F jp cp
  unfold billCap
  positivity

theorem SparseBounds.bill (w : N.SparseBounds A F q L M n J C s)
    (box : DriftBox A L M s u) {B D : ℝ} (bp : 0 ≤ B) (dp : 0 ≤ D) :
    N.donorBill A F u q M n J B D ≤ N.billCap A F J C B D * (missing A u + N.dissipation u q) := by
  have p : 0 ≤ N.feeTotal A F u M n (totals A F u) (feeLevel A J u) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (box.pos _).le (rampRange _).1
  have a := w.incoming box
  have z := w.extraCap box
  have jp := zero_le_one.trans w.jp
  unfold donorBill billCap
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left box.nonempty.le) dp)) z
  refine (add_le_of_nonpos_left (neg_nonpos.mpr p)).trans
    ((mul_le_mul_of_nonneg_left a bp).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (N.entropyPositive w.qp box.pos))
    (by positivity)

end SpatialBarrier.Network

end


/-! ### ChartBridgeCredit (Part15) -/


section

open Filter Topology Set Equiv
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


variable {J C s : ℝ}

omit [Fintype S] [Fintype E] in
theorem donorOfColumn {g : F} (i : N.capableRow A F g) : i.val ∈ donors A F := by
  classical
  exact (Finset.mem_filter.mp i.property).1

noncomputable def rowCredit (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (u : S → ℝ) (g : F) (i : N.capableRow A F g) :=
  if u i.val ≤ (missing A u)^4 then
    excessLog (missing A u) (u i.val) (totals A F u g) *
      N.extraInput A F u M n ⟨i.val,donorOfColumn i⟩
  else 0

theorem extraPos (N : Network S E) {F : Finset (Finset A)}
    (up : ∀ i, 0 < u i) (ub : u ≤ M) (n : ℕ) (i : donors A F) :
    0 ≤ N.extraInput A F u M n i := by
  classical
  have h := N.physicalRouting A (donors A F) (fun i _ => up i) (fun i _ => ub i)
  refine add_nonneg ?_ (Finset.sum_nonneg fun e _ =>
    mul_nonneg (N.fluxPos up e).le (Nat.cast_nonneg _))
  refine mul_nonneg (mul_nonneg (zero_lt_one.trans h.large).le ?_) (up _).le
  unfold toll mixedShift
  split
  · exact shiftNonneg (blockPartNonneg _ h.nonneg) n _
  exact le_rfl

theorem rowCreditPos (N : Network S E) (up : ∀ i, 0 < u i) (ub : u ≤ M) (n : ℕ) (g : F)
    (i : N.capableRow A F g) : 0 ≤ N.rowCredit A F M n u g i := by
  unfold rowCredit
  split
  · exact mul_nonneg (le_max_right _ _) (N.extraPos up ub n _)
  exact le_rfl

noncomputable def allCredit (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (u : S → ℝ) (g : F) :=
  ∑ i : N.capableRow A F g, N.rowCredit A F M n u g i

noncomputable def creditFactor (A : Finset S) (F : Finset (Finset A)) (C J : ℝ) :=
  (Fintype.card ↥(donors A F) : ℝ)*(Fintype.card ↥(donors A F)*(C*J))

theorem SparseBounds.credit {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (w : N.SparseBounds A F q L M n J C s) (box : DriftBox A L M s u) :
    N.extraCharge A F u M n J ≤ creditFactor A F C J * ∑ g : F, N.allCredit A F M n u g := by
  let b := Fintype.card ↥(donors A F)*(C*J)
  have bp : 0 ≤ b := by
    have cp := zero_le_one.trans w.cp
    have := zero_le_one.trans w.jp
    unfold b
    positivity
  have p (g : F) : 0 ≤ N.allCredit A F M n u g :=
    Finset.sum_nonneg fun i _ => N.rowCreditPos box.pos box.upper n g i
  unfold extraCharge creditFactor
  rw [mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have ep := N.extraPos box.pos box.upper n i
  change N.donorFee A F u M n J i * _ ≤ b * _
  rcases (w.priceCap box i).1.eq_or_lt with z|z
  · rw [← z,zero_mul]
    exact mul_nonneg bp (Finset.sum_nonneg fun g _ => p g)
  obtain ⟨g,h,t⟩ := w.priceRow c box i z
  have l := w.trigger box i z
  have a := Finset.single_le_sum (f := N.rowCredit A F M n u g)
    (fun j _ => N.rowCreditPos box.pos box.upper n g j) (Finset.mem_univ (⟨i.val,h⟩ : N.capableRow A F g))
  have y := a.trans (Finset.single_le_sum (f := N.allCredit A F M n u)
    (fun j _ => p j) (Finset.mem_univ g))
  rw [rowCredit,ite_eq_left l] at y
  apply (mul_le_mul_of_nonneg_right t ep).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left y bp

end SpatialBarrier.Network

end


/-! ### SlotAllocation (Part15) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val) (p : (D.raw l u).Positive)
    {L X H M B Z C J V U T κ η : ℝ} {R : ℕ}


noncomputable def extraSlot :=
  outerWeight δ ((D.raw l u).mean D.T G I) *
    ∑ i, (D.raw l u).p i * ∑ j : N.capableRow A F (e k),
      ((D.raw l u).atPoint D.T p i).donorBase G I ⟨k,j⟩ (D.raw l u).total *
        N.extraInput A F (u k) D.cap D.level ⟨j.val,donorOfColumn j⟩

theorem slotAllocation {q : S → ℝ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (D₀ : Finset ↥(N.highClasses A))
    (free : ∀ C ∈ D₀, ∀ x, N.linked A (highRoot C) x → 2 ≤ ∑ k ∈ A, x k →
      ∀ j, 0 < x j → ¬ N.Marked A j)
    (up : ∀ i, 0 < u k i) (ub : ∀ i, i ∉ A → u k i ≤ D.cap i)
    (pick : N.Picks A (e k).val (D.pick (e k)))
    (prob : 0 < D.prob k (u k) (l k)) (dp : 0 < δ)
    (line : D.PaidLine u 0 δ G I X κ R k l) :
    D.slotDrift u G I δ k l p (N.signedPart A D₀ (u k)) +
      D.slotDrift u G I δ k l p (N.remainingField A F D₀ (u k) D.cap D.level) +
      D.extraSlot u G I δ k l p ≤ D.slotField u G I δ k l p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,mem,v⟩ := line
  obtain ⟨f,d,t⟩ := sliceDiff (v _ (mem (l k))).self_of_nhds
  have sp : 0 ≤ D.slopeAt u G I 0 δ k l := by
    rw [slopeAt,((outerDerivative dp f).comp _ d.hasDerivAt).deriv,neg_mul,neg_neg]
    exact mul_nonneg (outerBounds dp f).1.le t.le
  have s := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (h.signedTerminal fam cut D₀ free up ub D.level pick (l k)) prob.le) sp
  have a (j : N.capableRow A F (e k)) := h.signedDonor fam cut D₀ free up ub D.level
    ⟨j.val,donorOfColumn j⟩
  dsimp only at a
  simp only [slotFieldEq,bareTerm,slotDrift,extraSlot,a,mul_add,Finset.sum_add_distrib]
  rw [add_div,mul_add] at s
  linarith only [s]

end SpatialBarrier.Network.Selection

end


/-! ### EntryOuter (Part17) -/


section

open Real Set Filter Topology SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    {D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {u : Fin n → S → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {M q : S → ℝ} {U : Set (S → ℝ)} {L X H Z ρ W B κ s δ : ℝ} {R : ℕ}
    (d : D.PlateauData U q M κ s G I L X H ρ W B R δ u)

theorem PlateauData.payment (g : ValidPrice G L X H Z) (hp : 0 ≤ H)
    (kp : ∀ i j, 0 < (D.T i).K j)
    (dp : 0 < δ) (bound : M ≤ D.cap) (l : ∀ j, ↥(e j).val) :
    0 ≤ D.commonCost u 0 δ G I l ∧
    0 ≤ ∑ k, D.slotReserve u G I δ k l (d.act l).pos ∧
    0 ≤ ∑ k, D.extraSlot u G I δ k l (d.act l).pos := by
  have wp := (outerBounds dp (d.act l).value).1.le
  have tu : (D.raw l u).total ≤ 1 := by linarith only [(d.act l).small]
  refine ⟨Finset.sum_nonneg (fun k _ => (d.lines k l).2.2.1),
    Finset.sum_nonneg (fun k _ => ?_),Finset.sum_nonneg (fun k _ => ?_)⟩
  · exact mul_nonneg wp (Finset.sum_nonneg fun i _ => mul_nonneg ((d.profile l).prob i)
      (Finset.sum_nonneg fun j _ => mul_nonneg ((d.act l).pos.wp i ⟨k,j⟩).le
        (((D.raw l u).atPoint D.T (d.act l).pos i).reserveNonnegative g (d.act l).tp tu I _)))
  refine mul_nonneg wp (Finset.sum_nonneg fun i _ => mul_nonneg ((d.profile l).prob i)
    (Finset.sum_nonneg fun j _ => mul_nonneg ?_
      (N.extraPos (d.box k).pos ((d.box k).upper.trans bound) D.level _)))
  rw [← (d.act l).donBase g]
  exact (((d.act l).ownRates g hp kp (d.profile l).cov (d.threshold l) i k).2.2 _).1

noncomputable def tailFactor (n : ℕ) (W Y : ℝ) := (n*W+1)*Y

theorem tailFactorPos {Y : ℝ} (wp : 1 ≤ W) (yp : 0 ≤ Y) (n : ℕ) :
    0 ≤ tailFactor n W Y := by
  unfold tailFactor
  have := zero_le_one.trans wp
  positivity

include d in
theorem PlateauData.outerData (reg : D.Regular U) {Y J : ℝ} (wp : 1 ≤ W)
    (yp : 0 ≤ Y) (jp : 0 ≤ J) (out : ∀ i, missing A (u i) ≤ Y*J) :
    (∀ i, missing A (u i) ≤ tailFactor n W Y*J) ∧
    (∀ l, (D.raw l u).total ≤ tailFactor n W Y*J) ∧
    (∀ l, ∑ k ∈ I, (D.raw l u).x k ≤ tailFactor n W Y*J) ∧
    ∀ k (j : N.capableRow A F (e k)), u k j.val ≤ tailFactor n W Y*J := by
  have p := zero_le_one.trans wp
  have w : Y*J ≤ tailFactor n W Y*J := by
    unfold tailFactor
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))
  have small (k) (j : S) (hj : j ∈ A) : u k j ≤ Y*J :=
    (Finset.single_le_sum (fun i _ => ((d.box k).pos i).le) hj).trans (out k)
  have hu : u ∈ region n U := interior_subset d.mem
  have total (l) : (D.raw l u).total ≤ tailFactor n W Y*J := by
    have ub (i) : (D.raw l u).x i ≤ W*(Y*J) := by
      change u i (l i).val.val / D.prob i (u i) (l i) ≤ _
      rw [div_le_iff₀ (reg.share i _ (hu i) _).1,mul_right_comm]
      exact (small i _ (l i).val.property).trans (le_mul_of_one_le_left (by positivity)
        (d.floor i _))
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => ub i).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold tailFactor
    linarith only [mul_nonneg yp jp]
  exact ⟨fun i => (out i).trans w,total,fun l =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun j _ _ => ((d.act l).pos.xp j).le)).trans (total l),
    fun k j => (small k j.val (Finset.mem_filter.mp (donorOfColumn j)).1).trans w⟩

end SpatialBarrier.Network.Selection

end

