module

public import SpatialRelaxation.SelectorPlan
public import SpatialRelaxation.SelectorLabels
public import SpatialRelaxation.SelectorEnvelope

/-! Constant profiles at the endpoint of the physical tube. Adapted from
Spatial.Part17 of spatial-global-attractor (Apache-2.0). The strict upper
coordinate bounds concern only the individual endpoint under consideration. -/

@[expose] public section

/-! ### ChartBridgeExtend -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable [Fintype β] [∀ a, Fintype (ι a)] {U : Set (S → ℝ)} {s : ℝ} {D}

theorem Regular.screenNear (r : D.Regular U) (l : ∀ j, (e j).val)
    {z : S → ℝ} (zp : 0 ≤ z) (sm : missing A z < s) (hu : ∀ᶠ y in 𝓝[Ici 0] z, y ∈ U) :
    D.screen U s l (fun _ => z) = D.raw l (fun _ => z) ∧
    Profile.ContinuousFields (D.screen U s l) (Ici 0) (fun _ => z) ∧
    (∀ᶠ w in 𝓝[Ici 0] (fun _ : Fin n => z), Profile.ClosedInputs D.T (D.screen U s l w)) ∧
    ContinuousWithinAt (fun w => (D.screen U s l w).χ) (Ici 0) (fun _ => z) := by
  let v : Fin n → S → ℝ := fun _ => z
  have hv : v ∈ Ici (0 : Fin n → S → ℝ) := fun _ => zp
  have t := selectionDomainNear (n := n) sm hu
  have a : v ∈ selectionDomain A U s := mem_of_mem_nhdsWithin hv t
  have eq : D.screen U s l =ᶠ[𝓝[Ici 0] v] D.raw l := t.mono fun _ y => D.screenOn l y
  have x := r.continuous l (fun j => (a j).1) (Ici 0)
  refine ⟨D.screenOn l a,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact x.1.sel.congr_of_eventuallyEq_of_mem (eq.fun_comp Profile.x) hv
  · exact fun i => (x.1.donor i).congr_of_eventuallyEq_of_mem (eq.fun_comp (fun u => u.b i)) hv
  · exact fun i => (x.1.weight i).congr_of_eventuallyEq_of_mem (eq.fun_comp (fun u => u.w i)) hv
  · exact fun i => (x.1.prob i).congr_of_eventuallyEq_of_mem (eq.fun_comp (fun u => u.p i)) hv
  · filter_upwards [t,eq] with w b e
    rw [e]
    exact r.closed l (fun j => (b j).1) (fun j => (b j).2.1)
  exact x.2.congr_of_eventuallyEq_of_mem (eq.fun_comp Profile.χ) hv


open MeasureTheory

omit [∀ a, Fintype (ι a)] in
theorem Regular.mass [MeasurableSpace (∀ j, ↥(e j).val)]
    [MeasurableSingletonClass (∀ j, ↥(e j).val)] {X : Type*} [MeasurableSpace X]
    {ν : Measure X} (r : D.Regular U) {z : S → ℝ} (h : z ∈ U) (a : D.cut z = 1)
    (l : X → ∀ j, (e j).val) (law : MeasurePreserving l ν Measure.count) :
    (∫ y, (D.raw (l y) (fun _ => z)).χ ∂ν) = 1 := by
  let g := fun b : (∀ j, ↥(e j).val) => ∏ j, D.prob j z (b j)
  have m : Measurable g := measurable_of_countable g
  have w (y) : (D.raw (l y) (fun _ => z)).χ = g (l y) := by simp only [raw,a,one_mul,g]
  simp_rw [w]
  rw [← integral_map law.measurable.aemeasurable m.aestronglyMeasurable,law.map_eq,integral_count]
  unfold g
  rw [← Fintype.prod_sum (fun j => D.prob j z)]
  exact Finset.prod_eq_one fun j _ => r.stationary j z h

end SpatialBarrier.Network.Selection

end

/-! ### ChartBridgeBox -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] [DecidableEq S]
    {A : Finset S} {q z L M : S → ℝ} {ε : ℝ}

theorem rayBox (hq : ∀ i, 0 < q i) (p : ∀ i, 0 ≤ z i)
    (lo : ∀ i, i ∉ A → L i ≤ z i) (up : ∀ i, z i < M i)
    (sm : ∀ i ∈ A, z i < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      let u := z + t • q
      u ∈ Icc (fun i => if i ∈ A then 0 else L i) M ∧
      (∀ i, 0 < u i) ∧ (∀ i, i ∉ A → L i ≤ u i) ∧ (∀ i ∈ A, u i ≤ ε) := by
  have bound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, (z+t • q) i ≤ M i := by
    apply eventually_all.mpr
    intro i
    have y : Continuous (fun t : ℝ => (z+t • q) i) := by fun_prop
    have h : Tendsto (fun t : ℝ => (z+t • q) i) (𝓝[>] 0) (𝓝 (z i)) := by
      simpa using! (y.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    exact (h.eventually (gt_mem_nhds (up i))).mono fun _ m => le_of_lt m
  have e := rayInputs (F := ∅) (X := fun _ => 0) hq p lo (fun i _ => up i) sm
    (fun _ => le_rfl) (fun k => False.elim (Finset.notMem_empty _ k.property))
  filter_upwards [bound,e] with t b v
  refine ⟨⟨?_,b⟩,v.1,v.2.1,v.2.2.2.1⟩
  intro i
  by_cases u : i ∈ A
  · simpa only [ite_eq_left u] using! (v.1 i).le
  simpa only [ite_eq_right u] using! v.2.1 i u

end SpatialBarrier.Network

end

/-! ### ChartBridgeMember -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {q L M : S → ℝ}

theorem Balanced.edgeMember (h : N.Balanced q) (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (lp : ∀ a, a ∉ A → 0 < L a) (mp : ∀ a, a ∉ A → 0 < M a) (r i : B) :
    ∃ ε > (0:ℝ), ∀ z : S → ℝ, (∀ a, 0 ≤ z a) → N.EdgeEqual z q →
      (∀ a, a ∉ A → L a ≤ z a) → (∀ a, z a < M a) → (∀ a ∈ A, z a < ε) →
      z i.val.val / N.groupWeight A B p r z i = groupTotal A B z := by
  let U := Icc (fun a => if a ∈ A then 0 else L a) M
  have pu : ∀ v ∈ U, ∀ a, a ∉ A → 0 < v a := by
    intro v b a m
    exact (lp a m).trans_le (by simpa only [ite_eq_right m] using! b.1 a)
  obtain ⟨ε,C,ep,_,u⟩ := h.physicalRoot pick g lp mp U isCompact_Icc pu r i
  refine ⟨ε,ep,?_⟩
  intro z zp eq lo up sm
  have t : Tendsto (fun t : ℝ => z+t • q) (𝓝[>] 0) (𝓝 z) := by
    have a : Continuous (fun t : ℝ => z+t • q) := by fun_prop
    simpa using! (a.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have w := pick.weight g (fun a m => (lp a m).trans_le (lo a m)) r
  have f := (tendsto_pi_nhds.mp t i.val.val).div
    (tendsto_pi_nhds.mp (w.2.2.2.continuousAt.tendsto.comp t) i) (w.1 i).ne'
  have a : Continuous (groupTotal A B) := by unfold groupTotal; fun_prop
  have b : |√(z i.val.val / N.groupWeight A B p r z i) - √(groupTotal A B z)| ≤ C * √0 := by
    refine le_of_tendsto_of_tendsto ((f.sqrt.sub (a.continuousAt.tendsto.comp t).sqrt).abs)
      ((eq.rayDissipation zp h.1).sqrt.const_mul C) ?_
    filter_upwards [rayBox h.1 zp lo up sm] with d y
    exact u _ y.1 y.2.1 y.2.2.1 y.1.2 y.2.2.2
  rw [sqrt_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at b
  exact (sqrt_inj (div_nonneg (zp _) (w.1 i).le)
    (Finset.sum_nonneg fun _ _ => zp _)).mp b

end SpatialBarrier.Network

end

/-! ### ChartBridgeTerminal -/

section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E} {A D : Finset S}
    {F : Finset (Finset A)} {q z : S → ℝ}

theorem EdgeEqual.routePositive (e : N.EdgeEqual z q) (hq : ∀ a, 0 < q a)
    (p : ∀ a, 0 ≤ z a) (r : ∀ a, a ∉ A → 0 < z a)
    {i j : S} (pos : 0 < z i) (path : ReflTransGen (N.route A D) i j) : 0 < z j := by
  classical
  let Z := Finset.univ.filter fun l => z l = 0
  have zz (l) : l ∈ Z ↔ z l = 0 := by simp [Z]
  induction path with
  | refl => exact pos
  | @tail a b _ step ih =>
    rcases step with h|⟨_,k,src,dst⟩
    · exact h ▸ ih
    refine (p b).lt_of_ne fun h => ?_
    have t : touches Z (N.dst k) := by
      refine ⟨b,(zz b).mpr h.symm,?_⟩
      intro q
      simp [projection,q] at dst
    have u := (zeroActivity _ _ hq Z zz _).mpr t
    rw [← e k] at u
    obtain ⟨l,m,w⟩ := (zeroActivity _ _ hq Z zz _).mp u
    have z0 := (zz l).mp m
    have lA : l ∈ A := Classical.byContradiction fun o => (r l o).ne' z0
    by_cases y : l = a
    · exact ih.ne' (y ▸ z0)
    exact w (by simpa [projection,lA,unitCount,y] using! congrFun src l)

theorem EdgeEqual.positiveGroup {Y : A → F → ℕ}
    (e : N.EdgeEqual z q) (hq : ∀ a, 0 < q a)
    (p : ∀ a, 0 ≤ z a) (r : ∀ a, a ∉ A → 0 < z a)
    (cut : ∀ l, touches A (N.src l) ↔ touches A (N.dst l))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (m : 0 < missing A z) :
    ∃ k : F, 0 < groupTotal A k.val z := by
  have ex : ∃ i ∈ A, 0 < z i := by
    by_contra! h
    exact m.not_ge (Finset.sum_nonpos h)
  obtain ⟨i,hi,v⟩ := ex
  obtain ⟨k,j,hj,path⟩ := completionTerminal cut (c ⟨i,hi⟩)
  have a := e.routePositive hq p r v path
  exact ⟨k,a.trans_le (Finset.single_le_sum (f := fun l : k.val => z l.val.val)
    (fun l _ => p l.val.val) (Finset.mem_univ ⟨j,hj⟩))⟩

end SpatialBarrier.Network

end

/-! ### ChartBridgeMass -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {z : S → ℝ}

theorem terminalMass (fam : terminalFamily (departureSupport (N.departure A)) F)
    (p : ∀ i, 0 ≤ z i) : (∑ k : F, groupTotal A k.val z) ≤ missing A z := by
  classical
  let X := Σ k : F, ↥k.val
  let j : X → S := fun x => x.2.val.val
  have inj : Function.Injective j := by
    rintro ⟨a,i⟩ ⟨b,l⟩ h
    have t : i.val = l.val := Subtype.ext h
    have e : a = b := by
      apply Subtype.ext
      by_contra no
      exact fam.2 _ a.property _ b.property no i.val i.property (t.symm ▸ l.property)
    subst b
    rw [show i = l from Subtype.ext t]
  have sub : Finset.univ.image j ⊆ A := by
    intro a m
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m
    exact x.2.val.property
  have u := Finset.sum_le_sum_of_subset_of_nonneg (f := z) sub (fun i _ _ => p i)
  rw [Finset.sum_image inj.injOn] at u
  change (∑ x : (Σ k : F, ↥k.val), z x.2.val.val) ≤ _ at u
  rw [Fintype.sum_sigma] at u
  exact u

end SpatialBarrier.Network

end

/-! ### ChartBridgeWeights -/

section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ}

theorem Balanced.edgeTotals {Y : A → F → ℕ}
    (h : N.Balanced q) (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (p : ∀ k : F, E → k.val) (pk : ∀ k : F, N.Picks A k.val (p k))
    (r : ∀ k : F, k.val) :
    ∃ ε > (0:ℝ), ∀ z : S → ℝ, (∀ i, 0 ≤ z i) → N.EdgeEqual z q →
      (∀ i, i ∉ A → L i ≤ z i) → (∀ i, z i < M i) → missing A z ≤ ε →
      (∀ k : F, ∀ i : k.val, z i.val.val / N.groupWeight A k.val (p k) (r k) z i =
        groupTotal A k.val z) ∧
      (∑ k : F, groupTotal A k.val z) ≤ missing A z ∧
      (missing A z = 0 → (∑ k : F, groupTotal A k.val z) = 0) ∧
      (0 < missing A z → 0 < ∑ k : F, groupTotal A k.val z) := by
  classical
  choose e ep u using fun i : Σ k : F, ↥k.val =>
    h.edgeMember (pk i.1) (fam.1 _ i.1.property) lp mp (r i.1) i.2
  obtain ⟨ε,d,b⟩ := Frame.commonSmall e ep
  refine ⟨ε,d,?_⟩
  intro z zp eq lo up sm
  have m := terminalMass fam zp
  have a (k : F) : 0 ≤ groupTotal A k.val z := Finset.sum_nonneg fun i _ => zp i.val.val
  refine ⟨fun k i => u ⟨k,i⟩ z zp eq lo up ?_,m,
    fun x => le_antisymm (m.trans_eq x) (Finset.sum_nonneg fun k _ => a k),?_⟩
  · intro j t
    exact ((Finset.single_le_sum (fun l _ => zp l) t).trans sm).trans_lt (b ⟨k,i⟩)
  intro g
  obtain ⟨k,y⟩ := eq.positiveGroup h.1 zp (fun l t => (lp l t).trans_le (lo l t)) cut c g
  exact y.trans_le (Finset.single_le_sum (fun l _ => a l) (Finset.mem_univ k))

end SpatialBarrier.Network

end

/-! ### ChartBridgeDiagonal -/

section

open Filter MeasureTheory
namespace SpatialBarrier.Network
open SpatialBarrier.Frame

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [MeasurableSpace X]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {ν : Measure X}
    {n : ℕ} {Q : Type*} [Fintype Q] {ι : Q → Type*} [∀ i, Fintype (ι i)]

theorem Balanced.diagonalMean {Y : A → F → ℕ}
    (h : N.Balanced q) (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (p : ∀ k : F, E → k.val) (pk : ∀ k : F, N.Picks A k.val (p k))
    (r : ∀ k : F, k.val) (slot : Fin n ≃ ↥F)
    (T : ∀ a, ScaleData n (ι a)) (f : (Fin n → ℝ) → ℝ) (U : Finset (Fin n))
    {η : ℝ} (hp : 0 < η) :
    ∃ ε > (0:ℝ), ∀ z : S → ℝ, (∀ i, 0 ≤ z i) → N.EdgeEqual z q →
      (∀ i, i ∉ A → L i ≤ z i) → (∀ i, z i < M i) → missing A z < ε →
      ∀ (P : X → Profile n ι) (b w : ∀ a, ι a → ℝ) (m : Q → ℝ),
      (∀ᵐ y ∂ν, (P y).b = b ∧ (P y).w = w ∧ (P y).p = m ∧
        ∀ j, ∃ i : (slot j).val, (P y).x j =
          z i.val.val / N.groupWeight A (slot j).val (p (slot j)) (r (slot j)) z i) →
      ∃ d : ℝ, ∀ᵐ y ∂ν, (P y).mean T f U = d ∧ (P y).total < η ∧
        (missing A z = 0 → (P y).total = 0) ∧
        (0 < missing A z → 0 < (P y).total) := by
  obtain ⟨ε,ep,u⟩ := h.edgeTotals cut fam c lp mp p pk r
  refine ⟨min ε η,lt_min ep hp,?_⟩
  intro z zp eq lo up sm P b w m fields
  obtain ⟨e,a,d,t⟩ := u z zp eq lo up (sm.le.trans (min_le_left _ _))
  let H : Profile n ι :=
    ⟨fun j => groupTotal A (slot j).val z,b,w,m,0⟩
  refine ⟨H.mean T f U,?_⟩
  filter_upwards [fields] with y v
  obtain ⟨bp,wp,mp',s⟩ := v
  have x : (P y).x = H.x := by
    funext j
    obtain ⟨i,l⟩ := s j
    exact l.trans (e _ i)
  have size : (P y).total = ∑ k : F, groupTotal A k.val z := by
    unfold Profile.total
    rw [x]
    exact Equiv.sum_comp slot (fun k => groupTotal A k.val z)
  refine ⟨?_,size.trans_lt (a.trans_lt (sm.trans_le (min_le_right _ _))),
    fun h₀ => size.trans (d h₀),fun h₀ => (t h₀).trans_eq size.symm⟩
  simp only [Profile.mean,Profile.amount,Profile.total,x,bp,wp,mp',H]

end SpatialBarrier.Network

end

/-! ### ChartBridgeActual -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

open MeasureTheory
variable [Fintype β] [∀ a, Fintype (ι a)] {D}
    {U : Set (S → ℝ)} {q L : S → ℝ} {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem Regular.diagonal [MeasurableSpace (∀ j, ↥(e j).val)]
    [MeasurableSingletonClass (∀ j, ↥(e j).val)]
    {Y : A → F → ℕ} (r : D.Regular U)
    (h : N.Balanced q) (cut : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k))
    (l : X → ∀ j, (e j).val) (law : MeasurePreserving l ν Measure.count)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) {η : ℝ} (hp : 0 < η) :
    ∃ ε > (0:ℝ), ∀ (z : S → ℝ) (s : ℝ), (∀ i, 0 ≤ z i) → N.EdgeEqual z q →
      (∀ i, i ∉ A → L i ≤ z i) → (∀ i, z i < D.cap i) → missing A z < ε →
      missing A z < s → (∀ᶠ x in 𝓝[Ici 0] z, x ∈ U) → D.cut z = 1 →
      let v : Fin n → S → ℝ := fun _ => z
      let P := fun y => D.screen U s (l y)
      (∫ y, (P y v).χ ∂ν) = 1 ∧
      ∃ d : ℝ, ∀ᵐ y ∂ν, (P y v).mean D.T G I = d ∧ (P y v).total < η ∧
        (missing A z = 0 → (P y v).total = 0) ∧
        (0 < missing A z → 0 < (P y v).total) ∧
        Profile.ContinuousFields (P y) (Ici 0) v ∧
        (∀ᶠ w in 𝓝[Ici 0] v, Profile.ClosedInputs D.T (P y w)) ∧
        ContinuousWithinAt (fun w => (P y w).χ) (Ici 0) v := by
  obtain ⟨ε,ep,b⟩ := h.diagonalMean (ν := ν) cut fam c lp mp
    D.pick pk D.root e D.T G I hp
  refine ⟨ε,ep,?_⟩
  intro z s p eq lo up sm t u one v P
  have zp : 0 ≤ z := p
  have raw (y) := r.screenNear (l y) zp t u
  have m : z ∈ U := mem_of_mem_nhdsWithin (show z ∈ Ici (0 : S → ℝ) from zp) u
  refine ⟨(integral_congr_ae (Eventually.of_forall fun y => congrArg Profile.χ
    (raw y).1)).trans (r.mass m one l law),?_⟩
  obtain ⟨x,w,a,data⟩ := D.diagonalFields z
  obtain ⟨d,val⟩ := b z p eq lo up sm (fun y => D.raw (l y) v) x w a
    (Eventually.of_forall fun y =>
      ⟨(data (l y)).1,(data (l y)).2.1,(data (l y)).2.2,fun j => ⟨l y j,rfl⟩⟩)
  refine ⟨d,?_⟩
  filter_upwards [val] with y t
  have r₀ : P y v = D.raw (l y) v := (raw y).1
  rw [r₀]
  exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,(raw y).2⟩

end SpatialBarrier.Network.Selection

end
