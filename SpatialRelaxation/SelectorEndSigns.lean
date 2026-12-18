module

public import SpatialRelaxation.SelectorScreen
public import SpatialRelaxation.MeanTube

/-! Diagonal endpoint evaluation within the physical tube. The strict
cap bound is only used at the limiting constant profile. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open SpatialRDAttractor.Entry (SpatialFlow meanCeiling
  capValue_zero capValue_pos capValue_continuousOn)
open SpatialBarrier.Frame

namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : SpatialRDAttractor.Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [∀ a, Fintype (ι a)]
    {D : Selection N.selector A F e ι} {M q : S → ℝ} {κ s B : ℝ}

private theorem raw_zero_mean {v : Fin n → S → ℝ} (l : ∀ j, (e j).val)
    (G : (Fin n → ℝ) → ℝ) (gz : G 0 = 0) (I : Finset (Fin n))
    (c : Profile.ClosedInputs D.T (D.raw l v)) (z : (D.raw l v).total = 0) :
    (D.raw l v).mean D.T G I = 0 := by
  have x : (D.raw l v).x = 0 := funext fun i => le_antisymm
    ((Finset.single_le_sum (fun j _ => c.xp j) (Finset.mem_univ i)).trans z.le) (c.xp i)
  apply Finset.sum_eq_zero
  intro a _
  apply mul_eq_zero_of_right
  change (D.T a).chartValue G I ((D.raw l v).x,(D.raw l v).b a,(D.raw l v).w a) = 0
  rw [x]
  exact (D.T a).chartZero gz I _ _ (c.bp a)

set_option maxHeartbeats 850000 in
/-- A single small tube suffices for all caps. At every edge-balanced
endpoint the correction vanishes, and the weighted cap detects exactly
whether the face mass is positive. -/
theorem Regular.endSignsTube {Y : A → F → ℕ} (reg : D.Regular (residentBox A M κ))
    (cut : PhysicalCut A M κ s D.cut) (h : N.Balanced q)
    (cutEdges : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (fam : terminalFamily (departureSupport (N.selector.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.selector.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.selector.Picks A k.val (D.pick k))
    (cap : D.cap = fun i => M i + 2) (high : ∀ i, B < M i)
    (kp : 0 < κ) (sp : 0 < s) (G : (Fin n → ℝ) → ℝ) (gz : G 0 = 0)
    (I : Finset (Fin n)) (J : ℝ) (jp : 1 ≤ J)
    (env : ∀ l, ContinuousOn (fun u => (D.raw l u).mean D.T G I)
        (selectionDomain A (residentBox A M κ) s) ∧
      ∀ u ∈ selectionDomain A (residentBox A M κ) s, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I)) :
    ∃ t > (0:ℝ), ∀ z, SpatialFlow.MeanTube B A (2*κ) t z → N.EdgeEqual z q →
      N.selector.localDonor A F D.cap D.level J D.cut z = 0 ∧
      ∀ δ > (0:ℝ), δ ≤ 1 →
      let V := fun v => ∑ l, (D.raw l v).χ * SpatialRDAttractor.Entry.capValue δ ((D.raw l v).mean D.T G I)
      (missing A z = 0 → V (fun _ => z) = 0) ∧
      (0 < missing A z → 0 < V (fun _ => z)) ∧
      ContinuousWithinAt V (Ici 0) (fun _ => z) := by
  classical
  by_cases bp : ∀ _i : S, 0 ≤ B
  case neg =>
    exact ⟨1,one_pos,fun _ box => (bp fun i => (box.1 i).1.trans (box.1 i).2).elim⟩
  let L := fun _ : S => κ
  have lp : ∀ i ∉ A, 0 < L i := fun _ _ => kp
  have mp : ∀ i ∉ A, 0 < D.cap i := by
    intro i _
    rw [cap]
    exact (zero_lt_two.trans_le (le_add_of_nonneg_left
      ((bp i).trans (high i).le)))
  let Label := ∀ j, ↥(e j).val
  let : MeasurableSpace Label := ⊤
  let : MeasurableSingletonClass Label := ⟨fun _ => trivial⟩
  obtain ⟨ε,ep,diag⟩ := reg.diagonal h cutEdges fam c lp mp pk (id : Label → Label)
    (MeasurePreserving.id Measure.count) G I zero_lt_one
  obtain ⟨η,hη,fee⟩ := edgeCorrectionZero (J := ↥(donors A F)) fam c h.1 lp mp
  refine ⟨min ε (min η (s/2)),by positivity,?_⟩
  intro z box eq
  have p (i) := (box.1 i).1
  have ub (i) := (box.1 i).2.trans_lt (high i)
  have up (i) : z i < D.cap i := by rw [cap]; exact (ub i).trans (lt_add_of_pos_right _ zero_lt_two)
  have lo (i) (hi : i ∉ A) : L i ≤ z i :=
    (show κ ≤ 2*κ by linarith).trans (box.2.1 i hi)
  obtain ⟨sm,small⟩ := lt_min_iff.mp box.2.2
  obtain ⟨low,half⟩ := lt_min_iff.mp small
  refine ⟨fee z D.level J D.cut _ _ (terminalSet A F) Subtype.val p eq lo (fun i _ => up i)
    low.le jp (fun i => i.property) (fun _ a ha => Finset.mem_image_of_mem _ ha)
    (fun _ _ => rfl) (fun _ => rfl),?_⟩
  intro δ hd _ V
  let v : Fin n → S → ℝ := fun _ => z
  have nn : 0 ≤ v := fun _ => p
  have one := cut.one z p half.le lo (fun i => (ub i).le)
  have near : ∀ᶠ x in 𝓝[Ici 0] z, x ∈ residentBox A M κ :=
    (residentNear kp p ub lo).filter_mono nhdsWithin_le_nhds
  have ms := half.trans (half_lt_self sp)
  have dom := selectionDomainNear (n := n) ms near
  have mem : v ∈ selectionDomain A (residentBox A M κ) s :=
    mem_of_mem_nhdsWithin (show v ∈ Ici 0 from nn) dom
  obtain ⟨_,d,hdg⟩ := diag z s p eq lo up sm ms near one
  have data (l : Label) : (D.raw l v).mean D.T G I = d ∧
      (missing A z = 0 → (D.raw l v).total = 0) ∧
      (0 < missing A z → 0 < (D.raw l v).total) := by
    have a := Measure.ae_count_iff.mp hdg l
    rw [← D.screenOn l mem]
    exact ⟨a.1,a.2.2.1,a.2.2.2.1⟩
  have value : V v = SpatialRDAttractor.Entry.capValue δ d := by
    change ∑ l, (D.raw l v).χ * SpatialRDAttractor.Entry.capValue δ ((D.raw l v).mean D.T G I) = _
    simp_rw [fun l => (data l).1]
    rw [← Finset.sum_mul,reg.label_mass cut nn]
    simp [v,one]
  let l : Label := fun j => D.root (e j)
  refine ⟨?_,?_,?_⟩
  · intro zero
    rw [value,← (data l).1,raw_zero_mean l G gz I
      (reg.closed l (fun j => (mem j).1) nn) ((data l).2.1 zero)]
    exact capValue_zero hd
  · intro pos
    rw [value,← (data l).1]
    exact capValue_pos hd (((env l).2 v mem).2.2 ((data l).2.2 pos))
  · refine tendsto_finsetSum _ fun k _ => ?_
    have cont := ((env k).1 v mem).mono_of_mem_nhdsWithin dom
    have wt := (reg.screenCut (s := s) k v mem).mono_of_mem_nhdsWithin dom
    exact wt.tendsto.mul ((capValue_continuousOn hd _ ((env k).2 v mem).1).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨cont.tendsto,dom.mono fun w hw => ((env k).2 w hw).1⟩))

theorem Regular.endSigns {Y : A → F → ℕ} (reg : D.Regular (residentBox A M κ))
    (cut : PhysicalCut A M κ s D.cut) (h : N.Balanced q)
    (cutEdges : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (fam : terminalFamily (departureSupport (N.selector.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.selector.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.selector.Picks A k.val (D.pick k))
    (cap : D.cap = fun i => M i + 2) (high : ∀ i, meanCeiling q B < M i)
    (kp : 0 < κ) (sp : 0 < s) (G : (Fin n → ℝ) → ℝ) (gz : G 0 = 0)
    (I : Finset (Fin n)) (J : ℝ) (jp : 1 ≤ J)
    (env : ∀ l, ContinuousOn (fun u => (D.raw l u).mean D.T G I)
        (selectionDomain A (residentBox A M κ) s) ∧
      ∀ u ∈ selectionDomain A (residentBox A M κ) s, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I)) :
    ∃ t > (0:ℝ), ∀ z, SpatialFlow.Box q B A (2*κ) t z → N.EdgeEqual z q →
      N.selector.localDonor A F D.cap D.level J D.cut z = 0 ∧
      ∀ δ > (0:ℝ), δ ≤ 1 →
      let V := fun v => ∑ l, (D.raw l v).χ * SpatialRDAttractor.Entry.capValue δ ((D.raw l v).mean D.T G I)
      (missing A z = 0 → V (fun _ => z) = 0) ∧
      (0 < missing A z → 0 < V (fun _ => z)) ∧
      ContinuousWithinAt V (Ici 0) (fun _ => z) :=
  reg.endSignsTube cut h cutEdges fam c pk cap high kp sp G gz I J jp env

end SpatialBarrier.Network.Selection
