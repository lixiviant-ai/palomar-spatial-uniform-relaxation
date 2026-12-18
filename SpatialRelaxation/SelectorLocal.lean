module

public import SpatialRelaxation.SelectorConeLimit
public import SpatialRelaxation.SelectorMain
public import SpatialRelaxation.SelectorSplit
public import SpatialRelaxation.SelectorNeighborhood
public import SpatialRelaxation.SelectorEndSigns

@[expose] public section

open MeasureTheory Filter Topology Real Set
open SpatialBarrier.Network SpatialBarrier.Frame
open SpatialRDAttractor.Entry

namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : SpatialRDAttractor.Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [∀ a, Fintype (ι a)]
    {D : Selection N.selector A F e ι}
    {M q : S → ℝ} {κ s t ε P B lo hi : ℝ}
    {d : ℕ} {Ω : Set (Fin d → ℝ)} [IsProbabilityMeasure (domainMeasure Ω)]

private theorem smallCaps (C : ℝ) (ep : 0 < ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝[>] 0) ∧
      ∀ j, 0 < δ j ∧ δ j ≤ ε ∧ δ j ≤ 1 ∧ 4*C ≤ 1+|log (δ j)| := by
  let f := fun j : ℕ => 1/((j : ℝ)+1)
  have l : Tendsto f atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => show 0 < 1/((j:ℝ)+1) by positivity⟩
  obtain ⟨k,h⟩ := eventually_atTop.1 ((l.eventually
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ep))).and
      ((cap_normalizer_top.comp l).eventually (eventually_ge_atTop (4*C))))
  refine ⟨fun j => f (j+k),l.comp (tendsto_atTop_mono (fun j => Nat.le_add_right j k)
    tendsto_id),?_⟩
  intro j
  have a := h (j+k) (Nat.le_add_left _ _)
  exact ⟨by unfold f; positivity,a.1,div_le_self zero_le_one (by simp; positivity),a.2⟩

/-- Select caps once, before the trajectories. Shrink the tube simultaneously
for diagonal evaluation, the physical plateau and the interval budget. -/
theorem Regular.localCaps {Y : A → F → ℕ} (reg : D.Regular (residentBox A M κ))
    (cut : PhysicalCut A M κ s D.cut) (h : N.Balanced q)
    (edges : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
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
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I))
    (k : Fin n) (a : Fin n → ℝ) (mass : ∑ i, a i = 1)
    (tp : 0 < t) (ep : 0 < ε) (pp : 0 ≤ P)
    (pay :
      let b := N.selector.localDonor A F D.cap D.level J D.cut
      let value := fun δ => averagedCap (domainMeasure Ω) δ a
        (fun i v => (D.raw i v).kernel D.T G I δ) b
      ∀ (w : SpatialFlow S d) T, w.Admitted Ω N q lo hi B → w.EnergyTimes Ω N q B T →
        ∃ Q : Set ℝ, (∀ᵐ u, u ∈ Q) ∧
        ∀ δ > (0:ℝ), δ ≤ ε → δ ≤ 1 → ∀ l ∈ Q, ∀ u ∈ Q, l ∈ T → u ∈ T → l ≤ u →
        (∀ z ∈ T, z ∈ Icc l u → ∀ᵐ x ∂domainMeasure Ω, ∀ i, 0 < w.u z x i) →
        (∀ᵐ z : ℝ, z ∈ Icc l u → SpatialFlow.Box q B A (2*κ) t (mean (domainMeasure Ω) w.u z)) →
        value δ (w.u l) ≤ value δ (w.u u) + P * (w.loss Ω N q l u).toReal) :
    Nonempty (SpatialFlow.LocalCaps Ω N q lo hi B A (2*κ)) := by
  classical
  let μ := domainMeasure Ω
  let b := N.selector.localDonor A F D.cap D.level J D.cut
  have pc (z) (hz : z ∈ tsupport D.cut) := correctionSmoothNear (M := D.cap) c D.level
    (x := z) (by rw [cap]; exact cut.resident z hz)
  have cb : ContinuousOn b (Ici 0) := Correction.correctionContinuousOn J
    (fun j i z hz => (pc z hz).1 j i) (fun j i z hz => (pc z hz).2 j i)
    (fun z _ => cut.smooth z) (PatchData.terminalFacts A F).2.1
  obtain ⟨C,_,bb⟩ := Correction.correctionBound J cut.compact cb
  obtain ⟨δ,lim,good⟩ := smallCaps C ep
  obtain ⟨r,rp,sign⟩ := reg.endSigns cut h edges fam c pk cap high kp sp G gz I J jp env
  let u := min t (min r (s/2))
  have su : u ≤ s/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨mp,near⟩ := cut_neighborhood cut kp high su
  let V := fun j => D.mainCap G I (δ j)
  let W := fun j => (Ici 0).indicator (V j)
  let f := fun j i v => (D.raw i v).kernel D.T G I (δ j)
  let value := fun j => averagedCap μ (δ j) a (f j) b
  have mw (j) : Measurable (W j) := reg.mainCap_measurable cut G I env (good j).1
  have eq (j v) (hv : 0 ≤ v) : W j v = V j v := indicator_of_mem hv _
  have bounds (j v) (hv : 0 ≤ v) : 0 ≤ W j v ∧ W j v ≤ 5 := by
    rw [eq j v hv]
    exact reg.mainCap_bounds cut G I env (good j).1 (good j).2.2.1 hv
  have bound (j v) (hv : 0 ≤ v) : |W j v| ≤ 5 := by
    rw [abs_of_nonneg (bounds j v hv).1]
    exact (bounds j v hv).2
  have split := fun j v (hv : SpatialFlow.Slice Ω v) =>
    averagedCap_split μ (δ j) a (f j) b (fun l y => (D.raw l y).χ)
      (fun l y => (D.raw l y).mean D.T G I) (W j) mass (fun _ _ _ => rfl)
      (mw j) (eq j) (bound j) cb bb hv.1 hv.2.1
  refine ⟨⟨u,lt_min tp (lt_min rp (half_pos sp)),P+1,by positivity,
    {x | D.cut x = 1},mp,near,value,n,(fun j v y => W j (v ∘ y)),?_,?_,?_⟩⟩
  · intro d₀ pd
    obtain ⟨j,pj⟩ := (lim.eventually (reg.label_plateau cut k G I env pd)).exists
    refine ⟨j,?_⟩
    intro v hv ν
    have nv : ∀ᵐ y ∂ν, 0 ≤ v ∘ y :=
      eventually_all.mpr fun i =>
        (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hv.2.1
    refine ⟨(split j v hv).1,nv.mono fun _ hy => (bounds j _ hy).1,?_,
      (split j v hv).2.2.2.2 (good j).2.2.2⟩
    filter_upwards [nv] with y hy
    intro mem
    rw [eq j _ hy]
    exact pj (v ∘ y) (fun i => (mem i).1) (fun i => (mem i).2)
  · intro j z hz _ he
    have zp : 0 ≤ z := fun i => (hz.1 i).1
    obtain ⟨bz,sg⟩ := sign z ⟨hz.1,hz.2.1,hz.2.2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩ he
    obtain ⟨zero,pos,ct⟩ := sg (δ j) (good j).1 (good j).2.2.1
    have ez : W j (fun _ => z) = V j (fun _ => z) := eq _ _ (fun _ => zp)
    have cz : ContinuousWithinAt (W j) (Ici 0) (fun _ => z) :=
      ct.congr (fun v hv => eq j v hv) ez
    have slice : SpatialFlow.Slice Ω (fun _ => z) :=
      ⟨measurable_const,Eventually.of_forall fun _ => zp,fun _ => integrable_const _⟩
    have ev : value j (fun _ => z) = V j (fun _ => z) := by
      change b z = 0 at bz
      have a₀ := (split j _ slice).2.2.2.1
      simp only [Function.comp_def,integral_const,probReal_univ,one_smul,bz,zero_div,sub_zero] at a₀
      exact a₀.trans ez
    refine ⟨fun z₀ => ev.trans (zero z₀),fun z₁ => (pos z₁).trans_eq ev.symm,?_⟩
    intro w hw l
    have i := kernel_limit (W j) (mw j) cz (bound j) (fun k => (hw k).1)
      (fun k => (hw k).2.1) (fun k => (hw k).2.2) l
    have m := correction_limit b cb zp bb (fun k => (hw k).1)
      (fun k => (hw k).2.1) (fun k => (hw k).2.2) l
    have lc := i.sub (m.div_const (1+|log (δ j)|))
    change b z = 0 at bz
    rw [bz,zero_div,sub_zero,ez,← ev] at lc
    exact lc.congr' (Eventually.of_forall fun k => (split j _ (hw k)).2.2.2.1.symm)
  · intro w T hw en
    obtain ⟨Q,full,pay₀⟩ := pay w T hw en
    refine ⟨Q,full.mono fun _ hy _ => hy,?_⟩
    intro j l y lq yq lt₀ yt ly pos win
    obtain ⟨dp,de,du,_⟩ := good j
    refine (pay₀ _ dp de du _ lq _ yq lt₀ yt ly pos ?_).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        ENNReal.toReal_nonneg))
    filter_upwards [win] with z hz
    intro h₀
    exact ⟨(hz h₀).1,(hz h₀).2.1,(hz h₀).2.2.trans_le (min_le_left _ _)⟩

end SpatialBarrier.Network.Selection
