module

public import SpatialRelaxation.SelectorCapProfile
public import SpatialRelaxation.RealCaps
public import SpatialRelaxation.SelectorMain
public import SpatialRelaxation.SelectorSplit
public import SpatialRelaxation.SelectorNeighborhood
public import SpatialRelaxation.SelectorEndSigns

@[expose] public section

open scoped ContDiff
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

theorem Regular.realCaps (op : IsOpen Ω) (bd : Bornology.IsBounded Ω) (conn : IsConnected Ω) (hh : 0 < hi) {Y : A → F → ℕ} (reg : D.Regular (residentBox A M κ))
    (cut : PhysicalCut A M κ s D.cut) (h : N.Balanced q)
    (edges : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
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
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I))
    (k : Fin n) (a : Fin n → ℝ) (mass : ∑ i, a i = 1)
    (tp : 0 < t) (ep : 0 < ε) (pp : 0 ≤ P)
    (pay :
      let b := N.selector.localDonor A F D.cap D.level J D.cut
      let value := fun δ => averagedCap (domainMeasure Ω) δ a
        (fun i v => (D.raw i v).kernel D.T G I δ) b
      ∀ {H : ℝ} (w : SpatialFlow S d) T, w.Admitted Ω N q lo hi H → w.EnergyTimes Ω N q H T →
        ∃ Q : Set ℝ, (∀ᵐ u, u ∈ Q) ∧
        ∀ δ > (0:ℝ), δ ≤ ε → δ ≤ 1 → ∀ l ∈ Q, ∀ u ∈ Q, l ∈ T → u ∈ T → l ≤ u →
        (∀ z ∈ T, z ∈ Icc l u → ∀ᵐ x ∂domainMeasure Ω, ∀ i, 0 < w.u z x i) →
        (∀ᵐ z : ℝ, z ∈ Icc l u → SpatialFlow.MeanTube B A (2*κ) t (mean (domainMeasure Ω) w.u z)) →
        value δ (w.u l) ≤ value δ (w.u u) + P * (w.loss Ω N q l u).toReal) :
    ∃ caps : SpatialFlow.RealCaps Ω N q lo hi B A κ, caps.k = n := by
  classical
  let μ := domainMeasure Ω
  let b := N.selector.localDonor A F D.cap D.level J D.cut
  have pc (z) (hz : z ∈ tsupport D.cut) := correctionSmoothNear (M := D.cap) c D.level
    (x := z) (by rw [cap]; exact cut.resident z hz)
  have cb : ContinuousOn b (Ici 0) := Correction.correctionContinuousOn J
    (fun j i z hz => (pc z hz).1 j i) (fun j i z hz => (pc z hz).2 j i)
    (fun z _ => cut.smooth z) (PatchData.terminalFacts A F).2.1
  obtain ⟨C,cp,bb⟩ := Correction.correctionBound J cut.compact cb
  obtain ⟨r,rp,sign⟩ := reg.endSignsTube cut h edges fam c pk cap high kp sp G gz I J jp env
  let u := min t (min r (s/2))
  have su : u ≤ s/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨_,near⟩ := cut_neighborhood_tube cut kp high su
  have smooth : ContDiff ℝ ∞ D.cut := contDiff_iff_contDiffAt.mpr fun x =>
    (cut.smooth x).self_of_nhds
  refine ⟨⟨u,lt_min tp (lt_min rp (half_pos sp)),min ε 1,lt_min ep one_pos,
    P+1,by positivity,D.cut,cut.compact,smooth,cut.bound,near,n,Nat.zero_lt_of_lt k.isLt,
    D.mainCap G I,D.profileCap G I μ a b,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro δ dp dd
    exact ⟨reg.mainCap_continuous cut G I env dp,fun _ hv =>
      reg.mainCap_bounds cut G I env dp (le_min_iff.mp dd).2 hv⟩
  · exact fun _ hk hp => reg.mainCap_uniform cut G I env k hk hp
  · refine ⟨C,cp,?_⟩
    intro δ dp dd v hv
    have sp₀ := reg.profile_split cut G I env μ a mass b cb bb dp (le_min_iff.mp dd).2 hv.1 hv.2.1
    exact ⟨sp₀.2.2,sp₀.2.1⟩
  · exact fun _ mv pv => reg.profile_limit cut G I env μ a mass b cb bb k mv pv
  · intro δ dp dd z zp v hv lim
    exact reg.profile_continuity cut G I env μ a mass b cb bb dp (le_min_iff.mp dd).2
      zp v (fun j => (hv j).1) (fun j => (hv j).2.1) (fun j => (hv j).2.2) lim
  · intro δ dp dd z hz he
    have du := (le_min_iff.mp dd).2
    obtain ⟨bz,sg⟩ := sign z ⟨hz.1,hz.2.1,hz.2.2.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩ he
    change b z = 0 at bz
    rw [reg.profile_constant cut G I env μ a mass b cb bb dp du
      (show 0 ≤ z from fun i => (hz.1 i).1),bz,zero_div,sub_zero]
    exact ⟨(sg δ dp du).1,(sg δ dp du).2.1⟩
  intro H w hw pos
  have hn : 0 ≤ H := le_trans (integral_nonneg_of_ae (hw.ini.mono fun _ hx =>
    Finset.sum_nonneg fun i _ => SpatialRDAttractor.rel_nonneg (hx i) (h.1 i))) hw.initial_bound
  obtain ⟨T,en⟩ := hw.energyTimes op bd conn.nonempty h hh hn
  let R := {z | z ∈ T ∧ ∀ᵐ x ∂μ, ∀ i, 0 < w.u z x i}
  have en' : w.EnergyTimes Ω N q H R :=
    ⟨(en.full.and pos).mono fun _ hz h₀ => ⟨hz.1 h₀,hz.2 h₀⟩,
      fun z hz => en.positive z hz.1,fun z hz => en.nn z hz.1,fun z hz => en.fin z hz.1,
      fun z hz => en.bound z hz.1,fun z hz => en.cls z hz.1,
      en.anti.mono (fun _ hz => hz.1),en.budget⟩
  obtain ⟨Q,full,budget⟩ := pay w R hw en'
  refine ⟨Q ∩ R,(full.and en'.full).mono fun _ hz h₀ => ⟨hz.1,hz.2 h₀⟩,?_⟩
  intro δ dp dd l hl r₀ hr lr win
  obtain ⟨de,du⟩ := le_min_iff.mp dd
  refine (budget δ dp de du l hl.1 r₀ hr.1 hl.2 hr.2 lr (fun _ hz _ => hz.2) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      ENNReal.toReal_nonneg))
  filter_upwards [win] with z hz mem
  exact ⟨(hz mem).1,(hz mem).2.1,(hz mem).2.2.trans_le (min_le_left _ _)⟩

end SpatialBarrier.Network.Selection

