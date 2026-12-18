module

public import SpatialRelaxation.SelectorNormalized
public import SpatialRelaxation.SelectorPlan
public import SpatialRelaxation.SelectorRescale
public import SpatialRelaxation.SelectorLimits

@[expose] public section

open MeasureTheory Real Set Filter Topology
open SpatialBarrier.Frame SpatialBarrier.Network SpatialBarrier.Network.PatchData
open SpatialBarrier.Correction
open SpatialRDAttractor.Entry (SpatialFlow domainMeasure meanCeiling averagedCap normalized_budget_tube)

namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : SpatialRDAttractor.Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N.selector A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)
    {d : ℕ} {Ω : Set (Fin d → ℝ)} {lo hi B₀ : ℝ}

/-- A rate plan gives a single family of real-cap tests. The exceptional
times depend on the flow, but work simultaneously for every small cap. -/
theorem RatePlan.tensorBudgetTube {Y : A → F → ℕ} (a : Fin n → ℝ)
    (h : N.Balanced q) (ap : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    (ne : A.Nonempty) (fam : terminalFamily (departureSupport (N.selector.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.selector.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.selector.Picks A k.val (p k)) (kpos : 0 < κ)
    {L R H Z : ℝ} (g : ValidPrice G L R H Z) (gz : G 0 = 0)
    (k : Fin n) (hp : 0 ≤ H)
    (op : IsOpen Ω) (bd : Bornology.IsBounded Ω) (conn : IsConnected Ω)
    (lip : SpatialRDAttractor.Entry.LipschitzBoundary Ω) (lp : 0 < lo) (up : 0 < hi)
    {M₀ : ℝ} (ceil : M₀ ≤ 1/(2*κ))
    (pl : RatePlan C e p r kp big pp G I J a q) :
    ∀ τ > (0:ℝ), ∃ s > (0:ℝ), s ≤ τ ∧ s ≤ 1 ∧ ∃ χ, PhysicalCut A M κ s χ ∧
      let D := C.selection e p r kp big pp χ
      let b := localCorrection χ (N.selector.inverseField A F D.cap m)
        (N.selector.yieldField A F D.cap m) J A (terminalSet A F) Subtype.val
      let value := fun δ => averagedCap (domainMeasure Ω) δ a
        (fun i v => (D.raw i v).kernel D.T G I δ) b
      D.Regular (residentBox A M κ) ∧
      ∃ t > (0:ℝ), ∃ ε > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ {B₀ : ℝ} (w : SpatialFlow S d) T,
        w.Admitted Ω N q lo hi B₀ → w.EnergyTimes Ω N q B₀ T →
        ∃ Q : Set ℝ, (∀ᵐ u, u ∈ Q) ∧
        ∀ δ > (0:ℝ), δ ≤ ε → δ ≤ 1 → ∀ l ∈ Q, ∀ u ∈ Q, l ∈ T → u ∈ T → l ≤ u →
        (∀ z ∈ T, z ∈ Icc l u → ∀ᵐ x ∂domainMeasure Ω, ∀ i, 0 < w.u z x i) →
        (∀ᵐ z : ℝ, z ∈ Icc l u → SpatialFlow.MeanTube M₀ A (2*κ) t (mean (domainMeasure Ω) w.u z)) →
        value δ (w.u l) ≤ value δ (w.u u) + P * (w.loss Ω N q l u).toReal := by
  let _ := SpatialRDAttractor.Entry.domainProbability op bd conn.nonempty
  have : Nonempty S := ⟨ne.choose⟩
  let U := residentBox A M κ
  let D₀ := C.selection e p r kp big pp (fun _ => 1)
  have pos := fun x (h : x ∈ U) => residentBoxPos kpos h
  have ub := fun x (h : x ∈ U) (i : S) (_ : i ∉ A) => h.2 i
  have reg : D₀.Regular U := C.ready e p r kp big pp _ fam c pk pos ub
    (fun _ _ => ⟨zero_le_one,le_rfl,contDiffAt_const⟩)
  obtain ⟨A₀,pa,η,ep,x,xp,steps⟩ := selectorRescaleUniform (Ω := Ω) (q := q)
    D₀ ne lp up kpos fam pk reg g gz I k hp (C.kpos e kp big pp)
  obtain ⟨y,yp,lim⟩ := selectorLimits D₀ kpos fam pk reg g gz I k hp (C.kpos e kp big pp)
  intro τ tp
  obtain ⟨s,sp,sm,χ,cut,t,pt,rates⟩ := pl _ (lt_min tp (lt_min one_pos (lt_min xp yp)))
  obtain ⟨st,rest⟩ := le_min_iff.mp sm
  obtain ⟨one,sx,sy⟩ := le_min_iff.mp rest |>.imp_right le_min_iff.mp
  refine ⟨s,sp,st,one,χ,cut,?_⟩
  intro D b value
  obtain ⟨regular,α,al,main⟩ := steps s χ sx cut
  have αp := zero_lt_one.trans_le al
  have pc (z) (hz : z ∈ tsupport χ) := correctionSmoothNear (M := D.cap) c m
    (x := z) (cut.resident z hz)
  obtain ⟨sub,mem,out⟩ := terminalFacts A F
  obtain ⟨σ,v,sg,sl,vg,vl,small,R₀,rp,ε,εp,rate⟩ := rates.small ep
  obtain ⟨W,X,wp,bₙ,bnd,conv,jet,corr⟩ := tensorCorrectionSample (ι := Fin n) (m := d)
    (E := E) (o := fun i : donors A F => i.val) (B := terminalSet A F)
    (N := N.selector.inverseField A F D.cap m) (W := N.selector.yieldField A F D.cap m)
    J lo hi cut.compact (fun j i z hz => (pc z hz).1 j i) (fun j i z hz => (pc z hz).2 j i)
    (fun z _ => cut.smooth z) (fun z hz => (cut.total z hz).trans one) sub mem out σ sg sl
  let Λ := ∀ i, (e i).val
  let Y₀ := α*(A₀*(Fintype.card (Fin n) : ℝ))
  have yp₀ : 0 ≤ Y₀ := by unfold Y₀; positivity
  obtain ⟨P₀,p₀,budget⟩ := normalized_budget_tube (L := Λ) (hi := hi) (s := t)
    (Fin n) op bd conn lip lp h A ceil rp yp₀ wp
  refine ⟨regular,t,pt,ε,εp,P₀,p₀,?_⟩
  intro B₀ w T hw en
  obtain ⟨T₁,full₁,step⟩ := main w hw
  obtain ⟨T₂,full₂,test⟩ := corr op bd conn.nonempty hw
  refine ⟨T₁ ∩ T₂,full₁.and full₂,?_⟩
  intro δ dp de du l hl u hu ld ud lu positive win
  obtain ⟨R₁,upper⟩ := rate δ dp de du
  let φ := fun j i z => (translate (v j) 1 (D.raw i z)).kernel D.T G I δ
  let f := fun i z => (D.raw i z).kernel D.T G I δ
  have pl₀ := (en.positive l ld).le
  refine budget hw en lu ld ud positive δ a φ bₙ f b
    ((Fintype.card Λ : ℝ)*(α*(1*(14+|log δ|)))+X) R₁ ap mass win
    (fun z pz i => lim s χ sy cut i δ dp v vl z pz) conv ?_ ?_ ?_
    (test l hl.2 u hu.2 pl₀ lu)
  · intro j z pz
    exact assembleBound ap mass z (fun i => (step δ dp du _ (vg j) (small j) i).1 z pz)
      (fun i => bnd _ (fun k => (pz i k).le) j)
  · intro m₀ pm cl tube z pz
    obtain ⟨left,right⟩ := upper m₀ pm cl tube z pz
    refine ⟨fun j => ?_,right⟩
    have eq (i) : fderiv ℝ (bₙ j) (z i) = fderiv ℝ b (z i + σ j) :=
      jet (z i) (fun k => (pz i k).le) j
    unfold drift assemble
    simp only [eq]
    exact left j
  · intro ps j i
    have eq : Y₀*(1+|log δ|) = α*(A₀*(1+|log δ|)*(Fintype.card (Fin n) : ℝ)) := by
      unfold Y₀
      ring
    rw [eq]
    exact (step δ dp du _ (vg j) (small j) i).2 l hl.1 u hu.1 pl₀ lu
      (positive l ld ⟨le_rfl,lu⟩) (positive u ud ⟨lu,le_rfl⟩) ps

theorem RatePlan.tensorBudget {Y : A → F → ℕ} (a : Fin n → ℝ)
    (h : N.Balanced q) (ap : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    (ne : A.Nonempty) (fam : terminalFamily (departureSupport (N.selector.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.selector.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.selector.Picks A k.val (p k)) (kpos : 0 < κ)
    {L R H Z : ℝ} (g : ValidPrice G L R H Z) (gz : G 0 = 0)
    (k : Fin n) (hp : 0 ≤ H)
    (op : IsOpen Ω) (bd : Bornology.IsBounded Ω) (conn : IsConnected Ω)
    (lip : SpatialRDAttractor.Entry.LipschitzBoundary Ω) (lp : 0 < lo) (up : 0 < hi)
    (ceil : meanCeiling q B₀ ≤ 1/(2*κ))
    (pl : RatePlan C e p r kp big pp G I J a q) :
    ∀ τ > (0:ℝ), ∃ s > (0:ℝ), s ≤ τ ∧ s ≤ 1 ∧ ∃ χ, PhysicalCut A M κ s χ ∧
      let D := C.selection e p r kp big pp χ
      let b := localCorrection χ (N.selector.inverseField A F D.cap m)
        (N.selector.yieldField A F D.cap m) J A (terminalSet A F) Subtype.val
      let value := fun δ => averagedCap (domainMeasure Ω) δ a
        (fun i v => (D.raw i v).kernel D.T G I δ) b
      D.Regular (residentBox A M κ) ∧
      ∃ t > (0:ℝ), ∃ ε > (0:ℝ), ∃ P ≥ (0:ℝ), ∀ (w : SpatialFlow S d) T,
        w.Admitted Ω N q lo hi B₀ → w.EnergyTimes Ω N q B₀ T →
        ∃ Q : Set ℝ, (∀ᵐ u, u ∈ Q) ∧
        ∀ δ > (0:ℝ), δ ≤ ε → δ ≤ 1 → ∀ l ∈ Q, ∀ u ∈ Q, l ∈ T → u ∈ T → l ≤ u →
        (∀ z ∈ T, z ∈ Icc l u → ∀ᵐ x ∂domainMeasure Ω, ∀ i, 0 < w.u z x i) →
        (∀ᵐ z : ℝ, z ∈ Icc l u → SpatialFlow.Box q B₀ A (2*κ) t (mean (domainMeasure Ω) w.u z)) →
        value δ (w.u l) ≤ value δ (w.u u) + P * (w.loss Ω N q l u).toReal := by
  intro τ tp
  obtain ⟨s,sp,sm,one,χ,cut,regular,t,pt,ε,εp,P₀,p₀,pay⟩ :=
    RatePlan.tensorBudgetTube C e p r kp big pp G I J a h ap mass ne fam c pk kpos g gz k hp
      op bd conn lip lp up ceil pl τ tp
  exact ⟨s,sp,sm,one,χ,cut,regular,t,pt,ε,εp,P₀,p₀,pay (B₀ := B₀)⟩

end SpatialBarrier.Entry
