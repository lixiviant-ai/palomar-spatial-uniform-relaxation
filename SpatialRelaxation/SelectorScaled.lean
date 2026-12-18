module

public import SpatialRelaxation.SelectorRevenue
public import SpatialRelaxation.SelectorEnvelope

/- Adapted from Spatial.Parts 17–21 of spatial-global-attractor (Apache-2.0).
Only finite-dimensional rate estimates are used. The scalable plan is
independent of the existence of a boundary equilibrium and of any upper
bound for the whole compatibility class. -/
@[expose] public section

/-! ### ChartBridgePatchMotion (Part20) -/


section

open Real Set Filter Topology
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {q : S → ℝ} {U : Set (S → ℝ)}

theorem patchVelocity (hq : N.Balanced q) (r : D.Regular U) (c : IsCompact U) :
    ∃ V ≥ (0:ℝ), ∀ l k, ∀ x ∈ region n U, (∀ i j, 0 < x i j) →
      let v := Entry.flow D l 1 x (Pi.single k (N.field (x k)))
      (∀ a, |v.p a| ≤ V) ∧ ∀ J, N.dissipation (x k) q ≤ J → ∀ a, |v.p a| ≤ V*√J := by
  let B := fun i : (∀ b, (e b).val) × (Fin n → β) => fun y => (D.raw i.1 y).p i.2
  obtain ⟨R,rp,t⟩ := operatorFamily (compactRegion n c) B
    (fun i _ h => (r.smooth i.1 h).prob i.2)
  obtain ⟨C,u⟩ := c.exists_bound_of_continuousOn N.continuousField.continuousOn
  obtain ⟨W,wp,v⟩ := slotMotion D hq r c
  refine ⟨max (R*|C|) W,le_max_of_le_right wp,?_⟩
  intro l k x hx p y
  constructor
  · intro a
    apply le_max_of_le_left
    apply (t x hx (Pi.single k (N.field (x k))) (l,a)).trans
    rw [Pi.norm_single]
    exact mul_le_mul_of_nonneg_left ((u _ (hx k)).trans (le_abs_self _)) rp
  intro J j a
  apply ((v l k x hx p).1 a).trans
  exact mul_le_mul (le_max_right _ _) (sqrt_le_sqrt j) (sqrt_nonneg _)
    (le_max_of_le_right wp)

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeLive (Part20) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network.Selection

variable {ι : Type*} [Fintype ι] {n : ℕ} {P : ScaleData n ι}
  {I : Finset (Fin n)} {t L R C J E B A : ℝ}

theorem StepBand.patchLive (h : StepBand P I t L R C J E B) (b : C ≤ A)
    (x : ℝ) (hx : x ∈ scaleWindow) (i : ι)
    (z : 0 < P.j (x*t) i) : P.b i ≤ A*J := by
  refine le_trans (h.active i ?_) (mul_le_mul_of_nonneg_right b h.jp)
  by_contra! q
  have u := windowScale h.tp hx (mem_of_mem_nhds (bandMem h.tp))
  have y : fullCap (P.B i) (P.b i) (x*t) ≤ P.K i * P.x (P.slot i) * (x*t) :=
    (min_le_left _ _).trans (q.le.trans (mul_le_mul_of_nonneg_left u.1.le
      (mul_nonneg (P.kp i) (P.pos _).le)))
  rw [ScaleData.j,jumpSize,shortCap,min_eq_left y,sub_self,zero_div] at z
  exact lt_irrefl _ z

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgePatchResult (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}


set_option maxHeartbeats 750000 in
theorem PatchData.patchMotion
    (hq : N.Balanced q) (g : ValidPrice G X D H Z) (hp : 0 ≤ H)
    (reg : (d.selection e p r kp big pp χ).Regular U) (compact : IsCompact U)
    (I : Finset (Fin n)) (C₀ : ℝ) :
    ∃ W ≥ (0:ℝ), ∀ (u : Fin n → S → ℝ), u ∈ interior (region n U) →
      (∀ i j, 0 < u i j) → ∀ k l (δ : ℝ), 0 < δ →
      let T := d.selection e p r kp big pp χ
      let f := T.raw l u
      ∀ a : Active T.T G I f, ProfileBounds T.T f →
      (∀ i, (T.T i).Threshold G I X D H f.total) →
      |T.slotPatch u G I δ k l| ≤ W*f.total ∧
      ∀ J Y R E' B' : ℝ, N.dissipation (u k) q ≤ J →
      (∀ i, Selection.StepBand (f.atPoint T.T a.pos i) I f.total Y R C₀ J E' B') →
      |T.slotPatch u G I δ k l| ≤ W*J := by
  obtain ⟨C,size,b⟩ := ((d.columnSizeLate e kp big pp).and (eventually_ge_atTop C₀)).exists
  obtain ⟨V,vp,vel⟩ := (d.selection e p r kp big pp χ).patchVelocity hq reg compact
  refine ⟨d.patchFactor e X C V,d.patchFactorPos e g.lp size.1 vp,?_⟩
  intro v hv pos k l δ dp T f a bounds th
  have cap := a.outerCap g hp (d.kpos e kp big pp) bounds th k dp
  obtain ⟨free,paid⟩ := vel l k v (interior_subset hv) pos
  refine ⟨d.patchExterior e p r kp big pp g dp size reg hv k l a cap free,?_⟩
  intro J Y R E' B' j band
  have jp := (N.entropyPositive hq.1 (pos k)).trans j
  exact d.patchPrimary e p r kp big pp g dp size reg hv k l jp vp a cap (paid J j)
    (fun i => (band i).patchLive b)

end SpatialBarrier.Network

end


/-! ### ClassDrift (Part20) -/


section

open SpatialBarrier.FinLaw SpatialBarrier.Entry
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ κ ρ B₀ C : ℝ} {R : ℕ} {q : S → ℝ}



set_option maxHeartbeats 1300000 in
theorem PatchData.classDrift {M₀ : ℝ} {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun x (k : F) => x ∈ k.val) j (Y j))
    (h : N.Balanced q) (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (g : ValidPrice G L X H M₀) (hp : 0 ≤ H)
    (reg : (d.selection e p r kp big pp (fun _ => 1)).Regular U) (compact : IsCompact U)
    (I : Finset (Fin n)) (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I)
    (C₀ : ℝ) (cp : 0 ≤ C) :
    let D := d.selection e p r kp big pp (fun _ => 1)
    ∃ Z ≥ (0:ℝ), ∀ (u : Fin n → S → ℝ) (s δ J Y₀ R₀ E₀ B' : ℝ)
      (T : Finset ↥(N.highClasses A)),
    0 < δ → D.PlateauData U q M κ s G I L X H ρ W B₀ R δ u →
    ∀ (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
    (∀ i j, j ∉ A → u i j < M j) → (∀ i, N.dissipation (u i) q ≤ J) →
    (∀ c ∈ T, ∀ x, N.linked A (highRoot c) x → 2 ≤ ∑ i ∈ A, x i →
      ∀ j, 0 < x j → ¬ N.Marked A j) →
    (∀ l a (j : PatchColumns N A F e), captured T j.2.val →
      (D.raw l u).b a j ≤ ((D.raw l u).atPoint D.T (reg.positive l hu up) a).initialCap
        (D.raw l u).total j) →
    (∀ k (j : N.capableRow A F (e k)), ¬captured T j.val → u k j.val ≤ C*J) →
    (∀ l i, Selection.StepBand ((D.raw l u).atPoint D.T (reg.positive l hu up) i) I
      (D.raw l u).total Y₀ R₀ C₀ J E₀ B') →
    ∀ k l, (∑ a, D.classWork u G I δ k l reg hu up a (decide (a ∈ T))) ≤
      D.slotDrift u G I δ k l (reg.positive l hu up) (N.signedPart A T (u k)) +
        D.slotExtra u G I δ k l + Z*J := by
  classical
  extract_lets D
  obtain ⟨V,vp,vel⟩ := slotMotion D h reg compact
  obtain ⟨A₀,ap,patch⟩ := d.patchMotion e p r kp big pp h g hp reg compact I C₀
  refine ⟨(∑ i, 2*|smallBudget (D.T i) L X V|)*√C + A₀,by positivity,?_⟩
  intro u s δ J Y₀ R₀ E₀ B' T dp b hu up ub paid free off src step k l
  have clean := cleanClass fam cut mark free k
  have jp := (N.entropyPositive h.1 (up k)).trans (paid k)
  have z := D.residentSplit u G I δ k l T reg hu (fun _ _ => rfl) (fun _ _ => rfl)
    g (b.act l) (off l) clean hp (d.kpos e kp big pp) (b.profile l) (b.threshold l)
    dp vp cp jp (fun a j => ((vel l k u hu up).2 a j).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (paid k)) vp)) (src k)
  have t := (patch u b.mem up k l δ dp (b.act l) (b.profile l) (b.threshold l)).2
    J Y₀ R₀ E₀ B' (paid k) (step l)
  rw [← D.linkLedger u G I δ k l reg hu up h c (ub k) T clean,Selection.slotExtraEq]
  linarith only [(abs_le.mp z).1,(abs_le.mp t).1]

end SpatialBarrier.Network

end


/-! ### CapturedCap (Part20) -/


section

open SpatialBarrier.FinLaw SpatialBarrier.Entry
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ κ ρ B₀ C : ℝ} {R : ℕ} {q : S → ℝ}



def PatchData.CapturedBounds (I : Finset (Fin n))
    (reg : (d.selection e p r kp big pp (fun _ => 1)).Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (T : Finset ↥(N.highClasses A)) (Y₀ R₀ C₀ J E₀ B' : ℝ)
    : Prop :=
    (∀ l i, Selection.StepBand (((d.selection e p r kp big pp (fun _ => 1)).raw l u).atPoint (d.selection e p r kp big pp (fun _ => 1)).T (reg.positive l hu up) i) I
      ((d.selection e p r kp big pp (fun _ => 1)).raw l u).total Y₀ R₀ C₀ J E₀ B') →
    (∀ l a (j : PatchColumns N A F e), captured T j.2.val →
      ((d.selection e p r kp big pp (fun _ => 1)).raw l u).b a j ≤ (((d.selection e p r kp big pp (fun _ => 1)).raw l u).atPoint (d.selection e p r kp big pp (fun _ => 1)).T (reg.positive l hu up) a).initialCap
        ((d.selection e p r kp big pp (fun _ => 1)).raw l u).total j)

theorem PatchData.capturedCap (I : Finset (Fin n))
    (reg : (d.selection e p r kp big pp (fun _ => 1)).Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (T : Finset ↥(N.highClasses A)) (Y₀ R₀ C₀ J E₀ B' : ℝ)
    (large : ∀ c ∈ T, ∀ i ∈ A, unitCount i ∈ N.linkage A (highRoot c) →
      ∀ k, C₀*J < u k i) :
    d.CapturedBounds e p r kp big pp I reg u hu up T Y₀ R₀ C₀ J E₀ B' := by
  classical
  unfold PatchData.CapturedBounds
  rintro step l a j ⟨c,b,t⟩
  have m := (Finset.mem_filter.mp (Finset.mem_filter.mp j.2.property).1).1
  apply le_of_not_gt
  intro h
  apply (large c b _ m t j.1).not_ge
  apply (step l a).active j
  unfold ScaleData.initialCap at h
  rw [mul_right_comm] at h
  exact h.le

end SpatialBarrier.Network

end


/-! ### ClassPayment (Part20) -/


section

open SpatialBarrier.FinLaw SpatialBarrier.Entry
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ κ ρ B₀ C : ℝ} {R : ℕ} {q : S → ℝ}



theorem sumClassCharge {α ι : Type*} [Fintype α] [Fintype ι] (p : FinLaw α)
    (x : α → Fin n → ι → ℝ) (y : α → Fin n → ℝ) (z : ℝ)
    (h : ∀ k l, (∑ i, x l k i) ≤ y l k + z) :
    (∑ i, p.avg (fun l => ∑ k, x l k i)) ≤ p.avg (fun l => ∑ k, y l k) + n*z := by
  rw [← sumAvg]
  have t : p.avg (fun l => (∑ k, y l k) + n*z) = _ := p.add (fun l => ∑ k, y l k) (fun _ => n*z)
  rw [p.const] at t
  rw [← t]
  apply p.mono
  intro l
  rw [Finset.sum_comm]
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun k _ => h k l

def PatchData.ClassPayment (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (q : S → ℝ) (κ L X H ρ W B₀ : ℝ) (R : ℕ) (C C₀ γ : ℝ) : Prop :=
  let D := d.selection e p r kp big pp (fun _ => 1)
  ∀ reg : D.Regular U, ∃ Z ≥ (0:ℝ), ∀ (u : Fin n → S → ℝ) (z : S → ℝ)
    (s δ J Y₀ R₀ E₀ B' : ℝ) (a₀ : Fin n → β) (T : Finset ↥(N.highClasses A)),
    J = 4*joint N q z u →
    0 < δ → D.PlateauData U q M κ s G I L X H ρ W B₀ R δ u →
    ∀ (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
    (∀ i j, j ∉ A → u i j < M j) →
    (∀ c ∈ T, ∀ x, N.linked A (highRoot c) x → 2 ≤ ∑ i ∈ A, x i →
      ∀ j, 0 < x j → ¬ N.Marked A j) →
    (∀ c ∈ T, ∀ i ∈ A, unitCount i ∈ N.linkage A (highRoot c) → ∀ k, C₀*J < u k i) →
    (∀ l, ∑ i ∈ I, (D.raw l u).x i ≤ C*J) →
    (∀ k (j : N.capableRow A F (e k)), ¬captured T j.val → u k j.val ≤ C*J) →
    (∀ l i, Selection.StepBand ((D.raw l u).atPoint D.T (reg.positive l hu up) i) I
      (D.raw l u).total Y₀ R₀ C₀ J E₀ B') →
    let law := independent (D.shares u reg hu)
    (∑ l, fderiv ℝ (fun y => (D.raw l y).kernel D.T G I δ) u (N.field ∘ u)) +
      (1/2)*D.exchangeCost reg u hu G I δ + γ*D.reserveCost reg u hu up G I δ +
      law.avg (fun l => d.extraPrice e p r kp big pp (fun _ => 1) reg u hu up l G I δ a₀) +
      (∑ a, law.avg (fun l => ∑ k, D.classWork u G I δ k l reg hu up a (decide (a ∈ T))))
      ≤ Z*J

end SpatialBarrier.Network

end


/-! ### ClassBudget (Part20) -/


section

open SpatialBarrier.FinLaw SpatialBarrier.Entry
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ κ ρ B₀ C : ℝ} {R : ℕ} {q : S → ℝ}


set_option maxHeartbeats 1600000 in
theorem PatchData.classBudget [Nonempty (Fin n)] {M₀ : ℝ} {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun x (k : F) => x ∈ k.val) j (Y j))
    (h : N.Balanced q) (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (pick : ∀ k : F, N.Picks A k.val (p k)) (g : ValidPrice G L X H M₀)
    (I : Finset (Fin n)) (κ W B₀ : ℝ) (R : ℕ) (rp : 0 < ρ) (cp : 0 ≤ C)
    (C₀ : ℝ) (compact : IsCompact U) (hp : 0 ≤ H)
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I)
    (pay : ∀ y i, γ*d.length y i ≤ 1) :
    d.ClassPayment e p r kp big pp G I q κ L X H ρ W B₀ R C C₀ γ := by
  classical
  unfold PatchData.ClassPayment
  extract_lets D
  intro reg
  obtain ⟨Z,zp,sample⟩ := d.sampleBudget e p r kp big pp c h fam cut pick g I κ W B₀ R rp
    (show 0 ≤ C*4 by positivity) pay
  obtain ⟨V,vp,dr⟩ := d.classDrift e p r kp big pp (κ := κ) (ρ := ρ) (W := W)
    (B₀ := B₀) (R := R) c h fam cut g hp reg compact I mark C₀ cp
  refine ⟨Z+n*V,by positivity,?_⟩
  intro u z s δ J Y₀ R₀ E₀ B' a₀ T je dp b hu up ub free large sel src step law
  have off := d.capturedCap e p r kp big pp I reg u hu up T Y₀ R₀ C₀ J E₀ B' large step
  have j : joint N q z u ≤ J := by
    let i := Classical.arbitrary (Fin n)
    linarith only [je,(N.entropyPositive h.1 (up i)).trans (jointCoordinate h z u up i)]
  have cost := sample reg u z s δ a₀ T dp b hu up free off
    (by rw [mul_assoc,← je]; exact sel) (by rw [mul_assoc,← je]; exact src)
  dsimp only at cost
  have a := dr u s δ J Y₀ R₀ E₀ B' T dp b hu up ub
    (fun i => (jointCoordinate h z u up i).trans j) free off src step
  have t := sumClassCharge law
    (fun l k i => D.classWork u G I δ k l reg hu up i (decide (i ∈ T)))
    (fun l k => D.slotDrift u G I δ k l (reg.positive l hu up) (N.signedPart A T (u k)) +
      D.slotExtra u G I δ k l) (V*J) a
  unfold Selection.exchangeCost Selection.reserveCost
  linarith only [cost,t,mul_le_mul_of_nonneg_left j zp]

end SpatialBarrier.Network

end


/-! ### ClassOrbit (Part20) -/


section

open MeasureTheory
open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)
    {U : Set (S → ℝ)}




open FinLaw Equiv

theorem classAverage (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (C : N.highClasses A) (b : Bool) :
    (FinLaw.uniform (Perm (Fin n))).avg (fun σ =>
      (independent (D.shares (u ∘ σ) d (fun i => hu (σ i)))).avg (fun l =>
        ∑ k, D.classWork (u ∘ σ) G I δ k l d (fun i => hu (σ i)) (fun i => up (σ i)) C b)) =
      D.classMean d u hu up G I δ (highRoot C) b := by
  unfold classMean
  congr 1
  funext σ
  cases b <;> simp only [classWork,Bool.false_eq_true,ite_false,ite_true,Finset.sum_add_distrib,
    FinLaw.add,driftCost,motionAverage,Function.comp_apply]

theorem classOrbit (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (T : Finset ↥(N.highClasses A)) (f g : Perm (Fin n) → ℝ) (γ Z : ℝ)
    (w : ∀ σ : Perm (Fin n),
      f σ + (1/2)*D.exchangeCost d (u ∘ σ) (fun i => hu (σ i)) G I δ +
      γ*D.reserveCost d (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i)) G I δ + g σ +
      (∑ a, (independent (D.shares (u ∘ σ) d (fun i => hu (σ i)))).avg (fun l =>
        ∑ k, D.classWork (u ∘ σ) G I δ k l d (fun i => hu (σ i)) (fun i => up (σ i)) a
          (decide (a ∈ T)))) ≤ Z) :
    (FinLaw.uniform (Perm (Fin n))).avg f + (1/2)*D.exchangeMean d u hu G I δ +
      γ*D.reserveMean d u hu up G I δ + (FinLaw.uniform (Perm (Fin n))).avg g +
      (∑ a, D.classMean d u hu up G I δ (highRoot a) (decide (a ∈ T))) ≤ Z := by
  let p := FinLaw.uniform (Perm (Fin n))
  have z := p.mono w
  rw [p.add,p.add,p.add,p.add,p.mul,p.mul,p.const,sumAvg] at z
  simp only [← D.classAverage u G I δ d hu up]
  exact z

end SpatialBarrier.Network.Selection

end


/-! ### OrbitPayment (Part20) -/


section

open SpatialBarrier.FinLaw SpatialBarrier.Entry
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ κ ρ B₀ C : ℝ} {R : ℕ} {q : S → ℝ}




open Equiv

def PatchData.OrbitPayment (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (q : S → ℝ) (κ L X H ρ W B₀ : ℝ) (R : ℕ) (C C₀ γ : ℝ) : Prop :=
  let D := d.selection e p r kp big pp (fun _ => 1)
  ∀ reg : D.Regular U, ∃ Z ≥ (0:ℝ), ∀ (u : Fin n → S → ℝ) (z : S → ℝ)
    (s δ J Y₀ R₀ E₀ B' : ℝ) (a₀ : Fin n → β) (T : Finset ↥(N.highClasses A)),
    J = 4*joint N q z u → 0 < δ →
    (∀ σ : Perm (Fin n), D.PlateauData U q M κ s G I L X H ρ W B₀ R δ (u ∘ σ)) →
    ∀ (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
    (∀ i j, j ∉ A → u i j < M j) →
    (∀ c ∈ T, ∀ x, N.linked A (highRoot c) x → 2 ≤ ∑ i ∈ A, x i →
      ∀ j, 0 < x j → ¬ N.Marked A j) →
    (∀ c ∈ T, ∀ i ∈ A, unitCount i ∈ N.linkage A (highRoot c) → ∀ k, C₀*J < u k i) →
    (∀ σ : Perm (Fin n), ∀ l, ∑ i ∈ I, (D.raw l (u ∘ σ)).x i ≤ C*J) →
    (∀ i ∈ A, N.Marked A i → ∀ k, u k i ≤ C*J) →
    (∀ c ∉ T, ∀ i ∈ A, unitCount i ∈ N.linkage A (highRoot c) → ∀ k, u k i ≤ C*J) →
    (∀ σ : Perm (Fin n), ∀ l i, Selection.StepBand
      ((D.raw l (u ∘ σ)).atPoint D.T (reg.positive l (fun j => hu (σ j)) (fun j => up (σ j))) i) I
      (D.raw l (u ∘ σ)).total Y₀ R₀ C₀ J E₀ B') →
    (FinLaw.uniform (Perm (Fin n))).avg (fun σ =>
      ∑ l, fderiv ℝ (fun y => (D.raw l y).kernel D.T G I δ) (u ∘ σ) (N.field ∘ (u ∘ σ))) +
      (1/2)*D.exchangeMean reg u hu G I δ + γ*D.reserveMean reg u hu up G I δ +
      (FinLaw.uniform (Perm (Fin n))).avg (fun σ =>
        (independent (D.shares (u ∘ σ) reg (fun j => hu (σ j)))).avg
          (fun l => d.extraPrice e p r kp big pp (fun _ => 1) reg (u ∘ σ) (fun j => hu (σ j))
            (fun j => up (σ j)) l G I δ a₀)) +
      (∑ a, D.classMean reg u hu up G I δ (highRoot a) (decide (a ∈ T))) ≤ Z*J

set_option maxHeartbeats 1300000 in
theorem PatchData.orbitPayment (I : Finset (Fin n)) {C₀ : ℝ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pay : d.ClassPayment e p r kp big pp G I q κ L X H ρ W B₀ R C C₀ γ) :
    d.OrbitPayment e p r kp big pp G I q κ L X H ρ W B₀ R C C₀ γ := by
  classical
  unfold PatchData.OrbitPayment
  extract_lets D
  intro reg
  obtain ⟨Z,zp,w⟩ := pay reg
  refine ⟨Z,zp,?_⟩
  intro u z s δ J Y₀ R₀ E₀ B' a₀ T je dp b hu up ub free large sel small low step
  apply D.classOrbit u G I δ reg hu up T
  intro σ
  have eq := je.trans (congrArg (4 * ·) (Equiv.sum_comp σ (fun i => deviation N q z (u i))).symm)
  exact w _ z s δ J Y₀ R₀ E₀ B' a₀ T eq dp (b σ) (fun i => hu (σ i)) (fun i => up (σ i))
    (fun i => ub (σ i)) free (fun a b i m l k => large a b i m l (σ k)) (sel σ)
    (h.outsideClass fam (u ∘ σ) (C*J) (fun i m t k => small i m t (σ k))
      (fun a b i m l k => low a b i m l (σ k))) (step σ)

end SpatialBarrier.Network

end


/-! ### ChartBridgeScaledHead (Part20) -/


section

open Filter Topology Set Real Equiv
namespace SpatialBarrier.Network
open FinLaw SpatialBarrier.Frame Entry Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q : S → ℝ} {m : ℕ} {κ : ℝ}
    (d : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {X D H Z ρ W B₀ V : ℝ}

variable [NeZero n]

def PatchData.ScaledCost
    (reg : (d.selection e p r kp big pp (fun _ => 1)).Regular (residentBox A M κ))
    (q : S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (X D H ρ W B₀ : ℝ) (R : ℕ) (V w₀ z₀ Hfee Bcorr c η a stepC Csrc Ksrc : ℝ) : Prop :=
  let T₀ := d.selection e p r kp big pp (fun _ => 1)
  let b := N.localDonor A F (fun i => M i+2) m Hfee (fun _ => 1)
  ∃ Z ≥ (0:ℝ), ∃ s > (0:ℝ), s ≤ 1 ∧
  ∀ s' > (0:ℝ), s' ≤ s → ∀ δ > (0:ℝ), δ ≤ s' → ∀ (z : S → ℝ) (u : Fin n → S → ℝ)
    (up : ∀ i j, 0 < u i j) (hu : ∀ i, u i ∈ residentBox A M κ), Plateau A M κ s' u →
    ∀ T J, J = 4*joint N q z u →
    Primary N A q (fun _ => κ) (fun i => M i+2) u w₀ z₀ T J → T ≤ s' →
    (∀ σ : Perm (Fin n), T₀.PlateauData (residentBox A M κ) q (fun i => M i+2)
      κ s' G I X D H ρ W B₀ R δ (u ∘ σ)) →
    ∀ R₁ A' R' E' B' : ℝ,
    (∀ σ : Perm (Fin n), T₀.Prepared reg (u ∘ σ) (fun i => hu (σ i))
      (fun i => up (σ i)) q (fun _ => κ) I T J R₁ V A' X R' stepC E' B') →
    0 ≤ T₀.reserveMean reg u hu up G I δ →
    0 ≤ T₀.exchangeMean reg u hu G I δ →
    (∀ y : N.highClasses A, N.ClassChoice A u J stepC Csrc (highRoot y)
      (fun flag => T₀.classMean reg u hu up G I δ (highRoot y) flag +
        c*T₀.reserveMean reg u hu up G I δ + η*T₀.exchangeMean reg u hu G I δ +
        a*N.feeMean A F u T₀.cap m Hfee + Ksrc*J)
      (Bcorr*N.inletMean A F u T₀.cap m Hfee y)) →
    Entry.orbit (Entry.drift N Entry.uniform (fun l v => (T₀.raw l v).kernel T₀.T G I δ) b) u ≤ Z*J

omit [NeZero n] in
theorem markedCaps (h : N.Balanced q)
    (lp : 0 < κ) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ {u : Fin n → S → ℝ} {T J w z : ℝ},
      Primary N A q (fun _ => κ) M u w z T J → 1 ≤ w → (∀ i j, 0 < u i j) →
      T ≤ ε → ∀ i ∈ A, N.Marked A i → ∀ k, u k i ≤ C*J := by
  classical
  let X := {j : S // j ∈ A ∧ N.Marked A j}
  choose ε C ep cp g using fun j : X =>
    markedBound h.1 (L := fun _ => κ) (fun _ _ => lp) mp j.property.1 j.property.2
  obtain ⟨δ,dp,s⟩ := Frame.commonSmall ε ep
  refine ⟨δ,∑ j, C j,dp,Finset.sum_nonneg (fun j _ => cp j),?_⟩
  intro u T J w z b wp up ts i m y k
  let x : X := ⟨i,m,y⟩
  have f := g x _ (up k) (b.lo k) (fun j _ => b.hi k j)
    (fun j t => (b.localBound wp up k j t).trans (ts.trans (s x).le))
  exact f.trans (mul_le_mul (Finset.single_le_sum (fun j _ => cp j) (Finset.mem_univ x))
    (b.paid k) (N.entropyPositive h.1 (up k)) (Finset.sum_nonneg fun j _ => cp j))

end SpatialBarrier.Network

end


/-! ### ChartBridgeChoiceLate (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}

open Equiv FinLaw Selection

theorem PatchData.choiceLate {κ Y₀ V : ℝ} (wp : 1 ≤ Y₀) (κp : 0 < κ)
    (vp : 0 ≤ V) (m : ℕ) (X : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ χ : (S → ℝ) → ℝ, let W := d.selection e p r kp big pp χ
      ∀ (reg : W.Regular U) (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U)
      (δ T J C : ℝ), 0 < δ → 0 < T → 1 ≤ -log T →
      W.PriceBand reg u hu G I δ T J V C →
      (∀ (σ : Perm (Fin n)) i j, 1 ≤ Y₀*W.prob i (u (σ i)) j) →
      (∀ (σ : Perm (Fin n)) k l, W.PaidLine (u ∘ σ) 0 δ G I X κ m k l) →
      ∀ σ l l', |W.sampleW u G I δ σ l-W.sampleW u G I δ σ l'| ≤
        B*√(W.orbitExchange reg u hu G I δ * outerWeight δ (T*(-log T))/(T*(-log T))) := by
  obtain ⟨B,bp,b⟩ :=
    (d.selection e p r kp big pp 0).choiceOscillation G I wp κp (H := 22*V) (by positivity) m
  refine ⟨B,bp,?_⟩
  intro χ W reg x hx y t j c dp tp late price floor line
  have p := mul_pos tp (one_pos.trans_le late)
  have w := (outerBounds dp p).1
  exact b x y _ _ X (fun σ => W.shares (x ∘ σ) reg (fun i => hx (σ i))) dp
    (div_nonneg w.le p.le) floor line (fun σ l => (price.high σ l).2.2)

end SpatialBarrier.Network

end


/-! ### ChartBridgePressureBand (Part20) -/


section

open Real Set Filter Topology Equiv SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (reg : W.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)


variable {W reg u hu G I δ} {V T J C L B : ℝ}

theorem PriceBand.window (vp : 1 ≤ V) (lp : 0 < L) (bp : 0 ≤ B) :
    ∃ η > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ η →
      1 ≤ -log t ∧ 22*V ≤ L*(-log t) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 22*V*B ≤ outerWeight δ (t*(-log t)) := by
  have h : Tendsto (fun x : ℝ => 22*V*B*(√(negMulLog x)*√2)) (𝓝 0) (𝓝 0) := by
    simpa using! (((continuous_negMulLog.tendsto 0).sqrt.mul_const (√2)).const_mul (22*V*B))
  have f := (continuous_negMulLog.tendsto 0).eventually (gt_mem_nhds
    (by simp : negMulLog 0 < 1))
  obtain ⟨ε,ep,a⟩ := Metric.eventually_nhds_iff.mp ((h.eventually (gt_mem_nhds one_pos)).and f)
  refine ⟨min (ε/2) (exp (-(max 1 (22*V/L)))),lt_min (by positivity) (exp_pos _),?_⟩
  intro t tp small
  have v := log_le_log tp (small.trans (min_le_right _ _))
  rw [log_exp] at v
  have z : max 1 (22*V/L) ≤ -log t := by linarith
  have l := (le_max_left _ _).trans z
  refine ⟨l,?_,?_⟩
  · rw [mul_comm L]
    exact (div_le_iff₀ lp).mp ((le_max_right _ _).trans z)
  intro y yp yu
  obtain ⟨p,q⟩ := a (show dist t 0 < ε by
    rw [Real.dist_eq,sub_zero,abs_of_pos tp]
    exact (small.trans (min_le_left _ _)).trans_lt (half_lt_self ep))
  have e : negMulLog t = t*(-log t) := by rw [negMulLog_eq_neg,mul_neg]
  rw [e] at p q
  have m := mul_pos tp (one_pos.trans_le l)
  have r := zero_lt_one.trans_le vp
  unfold outerWeight
  rw [← one_div,le_div_iff₀ (by positivity : 0 < √(t*(-log t))*√(t*(-log t)+y))]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith only [q,yu] : t*(-log t)+y ≤ 2))
      (sqrt_nonneg _)) (by positivity : 0 ≤ 22*V*B)).trans p.le

theorem PriceBand.averageUpper (h : W.PriceBand reg u hu G I δ T J V C) :
    W.orbitWeight reg u hu G I δ ≤ 22*V*outerWeight δ (T*(-log T)) := by
  unfold orbitWeight
  refine (FinLaw.mono _ (g := fun _ => 22*V*outerWeight δ (T*(-log T))) ?_).trans_eq
    (FinLaw.const _ _)
  intro σ
  exact (FinLaw.mono _ (g := fun _ => 22*V*outerWeight δ (T*(-log T)))
    (fun l => (h.high σ l).2.1)).trans_eq (FinLaw.const _ _)

theorem PriceBand.finalBounds (h : W.PriceBand reg u hu G I δ T J V C)
    (vp : 1 ≤ V) (tp : 0 < T) (dp : 0 < δ) (late : 1 ≤ -log T)
    (l : 22*V ≤ L*(-log T))
    (b : 22*V*B ≤ outerWeight δ (T*(-log T))) :
    B ≤ W.orbitWeight reg u hu G I δ ∧ W.orbitWeight reg u hu G I δ*T ≤ L ∧
      W.orbitWeight reg u hu G I δ*(T*(-log T)) ≤ 22*V := by
  have p := zero_lt_one.trans_le vp
  have v : 0 < 22*V := by positivity
  have a := one_pos.trans_le late
  have k : W.orbitWeight reg u hu G I δ*(T*(-log T)) ≤ 22*V := (mul_le_mul_of_nonneg_right h.averageUpper (mul_pos tp a).le).trans
    (by rw [mul_assoc]; exact (mul_le_of_le_one_right v.le (weightScaled dp tp late).2.1))
  exact ⟨le_of_mul_le_mul_left (b.trans h.floor) v,
    le_of_mul_le_mul_right (by rw [mul_assoc]; exact k.trans l) a,k⟩

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeWeightsRoom (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


theorem proxyRoom {c H : ℝ} (cp : 0 < c) (hp : 0 ≤ H) (n : ℕ) :
    ∃ q ξ : ℝ, 0 < q ∧ 0 < ξ ∧ ∀ T ≤ ξ, n*(2*H*T)+H/q ≤ c := by
  let a := 2*(H+1)/c
  have p : 0 < a := by unfold a; positivity
  have b : H/a < c := by
    rw [div_lt_iff₀ p,show c*a = 2*(H+1) by unfold a; field_simp]
    linarith
  let f := fun T : ℝ => n*(2*H*T)+H/a
  have h : Continuous f := by unfold f; fun_prop
  have y := (h.tendsto 0).eventually (gt_mem_nhds (by simpa [f] using! b : f 0 < c))
  obtain ⟨x,xp,z⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (y.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨a,x,p,xp,fun T u => le_trans ?_ (le_of_lt z)⟩
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left u (by positivity)) (Nat.cast_nonneg _)) le_rfl

theorem massTuning (A B V : ℝ) :
    ∃ ξ > (0:ℝ), ∀ T, 0 < T → T ≤ ξ →
      B*(A*(2*(V*T))) ≤ 1 ∧ A*(2*(V*T)) ≤ 1 := by
  have p : Continuous (fun t : ℝ => B*(A*(2*(V*t)))) := by fun_prop
  have q : Continuous (fun t : ℝ => A*(2*(V*t))) := by fun_prop
  have h := (p.tendsto 0).eventually (gt_mem_nhds (by simp : B*(A*(2*(V*0))) < 1))
  have g := (q.tendsto 0).eventually (gt_mem_nhds (by simp : A*(2*(V*0)) < 1))
  obtain ⟨a,ap,f⟩ := Metric.eventually_nhds_iff.mp (h.and g)
  refine ⟨a/2,by positivity,?_⟩
  intro t tp u
  obtain ⟨s,r⟩ := f (show dist t 0 < a by
    rw [Real.dist_eq,sub_zero,abs_of_pos tp]
    exact u.trans_lt (half_lt_self ap))
  exact ⟨s.le,r.le⟩

theorem PatchData.probeBudget (q₀ V : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ B P, b ≤ B → p ≤ P →
      ∀ a i, q₀*V^2 ≤ B*d.length a i ∧ q₀*V ≤ ε*(P*d.length a i) := by
  let b := fun a i => q₀*V^2 / d.length a i
  let y := fun a i => q₀*V / (ε*d.length a i)
  obtain ⟨B,t,l⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr fun a =>
    eventually_all.mpr fun i => eventually_ge_atTop (b a i))).exists
  obtain ⟨P,u,v⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr fun a =>
    eventually_all.mpr fun i => eventually_ge_atTop (y a i))).exists
  refine ⟨B,P,t,u,?_⟩
  intro B' P' hb hp a i
  refine ⟨(div_le_iff₀ (d.lp a i)).mp ((l a i).trans hb),?_⟩
  rw [mul_left_comm]
  exact (div_le_iff₀ (mul_pos ep (d.lp a i))).mp ((v a i).trans hp)

theorem shrinkTerms {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → ℝ) {θ : ℝ} (p : 0 < θ) :
    ∃ ξ > (0:ℝ), ∀ T, 0 < T → T ≤ ξ → ∀ a b, f a b*(T*(-log T)) ≤ 4*θ := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a b, f a b*negMulLog t < 4*θ := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    have v := (continuous_negMulLog.tendsto 0).const_mul (f a b)
    exact v.eventually (gt_mem_nhds (by simp; positivity))
  obtain ⟨a,ap,g⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨a/2,by positivity,?_⟩
  intro t tp u i j
  have w := g (show dist t 0 < a by
    rw [Real.dist_eq,sub_zero,abs_of_pos tp]
    exact u.trans_lt (half_lt_self ap)) i j
  simpa only [negMulLog_eq_neg,mul_neg] using! w.le

theorem finiteEnvelope {A : Type*} [Fintype A] (f : A → ℝ) :
    ∃ C ≥ (0:ℝ), ∀ i, f i ≤ C :=
  ((eventually_ge_atTop (0:ℝ)).and (eventually_all.mpr fun i => eventually_ge_atTop (f i))).exists

end SpatialBarrier.Network

end


/-! ### DrawWeights (Part20) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

open MeasureTheory Filter Topology
variable [Fintype ι] {t R H A' B X D Y' V : ℝ}
    {G : (Fin m → ℝ) → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem DrawBand.upperPrice (d : N.DrawBand e o p r U q L M n u P t T J R H A')
    (g : ValidPrice G X D Y' V) (tube : PriceTube G X T H A' B)
    (hp : 1 ≤ H) (bp : 0 ≤ B) (ap : 0 ≤ A') (w : ∑ i, P.w i ≤ B)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (I : Finset (Fin m)) :
    P.numerator G I ν t ≤ (22*H)*(T*(-log T)) := by
  have tp := d.physical.scale
  have k := one_pos.trans_le hp
  obtain ⟨b,z⟩ := bandLog tp tube.pos hp d.lower d.upper tube.spread
  have l : 1 ≤ -log T := by
    linarith only [tube.late,Nat.cast_nonneg (α := ℝ) m,
      mul_nonneg (Nat.cast_nonneg m) g.lp]
  have late : 2*(1+m+m*X) ≤ -log t := by linarith only [tube.late,z]
  have y : 1 ≤ -log t := by
    linarith only [late,Nat.cast_nonneg (α := ℝ) m,mul_nonneg (Nat.cast_nonneg m) g.lp]
  have tu := log_nonpos_iff tp.le |>.mp (by linarith only [y])
  have near := tube.near _ P.pos (fun i => by linarith only [d.size i,(P.pos i)])
  obtain ⟨credit,_⟩ := d.credit ap w
  have bound : (X+5)*(P.creditBound+m)*t ≤ 1 := by
    have lp := g.lp
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add credit le_rfl)
      (by positivity : 0 ≤ X+5)) d.upper tp.le (by positivity)).trans tube.cost

  have upper := (P.numeratorRange supp tp tu d.mass I g.lp g.ray g.bound near late bound).2
  refine upper.trans ?_
  have v := mul_le_mul d.upper b (by linarith only [y]) (tp.trans_le d.upper).le
  linarith only [v]

theorem drawWeights {α β : Type*} [Fintype α] [Fintype β]
    (p : FinLaw α) (a : α → FinLaw β) (f : α → β → ℝ)
    {K δ : ℝ} (dp : 0 < δ) (tp : 0 < T) (late : 1 ≤ -log T) (kp : 1 ≤ K)
    (lo : ∀ i j, T*(-log T) ≤ K*f i j) (hi : ∀ i j, f i j ≤ K*(T*(-log T))) :
    outerWeight δ (T*(-log T)) ≤ K*p.avg (fun i => outerWeight δ ((a i).avg (f i))) ∧
    ∀ i, 0 < outerWeight δ ((a i).avg (f i)) ∧
      outerWeight δ ((a i).avg (f i)) ≤ K*outerWeight δ (T*(-log T)) ∧
      outerWeight δ ((a i).avg (f i))/(a i).avg (f i) ≤
        K^2*(outerWeight δ (T*(-log T))/(T*(-log T))) := by
  have h (i) := patchWeight (a i) (f i) dp tp late kp (lo i)
  have t := mul_pos tp (one_pos.trans_le late)
  have u := (outerBounds dp t).1
  have k := one_pos.trans_le kp
  constructor
  · rw [← p.mul,← p.const (outerWeight δ (T*(-log T)))]
    refine p.mono fun i => weightCompare dp t (h i).1 kp ?_
    exact ((a i).mono (f := f i) (g := fun _ => K*(T*(-log T))) (hi i)).trans_eq
      ((a i).const _)
  intro i
  obtain ⟨x,l,w,b,_⟩ := h i
  refine ⟨w,b,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ x t]
  exact (mul_le_mul b l t.le (by positivity)).trans_eq (by ring)

end SpatialBarrier.Network

end


/-! ### BandWeights (Part20) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

open MeasureTheory Filter Topology
variable [Fintype ι] {X D Y' V : ℝ}
    {G : (Fin m → ℝ) → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]


variable {α β : Type*} [Fintype α] [Fintype β]

set_option maxHeartbeats 700000 in
theorem Balanced.bandWeights (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ)
    (g : ValidPrice G X D Y' V)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (I : Finset (Fin m))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {R₀ : ℝ} (r₀ : 0 ≤ R₀) :
    ∃ R D' : ℝ, R₀ ≤ R ∧ 1 ≤ D' ∧
      ∀ H A' : ℝ, 1 ≤ H → 0 ≤ A' → ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ (u v : Fin m → S → ℝ) (P Q : β → DrawTable m ι α)
        (s : ι → Fin m) (μ ξ : FinLaw β) (T J δ : ℝ),
      (∀ i, N.InBand e o p r U q L M n u (P i) T J R H A' s) →
      (∀ i, N.InBand e o p r U q L M n v (Q i) T J R H A' s) →
      0 < T → T ≤ ε → 0 ≤ J → D'*J ≤ T → 0 < δ →
      (∀ i j, |√(u i j)-√(v i j)| ≤ √J) →
      (outerWeight δ (T*(-log T)) ≤ (22*H)*μ.avg (fun i => (P i).W G I ν δ)) ∧
      (∀ i, 0 < (P i).W G I ν δ ∧
        (P i).W G I ν δ ≤ 22*H*outerWeight δ (T*(-log T)) ∧
        (P i).W G I ν δ/((P i).law.avg ((P i).num G I ν)) ≤
          (22*H)^2*(outerWeight δ (T*(-log T))/(T*(-log T)))) ∧
      |μ.avg (fun i => (P i).W G I ν δ)-ξ.avg (fun i => (Q i).W G I ν δ)| ≤
        C*outerWeight δ (T*(-log T))*√(J/T) := by
  obtain ⟨R,D',rp,dp,prices⟩ := h.bandPrice (o := o) (r := r)
    fam pick c lp mp compact pos ub n g supp I mark r₀
  obtain ⟨B,bp,mass⟩ := drawMass (o := o) (r := r) (p := p) (q := q) (L := L)
    c compact pos ub mp n
  refine ⟨R,D',rp,dp,?_⟩
  intro H A' hp ap
  obtain ⟨ε,C,ep,cp,cost⟩ := prices H A' hp ap
  obtain ⟨ρ,pp,small⟩ := priceSmall g H A' B
  refine ⟨min ε ρ,(4*H)^2*C,lt_min ep pp,by positivity,?_⟩
  intro u v P Q s μ ξ T J δ f g' tp sm jp ds dz dist
  obtain ⟨tε,tρ⟩ := le_min_iff.mp sm
  have w := small T tp tρ
  have late : 1 ≤ -log T := by
    linarith only [w.late,Nat.cast_nonneg (α := ℝ) m,mul_nonneg (Nat.cast_nonneg m) g.lp]
  have low (i j) := (cost _ _ _ _ _ ((f i).data j) tp tε jp ds).2.1
  have low' (i j) := (cost _ _ _ _ _ ((g' i).data j) tp tε jp ds).2.1
  have K : 1 ≤ 4*H := by linarith
  have h₀ (i j) : T*(-log T) ≤ (22*H)*(P i).num G I ν j := by
    have z : 0 < (4*H)*(P i).num G I ν j :=
      (mul_pos tp (one_pos.trans_le late)).trans_le (low i j)
    exact (low i j).trans (mul_le_mul_of_nonneg_right (by linarith)
      (pos_of_mul_pos_right z (zero_le_one.trans K)).le)
  have h₁ (i j) := ((f i).data j).upperPrice g w hp bp ap
    (mass _ _ _ _ _ ((f i).data j).physical) supp I
  obtain ⟨x,y⟩ := drawWeights μ (fun i => (P i).law) (fun i => (P i).num G I ν)
    dz tp late (by linarith : 1 ≤ 22*H) h₀ h₁
  refine ⟨x,y,μ.avgDist ξ _ _ ?_⟩
  intro i l
  refine patchWeightDist (P i).law (Q l).law ((P i).num G I ν) ((Q l).num G I ν)
    dz tp late K (low i) (low' l) (C := C) ?_
  intro j k
  have eq := ((f i).slot j).trans ((g' l).slot k).symm
  exact abs_sub_le_iff.mpr
    ⟨(cost _ _ _ _ _ ((f i).data j) tp tε jp ds).2.2.2 _ _ _ ((g' l).data k) eq dist,
     (cost _ _ _ _ _ ((g' l).data k) tp tε jp ds).2.2.2 _ _ _ ((f i).data j) eq.symm
        (fun a b => by rw [abs_sub_comm]; exact dist a b)⟩

end SpatialBarrier.Network

end


/-! ### ChartBridgePrices (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


open Equiv FinLaw

set_option maxHeartbeats 950000 in
theorem PatchData.bandPrices {Y : A → F → ℕ} (hq : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (p k))
    (path : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (g : ValidPrice G X D H Z) (I : Finset (Fin n))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {R₀ : ℝ} (r₀ : 0 ≤ R₀) :
    ∃ R D' : ℝ, R₀ ≤ R ∧ 1 ≤ D' ∧
      ∀ V A' : ℝ, 1 ≤ V → 0 ≤ A' → ∃ ξ C : ℝ, 0 < ξ ∧ 0 ≤ C ∧
      ∀ (K B P : ℝ) (kp : 0 < K) (big : K < B) (pp : 0 < P) (χ : (S → ℝ) → ℝ),
      let W := d.selection e p r kp big pp χ
      ∀ (reg : W.Regular U) (u : Fin n → S → ℝ)
        (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j) (_a₀ : Fin n → β)
        (T J δ R' C' E' B' : ℝ), 0 < T → T ≤ ξ → 0 ≤ J → D'*J ≤ T → 0 < δ →
        (∀ i j k, |√(u i k)-√(u j k)| ≤ √J) →
        (∀ σ : Perm (Fin n), W.Prepared reg (u ∘ σ) (fun i => hu (σ i))
          (fun i => up (σ i)) q L I T J R V A' X R' C' E' B') →
        W.PriceBand reg u hu G I δ T J V C := by
  classical
  let o := fun i : PatchColumns N A F e => i.2.val
  obtain ⟨R,D',pR,pD,cost⟩ := hq.bandWeights
    (e := e) (o := o) (p := fun i => p (e i)) (r := fun i => r (e i))
    (α := Fin n → β) (β := ∀ i, ↥(e i).val)
    fam (fun i => pick (e i)) path lp mp compact pos ub m g doubleSupport I mark r₀
  refine ⟨R,D',pR,pD,?_⟩
  intro V A' vp ap
  obtain ⟨ξ,C,xp,cp,joint⟩ := cost V A' vp ap
  refine ⟨ξ,C,xp,cp,?_⟩
  intro K B P kp big pp χ W reg v hv uv a₀ t j δ r' c' e' b' tp sm jp ds dp osc prep
  let Q := fun (σ : Perm (Fin n)) l => W.sample (v ∘ σ) a₀ (3/2) reg
    (fun i => hv (σ i)) (fun i => uv (σ i)) l
  have both (σ τ : Perm (Fin n)) := joint (v ∘ σ) (v ∘ τ) (Q σ) (Q τ)
    (fun i => i.1) (W.permLaw reg v hv σ) (W.permLaw reg v hv τ) t j δ
    (fun l => (prep σ).band l a₀ _ (by norm_num [scaleWindow]))
    (fun l => (prep τ).band l a₀ _ (by norm_num [scaleWindow]))
    tp sm jp ds dp (fun k => osc (σ k) (τ k))
  exact ⟨fun σ => (both σ σ).1,fun σ => (both σ σ).2.1,fun σ τ => (both σ τ).2.2⟩

end SpatialBarrier.Network

end


/-! ### EntryPeaks (Part20) -/


section

open Real Filter Topology Set
open SpatialBarrier.Network SpatialBarrier.Network.Selection
namespace SpatialBarrier.Entry

variable {S E : Type*} [Fintype S] [Fintype E]
  {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
  {M q : S → ℝ} {κ s W Z H T J : ℝ} {n : ℕ} {u : Fin n → S → ℝ}


theorem peakTotals [Nonempty (Fin n)] {L : S → ℝ}
    (d : Primary N A q L M u W Z T J)
    (wp : 1 ≤ W) (up : ∀ i j, 0 < u i j) (F : Finset (Finset A)) :
    ∃ z : F → ℝ, (∀ j, ∃ i, z j = totals A F (u i) j) ∧
      (∀ i j, totals A F (u i) j ≤ z j) ∧ ∀ j, z j ≤ A.card*T := by
  classical
  choose k _ bound using fun j : F => Finset.univ.exists_max_image
    (fun i => totals A F (u i) j) Finset.univ_nonempty
  refine ⟨fun j => totals A F (u (k j)) j,fun j => ⟨k j,rfl⟩,
    fun i j => bound j i (Finset.mem_univ i),?_⟩
  intro j
  have w (l : j.val) : u (k j) l.val.val ≤ T := d.localBound wp up _ _ l.val.property
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => w i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe]
  have b : j.val.card ≤ A.card := by simpa using! Finset.card_le_univ j.val
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) d.tp.le

theorem smallPeaks [Nonempty (Fin n)] (N : Network S E) (A : Finset S)
    (F : Finset (Finset A)) {H ε ρ : ℝ} (rp : 0 < ρ) (hp : 0 ≤ H) (ep : 0 ≤ ε) :
    ∃ s > (0:ℝ), ∀ {q L M : S → ℝ} {u : Fin n → S → ℝ} {W Z T J : ℝ},
      Primary N A q L M u W Z T J → 1 ≤ W → (∀ i j, 0 < u i j) → J ≤ T → T ≤ s →
      ∃ z : F → ℝ, (∀ j, ∃ i, z j = totals A F (u i) j) ∧
        (∀ i j, totals A F (u i) j ≤ z j) ∧
        (∀ j, z j + (J+ε*T) ≤ 1) ∧ ∀ j, 2*(H*T)+(z j+(J+ε*T)) ≤ ρ := by
  let C : ℝ := 2*H+(A.card+1+ε)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨(min 1 ρ)/C,div_pos (lt_min one_pos rp) cp,?_⟩
  intro q L M u W Z T J p wp up jt ts
  obtain ⟨z,r,m,g⟩ := peakTotals p wp up F
  have b := (le_div_iff₀ cp).mp ts
  have a (j) : 2*(H*T)+(z j+(J+ε*T)) ≤ min 1 ρ := by
    unfold C at b
    linarith only [g j,jt,b]
  exact ⟨z,r,m,fun j => (le_add_of_nonneg_left (by have := p.tp; positivity)).trans
    ((a j).trans (min_le_left _ _)),fun j => (a j).trans (min_le_right _ _)⟩

end SpatialBarrier.Entry

end


/-! ### ChartBridgeLinkSetup (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


open Equiv FinLaw Selection
variable [NeZero n]
variable {κ s ρ' W' U' : ℝ} {m' : ℕ} {η X₀ ε b : ℝ}
    {w₀ z₀ : ℝ} {V₀ Z₀ : E → ℝ} {C X₁ K₀ D₀ θ : ℝ}


def PatchData.NonexactSetup (q L : S → ℝ) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (X D H V B' R Dmin Bstar c θ : ℝ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ bmin pmin : ℝ, 0 < bmin ∧ 0 < pmin ∧
    ∀ (K B P : ℝ) (kp : 0 < K) (big : K < B) (pp : 0 < P), bmin ≤ B → pmin ≤ P →
    ∀ A' : ℝ, 0 ≤ A' → ∀ (ρ' W' : ℝ) (m' : ℕ), 0 < ρ' → 1 ≤ W' →
    ∀ R' C' E' c₀ Bcorr : ℝ, 0 < c₀ → 0 ≤ Bcorr →
    ∃ τ KJ : ℝ, 0 < τ ∧ 0 ≤ KJ ∧
    ∀ (κ s U' : ℝ) (χ : (S → ℝ) → ℝ), let W := d.selection e p r kp big pp χ
    ∀ (reg : W.Regular U) (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
      (δ w₀ z₀ T J : ℝ), 0 < δ → δ ≤ 1 → 1 ≤ w₀ → T ≤ τ → Dmin*J ≤ T →
      Primary N A q L M u w₀ z₀ T J →
      (∀ σ : Perm (Fin n), W.Prepared reg (u ∘ σ) (fun i => hu (σ i))
        (fun i => up (σ i)) q L I T J R V A' X R' C' E' B') →
      (∀ σ : Perm (Fin n), W.PlateauData U q M κ s G I X D H ρ' W' U' m' δ (u ∘ σ)) →
      W.Nonexact reg u hu up G I δ M m T J V c θ ε Bstar c₀ Bcorr KJ

set_option maxHeartbeats 4000000 in
theorem PatchData.nonexactSetup {pathY : A → F → ℕ} (hq : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (p k))
    (path : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (pathY a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (g : ValidPrice G X D H Z) (I : Finset (Fin n))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    (hp : 0 ≤ H) (vp : 1 ≤ V) (wt : 0 ≤ B')
    {R₀ : ℝ} (r₀ : 0 ≤ R₀) (cp : 0 < c) (th : 0 < θ) :
    ∃ R Dmin Bstar : ℝ, R₀ ≤ R ∧ 1 ≤ Dmin ∧ 0 ≤ Bstar ∧
      d.NonexactSetup e p r q L G I X D H V B' R Dmin Bstar c θ := by
  classical
  obtain ⟨ρ,Y,Y',rp,_,_,law⟩ := N.arrowLaw (PatchColumns N A F e) g
  obtain ⟨U₀,peak⟩ := (N.peakLate A M).exists
  obtain ⟨η,X₀,B₀,ctrl⟩ := hq.proxyControl e p r fam pick lp mp compact pos m
  obtain ⟨R,Dmin,tuned,dm,prices⟩ := d.bandPrices e p r hq fam pick path lp mp compact pos ub
    g I mark (show 0 ≤ max R₀ B₀ from le_max_of_le_left r₀)
  have tune := (le_max_right _ _).trans tuned
  obtain ⟨Yshare,_,floor⟩ := uniformShare fam p pick r compact pos
  let Y₀ := max Yshare B'
  have wb : B' ≤ Y₀ := le_max_right _ _
  have yp := wt.trans wb
  let C₀ := max (2*(8*X₀+4)) (B'*B₀)
  have cb : 2*(8*X₀+4) ≤ C₀ := le_max_left _ _
  have yb : B'*B₀ ≤ C₀ := le_max_right _ _
  have np := (mul_nonneg wt ctrl.2.2.1).trans yb
  have weight : B'*B₀ ≤ 2*C₀+1 := by linarith only [np,yb]
  let K₀ := max (22*V) (2*C₀)
  obtain ⟨D₀,dd,d₁,d₂,d₃⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop (X+(2*C₀+1)+Y*(2*C₀+1)+4*log V)).and
    ((eventually_ge_atTop (X+(2*C₀+1)+Y'*(2*C₀+1)+4*log V)).and
    (eventually_ge_atTop (X+2+C₀+4*log V))))).exists
  choose V₀ Z₀ nonneg link using fun a : N.highClasses A =>
    linkLaw (ι := PatchColumns N A F e) path compact pos ub m (highRoot a) e I mp yp
  obtain ⟨Bstar,bs,base⟩ := finiteEnvelope (fun a : N.highClasses A =>
    baseCost N A (highRoot a) (Z₀ a) V K₀ D₀)
  obtain ⟨γ,γp,γs⟩ := shrinkRate cp E
  obtain ⟨σ,σp,σs⟩ := shrinkRate th E
  obtain ⟨q₀,ξ₀,qp,xp,room⟩ := proxyRoom γp peak.1 n
  refine ⟨R,Dmin,Bstar,(le_max_left _ _).trans tuned,dm,bs,?_⟩
  intro ε ep eu
  obtain ⟨bmin,pmin,bp,pm,budget⟩ := d.probeBudget q₀ V ep
  refine ⟨bmin,pmin,bp,pm,?_⟩
  intro K B P kp big pp bl pl A' ap ρ' W' m' rp' wp' R' C' E' c₀ Bcorr c₀p bc
  obtain ⟨ξ₁,C,p₁,nc,band⟩ := prices V A' vp ap
  obtain ⟨ξ₂,p₂,mass⟩ := massTuning A' B' V
  obtain ⟨X₁,xn,osc⟩ := d.choiceLate e p r kp big pp (G := G) (I := I) wp' rp'
    (zero_le_one.trans vp) m' D
  obtain ⟨ξ₃,p₃,tiny⟩ := shrinkTerms
    (fun (a : N.highClasses A) j => (X₁*(10*Z₀ a j)*(1*(1+|log ε⁻¹|)+2))^2) σp
  obtain ⟨KJ,kj,kcost⟩ := finiteEnvelope (fun a : N.highClasses A =>
    2*(n*(U₀*V^2*Y₀)*stepCharge D R' E' C' B')+fluctCost N A (highRoot a) (V₀ a) (Z₀ a) K₀ C ε)
  obtain ⟨ξ₄,p₄,window⟩ := PriceBand.window vp c₀p bc
  obtain ⟨ξ₅,p₅,peaks⟩ := Entry.smallPeaks (n:=n) N A F rp (zero_le_one.trans vp) ep.le
  refine ⟨min ξ₀ (min ξ₁ (min ξ₂ (min ξ₃ (min ξ₄ (min ξ₅ η))))),KJ,
    lt_min xp (lt_min p₁ (lt_min p₂ (lt_min p₃ (lt_min p₄ (lt_min p₅ ctrl.1))))),kj,?_⟩
  intro κ s U' χ W reg u hu up δ w₀ z₀ T J dp du wp ts jt primary pre plat
  simp only [le_min_iff] at ts
  obtain ⟨t₀,t₁,t₂,t₃,t₄,t₅,tη⟩ := ts
  have tp := primary.tp
  have jp := primary.jp
  have jT := (le_mul_of_one_le_left jp dm).trans jt
  have bx : Nonempty β := by
    by_contra ne
    let : IsEmpty β := not_nonempty_iff.mp ne
    have b := (reg.patch _ (hu 0)).2.1
    simp at b
  let a₀ : Fin n → β := fun _ => Classical.choice bx
  have bd := band K B P kp big pp χ reg u hu up a₀ T J δ R' C' E' B' tp t₁ jp jt dp primary.dist pre
  obtain ⟨late,l,w⟩ := window T tp t₄
  obtain ⟨low,high,cap⟩ := bd.finalBounds vp tp dp late l (w δ dp du)
  have reserve := W.reserveMean_nonneg reg hu up g I δ (fun ν => (pre ν).small)
  have ex := W.exchangePos reg u hu G I δ (fun ν => (plat ν).lines)
  obtain ⟨z,rep,xz,sz,near⟩ := peaks primary wp up jT t₅
  refine ⟨low,high,cap,reserve,ex,z,rep,xz,sz,?_⟩
  have member := osc χ reg u hu δ T J C dp tp late bd (fun ν => (plat ν).floor) (fun ν => (plat ν).lines)
  have share (ν : Perm (Fin n)) (k j) : 1 ≤ Y₀*W.prob k (u (ν k)) j := by
    obtain ⟨ps,_,s⟩ := floor (e k) _ (hu (ν k)) j
    exact s.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ps.le)
  obtain ⟨load,ka⟩ := mass T tp t₂
  intro a root b gain rest bpos bu highSrc price
  have cost := (add_le_add (mul_le_mul_of_nonneg_right (base a) bpos.le) (le_refl gain)).trans price
  have pay := d.payUpper e p r kp big pp (up := up) rfl g hp dp law peak ctrl pre plat primary wp bd
    a₀ root (link a) (nonneg a) z gain rest tη late qp ap np yp wt vp nc xn σp.le
    share weight wb load ka (room T t₀) ep eu bpos bu cb tune
    (fun a i => (budget B P bl pl (a i.1) i.2.val).1)
    (fun a i => (budget B P bl pl (a i.1) i.2.val).2)
    rep sz near highSrc (fun j _ => tiny T tp t₃ a j) member
    (le_max_left _ _) (le_max_right _ _) dd d₁ d₂ d₃ cost
  rw [classFalse]
  exact relaxRate jp reserve ex (γs (N.linkHigh A root)) (σs (N.linkHigh A root)) (kcost a) pay

end SpatialBarrier.Network

end


/-! ### ScaledAssembly (Part20) -/


section

open Filter Topology Set Real Equiv
namespace SpatialBarrier.Network
open FinLaw SpatialBarrier.Frame Entry Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q : S → ℝ} {m : ℕ} {κ : ℝ}
    (d : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {X D H Z ρ W B₀ V : ℝ}

variable [NeZero n]


variable {I : Finset (Fin n)} {w₀ z₀ Hfee Bcorr c η a stepC R₁ A' R' E' B' ε Bstar c₀ b Dmin : ℝ}

def Selection.UpperReady {U : Set (S → ℝ)} {e : Fin n ≃ ↥F}
    (S₀ : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (reg : S₀.Regular U) (q L : S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (κ X D H w₀ z₀ R₁ V A' R' stepC E' B' c η ε Bstar c₀ b Dmin : ℝ) (m : ℕ) : Prop :=
  ∀ ρ W : ℝ, ∀ R : ℕ, 0 < ρ → 1 ≤ W →
  ∃ τ KJ : ℝ, 0 < τ ∧ 0 ≤ KJ ∧
    ∀ (s B₀ : ℝ) (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
      (δ T J : ℝ), 0 < δ → δ ≤ 1 → T ≤ τ → Dmin*J ≤ T →
      Primary N A q L S₀.cap u w₀ z₀ T J →
      (∀ σ : Perm (Fin n), S₀.Prepared reg (u ∘ σ) (fun i => hu (σ i))
        (fun i => up (σ i)) q L I T J R₁ V A' X R' stepC E' B') →
      (∀ σ : Perm (Fin n), S₀.PlateauData U q S₀.cap κ s G I X D H ρ W B₀ R δ (u ∘ σ)) →
      S₀.Nonexact reg u hu up G I δ S₀.cap m T J V c η ε Bstar c₀ b KJ

set_option maxHeartbeats 2200000 in
theorem PatchData.scaledAssembly
    (reg : (d.selection e p r kp big pp (fun _ => 1)).Regular (residentBox A M κ))
    (wp : 1 ≤ w₀) (zp : 1 ≤ z₀) {ε₀ : ℝ} (ep : 0 < ε₀)
    (ready : ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ residentBox A M κ)
      (up : ∀ i j, 0 < u i j) (T J : ℝ),
      Primary N A q (fun _ => κ) (fun i => M i+2) u w₀ z₀ T J → T ≤ ε₀ → V*J ≤ T →
      ∀ σ : Perm (Fin n), (d.selection e p r kp big pp (fun _ => 1)).Prepared reg
        (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i))
          q (fun _ => κ) I T J R₁ V A' X R' stepC E' B')
    (upper : (d.selection e p r kp big pp (fun _ => 1)).UpperReady reg q (fun _ => κ)
      G I κ X D H w₀ z₀ R₁ V A' R' stepC E' B' c η ε Bstar c₀ b Dmin m)
    (branches : ∀ KJ : ℝ, ∀ y : N.highClasses A,
      ∃ s Y Csrc Ksrc : ℝ, 0 < s ∧ 1 ≤ Y ∧ 0 ≤ Csrc ∧ 0 ≤ Ksrc ∧
      (d.selection e p r kp big pp (fun _ => 1)).BranchEstimate reg q (fun _ => κ)
        G I w₀ z₀ R₁ V A' X R' stepC E' B' c η stepC Hfee Bcorr a ε Bstar c₀ b KJ m y s Y Csrc Ksrc)
    (pay : ∀ ρ W B₀ : ℝ, ∀ R : ℕ, 0 < ρ → 1 ≤ W → 0 ≤ B₀ →
      ∀ Csrc Ksrc : ℝ, 0 ≤ Csrc → 0 ≤ Ksrc →
      d.ScaledCost e p r kp big pp reg q G I X D H ρ W B₀ R V w₀ z₀ Hfee Bcorr c η a
        stepC Csrc Ksrc) :
    ScaledPlan d e p r kp big pp G I Hfee Entry.uniform q X D H := by
  classical
  unfold ScaledPlan
  extract_lets S₀ b₀
  intro ρ rp W wp' B₀ bp R
  obtain ⟨τ,KJ,tp,_,gain⟩ := upper ρ W R rp wp'
  obtain ⟨s,Y,Csrc,Ksrc,sp,yp,cp,kp',cases⟩ := trialFamily (branches KJ)
  obtain ⟨Z,zp',t,pt,tu,cost⟩ := pay ρ W B₀ R rp wp' bp Csrc Ksrc cp kp'
  let x := min t (min ε₀ (min τ s))
  have xp : 0 < x := by unfold x; positivity
  have xu := (min_le_left t (min ε₀ (min τ s))).trans tu
  refine ⟨w₀,wp,z₀,zp,max Y (max V Dmin),yp.trans (le_max_left _ _),
    Z,zp',x,xp,xu,?_⟩
  intro δ dp dx z u up pl T J je prim jt tx data
  have hu : ∀ i, u i ∈ residentBox A M κ := interior_subset (data (Equiv.refl _)).mem
  have j {w : ℝ} (l : w ≤ max Y (max V Dmin)) := (mul_le_mul_of_nonneg_right l prim.jp).trans jt
  have sm := le_min_iff.mp ((le_min_iff.mp tx).2)
  have prep := ready u hu up T J prim sm.1 (j (le_max_of_le_right (le_max_left _ _)))
  have v := gain x B₀ u hu up δ T J dp (dx.trans xu) (le_min_iff.mp sm.2).1
    (j (le_max_of_le_right (le_max_right _ _))) prim prep data
  exact cost x xp (min_le_left _ _) δ dp dx z u up hu pl T J je prim tx data R₁ A' R' E' B'
    prep v.reserve v.exchange (fun y => cases y u hu up T J δ prim (le_min_iff.mp sm.2).2
      (j (le_max_left _ _)) dp prep v)

end SpatialBarrier.Network

end


/-! ### TraceHighAssignment (Part20) -/


section

open Real Set SpatialBarrier.Frame Equiv MeasureTheory Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Network

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ} {m n : ℕ}
    {e : Fin m ≃ ↥F} {p : ∀ k : F, E → k.val} {r : ∀ k : F, k.val}
    {U : Set (S → ℝ)}

def AssignmentCountBound (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (I : Finset (Fin m))
    (P : Finset (S → ℕ)) (V₀ Z₀ : ℝ)
    (d : PatchData N A F M n U β) (χ : (S → ℝ) → ℝ) : Prop :=
    ∃ W : ℝ, 1 ≤ W ∧ ∃ (G : (Fin m → ℝ) → ℝ) (X D V U' ρ B : ℝ), ValidPrice G X D V U' ∧
      0 ≤ V ∧ G 0 = 0 ∧ 0 < ρ ∧ 1 ≤ B ∧
      (∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin m) →
        (∑ i, x i) ≤ G x ∧
        ∀ (u : S → ℝ) (Z : ℝ), (∀ j, 0 < u j) →
        (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
        (∀ j ∈ A, u j ≤ ρ) → N.dissipation u q ≤ Z →
        (∀ k : F, ∃ j ∈ k.val, TwoWay V₀ Z (u j.val) (x (e.symm k))) →
        ∀ i ∈ donors A F, B*Z < u i →
        ∀ w : S → ℝ, (∀ j, j ∉ A → 0 < w j) → (∀ j, j ∉ A → w j < M j) →
        ∀ (a : ℕ) (ξ : S → ℝ), (∑ k : F, ScaleData.slopeField G (e.symm k) x *
          fderiv ℝ (fun y => N.faceYield A F y M a i k) w ξ) = 0) ∧
      ∃ C K₀ S' : ℝ, 1 ≤ C ∧ 0 < K₀ ∧ 1 ≤ S' ∧
      ∀ K B' P' : ℝ, ∀ (kp : 0 < K) (big : K < B') (pp : 0 < P'), K₀ ≤ K →
      let D' := d.selection e p r kp big pp χ
      ∃ h : D'.Regular U, ∀ H₀ : ℝ, 1 ≤ H₀ → ∃ ε C' : ℝ, 0 < ε ∧ 0 ≤ C' ∧
      ∀ y ∈ P, ∀ (u : Fin m → S → ℝ) (T J Z δ : ℝ),
        ∀ (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
        (∀ i j, j ∉ A → L j ≤ u i j) → (∀ i, u i ≤ M) →
        (∀ i, N.dissipation (u i) q ≤ J) →
        0 < T → T ≤ ε → 0 < Z → Z ≤ T^2 → 0 ≤ J → S'*J ≤ T → 0 < δ →
        (∀ b ∈ N.linkage A y, 2 ≤ ∑ i ∈ A, b i → ∀ j,
          C*J*T < monomial (missingPart A (u j)) b ∧ monomial (missingPart A (u j)) b ≤ Z ∧
          Z ≤ H₀ * monomial (missingPart A (u j)) b) →
        (∀ i j k, |√(u i k)-√(u j k)| ≤ √J) →
        (∀ i, ∀ j ∈ A, W*u i j ≤ T) → (∃ i, ∃ j ∈ A, T ≤ Z₀*W*u i j) →
        0 ≤ (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∑ i,
          D'.rowAverage h (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G y i) + C'*J

variable [Nonempty (Fin m)]

set_option maxHeartbeats 600000 in
theorem Balanced.assignmentRows (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (p k)) (r : ∀ k : F, k.val)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (P : Finset (S → ℕ)) (s : ∀ y ∈ P, ∀ i, i ∉ A → y i = 0)
    (high : ∀ y ∈ P, 2 ≤ ∑ i ∈ A, y i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (d : PatchData N A F M n U β)
    (χ : (S → ℝ) → ℝ) (valid : ∀ x ∈ U, 0 ≤ χ x ∧ χ x ≤ 1 ∧ ContDiffAt ℝ ∞ χ x) (I : Finset (Fin m))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {V₀ Z₀ : ℝ} (vp : 1 ≤ V₀) (z₀ : 1 ≤ Z₀) :
    N.AssignmentCountBound e p r U q L M n I P V₀ Z₀ d χ := by
  have t := h.patchCount (e := e) (Ω := ℝ) fam pick r c leaf cut P s high
    lp mp compact pos ub d χ valid I mark vp z₀
  obtain ⟨W,wp,G,X,D,V,U',ρ,B,g,v,gz,ρp,bp,cancel,C,K₀,S',cp,kp₀,sp,b⟩ := t
  refine ⟨W,wp,G,X,D,V,U',ρ,B,g,v,gz,ρp,bp,cancel,C,K₀,S',cp,kp₀,sp,?_⟩
  intro K B' P' kp big pp room
  obtain ⟨d',a⟩ := b K B' P' kp big pp room
  refine ⟨d',?_⟩
  intro H₀ h₀
  obtain ⟨ε,C',ep,c'p,avg⟩ := a H₀ h₀
  refine ⟨ε,C',ep,c'p,?_⟩
  intro y hy u T J Z δ hu up low hi paid tp sm zp zt jp js dp large dist tube full
  let D' := d.selection e p r kp big pp χ
  refine D'.assignmentCount d' u hu up I δ g y ?_
  intro l a
  refine avg y hy u T J Z δ (fun _ => doubleLaw) (fun σ _ => l σ)
    (fun σ _ => a σ) (fun _ => id) hu up low hi paid tp sm zp zt jp js dp large
    dist tube full ?_ ?_ (fun _ => measurable_id) (fun _ => doubleSupport)
  · intro σ b'
    by_cases z : l σ = b' <;> simp [z]
  intro σ b'
  by_cases z : a σ = b' <;> simp [z]

end SpatialBarrier.Network

end


/-! ### TraceHighExactWork (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (d : D.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)

theorem exactWork {r : S → ℕ} {c η J C B : ℝ} {L : Fin n → ℝ}
    {v : (S → ℝ) → S → ℝ} {w : Fin n → F → ℝ}
    (signed : ∀ σ : Perm (Fin n), ∀ k, D.IndependentRow (u ∘ σ) G I δ k d
      (fun j => hu (σ j)) (fun j => up (σ j)) r (v (u (σ k))) c η (L k) J)
    (grouped : 0 ≤ (uniform (Perm (Fin n))).avg (fun σ => ∑ i,
      D.rowAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G r i) + C*J)
    (resident : 0 ≤ (uniform (Perm (Fin n))).avg (fun σ =>
      D.motionAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G
        (fun i => w (σ i) (e i))) + B*J) :
    0 ≤ (uniform (Perm (Fin n))).avg (fun σ =>
      D.driftCost d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) G I δ v +
      D.motionAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G
        (fun i => w (σ i) (e i))) +
      c*(uniform (Perm (Fin n))).avg (fun σ =>
        D.reserveCost d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) G I δ) +
      η*(uniform (Perm (Fin n))).avg (fun σ => D.exchangeCost d (u ∘ σ) (fun j => hu (σ j)) G I δ) +
      (C+B+∑ k, L k)*J := by
  have b := (uniform (Perm (Fin n))).mono (fun σ => D.sumIndependent d (u ∘ σ)
    (fun j => hu (σ j)) (fun j => up (σ j)) G I δ (v := v) (signed σ))
  rw [FinLaw.add,FinLaw.add,FinLaw.mul,FinLaw.add,FinLaw.mul,FinLaw.const] at b
  rw [FinLaw.add]
  linarith only [b,grouped,resident]

theorem zeroMotion :
    D.motionAverage d u hu up I δ G (fun _ => 0) = 0 := by
  simp only [motionAverage,mul_zero,Finset.sum_const_zero,FinLaw.const]

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighFlag (Part20) -/


section

open Real SpatialBarrier.Network.Selection
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {n : ℕ}
    {q L M : S → ℝ} {r : S → ℕ}

def LinkFlag (N : Network S E) (A : Finset S) (r : S → ℕ) (u : Fin n → S → ℝ)
    (J Z B D D' : ℝ) (full : Bool) : Prop :=
  (full = true → J ≤ Z ∧ ∀ j, ∀ x ∈ N.linkage A r,
    B*J < monomial (missingPart A (u j)) x ∧ monomial (missingPart A (u j)) x ≤ D*Z) ∧
  (full = false → Z ≤ D'*J ∧ ∀ j, ∀ x ∈ N.linkage A r, monomial (missingPart A (u j)) x ≤ D'*J)

theorem Balanced.exactFlag [Nonempty (Fin n)] (h : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (high : 2 ≤ ∑ i ∈ A, r i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H B : ℝ, 0 ≤ H → 1 ≤ B → ∃ D' : ℝ, 0 ≤ D' ∧
      ∀ (u : Fin n → S → ℝ) (W Z₀ T J Z C : ℝ),
      (∀ i j, 0 < u i j) → 1 ≤ W → Primary N A q L M u W Z₀ T J →
      Spread N A r u T J Z H C → ∃ full : Bool, N.LinkFlag A r u J Z B D D' full := by
  classical
  obtain ⟨K,kp,p⟩ := h.sampleLink lp mp r high
  have kn := one_pos.trans_le kp
  refine ⟨2*K,by positivity,?_⟩
  intro H B hp bp
  have bn := one_pos.trans_le bp
  let C₀ := K*(B+1)
  have cp : 0 < C₀ := by unfold C₀; positivity
  let D' := max (H*C₀) (K*(C₀+1))
  refine ⟨D',by unfold D'; positivity,?_⟩
  intro u W Z₀ T J Z C up wp z big
  let i := Classical.arbitrary (Fin n)
  have base := big r (memLinkage.mpr .refl) high i
  have small (i j) (b : j ∈ A) := (z.localBound wp up i j b).trans z.tu
  have a (j x) (b : x ∈ N.linkage A r) := p (u i) (u j) J (up i) (up j) (z.lo j)
    (fun t _ => z.hi j t) (small i) (small j) (z.paid j) (fun t _ => z.dist i j t) x (memLinkage.mp b)
  by_cases off : ∀ j, ∀ x ∈ N.linkage A r, B*J < monomial (missingPart A (u j)) x
  · have jz := (le_mul_of_one_le_left z.jp bp).trans
      ((off i r (memLinkage.mpr .refl)).le.trans base.2.1)
    refine ⟨true,fun _ => ⟨jz,?_⟩,fun e => Bool.noConfusion e⟩
    intro j x b
    exact ⟨off j x b,(a j x b).2.trans ((mul_le_mul_of_nonneg_left (add_le_add base.2.1 jz)
      kn.le).trans_eq (by ring))⟩
  push Not at off
  obtain ⟨j,x,b,lo⟩ := off
  have m : monomial (missingPart A (u i)) r ≤ C₀*J :=
    (a j x b).1.trans ((mul_le_mul_of_nonneg_left (add_le_add lo le_rfl) kn.le).trans_eq
      (by unfold C₀; ring))
  refine ⟨false,fun e => Bool.noConfusion e,fun _ => ⟨?_,?_⟩⟩
  · refine (base.2.2.trans (mul_le_mul_of_nonneg_left m hp)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) z.jp
  intro t y e
  refine (a t y e).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add m (le_refl J)) kn.le).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (le_max_right (H*C₀) (K*(C₀+1))) z.jp)

end SpatialBarrier.Network

end


/-! ### TraceHighCovered (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

def Grouped (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) (r : S → ℕ) (C J : ℝ) :=
  0 ≤ (uniform (Perm (Fin n))).avg (fun σ => ∑ i, D.rowAverage d (u ∘ σ)
    (fun j => hu (σ j)) (fun j => up (σ j)) I δ G r i) + C*J

def Moved (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) (r : S → ℕ) (C J : ℝ) :=
  0 ≤ (uniform (Perm (Fin n))).avg (fun σ =>
    D.motionAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G
      (fun i => N.linkMotion A F D.cap D.level r (u (σ i)) (e i))) + C*J

def Covered (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) (r : S → ℕ)
    (full : Bool) (c η K J : ℝ) :=
  0 ≤ D.classMean d u hu up G I δ r full + c*D.reserveMean d u hu up G I δ +
    η*D.exchangeMean d u hu G I δ + K*J

variable {D} {d : D.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j} {c K : ℝ}

theorem Covered.weaken {full : Bool} {c' K' : ℝ}
    (a : D.Covered d u hu up G I δ r full c η K J)
    (rp : 0 ≤ D.reserveMean d u hu up G I δ) (jp : 0 ≤ J)
    (cc : c ≤ c') (kk : K ≤ K') : D.Covered d u hu up G I δ r full c' η K' J :=
  a.trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right cc rp))
    le_rfl) (mul_le_mul_of_nonneg_right kk jp))

theorem Grouped.full {Y : Fin n → ℝ} (a : D.Grouped d u hu up G I δ r C J)
    (b : D.Moved d u hu up G I δ r B J)
    (signed : ∀ σ : Perm (Fin n), ∀ k, D.IndependentRow (u ∘ σ) G I δ k d
      (fun j => hu (σ j)) (fun j => up (σ j)) r (N.linkDrift A r (u (σ k))) 0 η (Y k) J) :
    D.Covered d u hu up G I δ r true 0 η (C+B+∑ k, Y k) J :=
  D.exactWork d u hu up G I δ (v := N.linkDrift A r)
    (w := fun j => N.linkMotion A F D.cap D.level r (u j)) signed a b

theorem Grouped.small {Y : Fin n → ℝ} (a : D.Grouped d u hu up G I δ r C J)
    (signed : ∀ σ : Perm (Fin n), ∀ k, D.IndependentRow (u ∘ σ) G I δ k d
      (fun j => hu (σ j)) (fun j => up (σ j)) r (N.upperDrift A r (u (σ k))) c η (Y k) J) :
    D.Covered d u hu up G I δ r false c η (C+0+∑ k, Y k) J := by
  refine D.exactWork d u hu up G I δ (v := N.upperDrift A r)
    (w := fun _ _ => 0) (B := 0) signed a ?_
  simp only [zeroMotion,FinLaw.const,zero_mul,add_zero,le_refl]

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighOrdered (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

variable {Y : A → F → ℕ} {W W' Z₀ H₀ S' B₀ : ℝ}


def Ordered (d : D.Regular U) (q L : S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (r : S → ℕ) (W Z₀ S' H₀ F₀ ε K : ℝ) :=
  ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j) (T J Z δ : ℝ),
    Primary N A q L D.cap u W Z₀ T J → T ≤ ε → S'*J ≤ T → 0 < Z → Z ≤ T^2 → 0 < δ →
    Spread N A r u T J Z H₀ F₀ → D.Grouped d u hu up G I δ r K J

theorem Ordered.rescale {D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {d : D.Regular U} {F₀ ε K : ℝ}
    (a : D.Ordered d q L G I r W Z₀ S' H₀ F₀ ε K) (wp : 1 ≤ W) (w' : 1 ≤ W') (fp : 0 ≤ F₀) :
    D.Ordered d q L G I r (W*W') Z₀ (S'*W') H₀ F₀ ε K := by
  intro u hu up T J Z δ b sm js zp _ dp large
  have z := b.slim w'
  refine a u hu up _ J (min Z ((T/W')^2)) δ z
    ((div_le_self b.tp.le w').trans sm) ?_ (lt_min zp (pow_pos z.tp _))
    (min_le_right _ _) dp (large.trim fp b wp w' up)
  rw [le_div_iff₀ (one_pos.trans_le w'),mul_right_comm]
  exact js

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighMotionWitness (Part20) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.linkMotionWitness (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) i (Y i))
    (up : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i < M i)
    (n : ℕ) (k : F) (nz : N.linkMotion A F M n r u k ≠ 0) :
    ∃ x ∈ N.linkage A r, 2 ≤ ∑ j ∈ A, x j ∧
      ∃ z ∈ A, 0 < x z ∧ ∀ j ∈ k.val, ReflTransGen (N.Transfer A) z j.val := by
  classical
  obtain ⟨i,mem,a⟩ : ∃ i : N.capableRow A F k, N.linked A r (unitCount i.val) ∧
      N.reachesGroup A F i.val k := by
    by_contra! no
    apply nz
    rw [linkMotion,yieldMotionCapable N c up ub]
    refine Finset.sum_eq_zero fun i _ => ?_
    have t : N.reachesGroup A F i.val k := (Finset.mem_filter.mp i.property).2
    rw [ite_eq_right (fun z => no i (memLinkage.mp z) t),zero_mul]
  let Reach := fun j => ∃ x ∈ N.linkage A r, 2 ≤ ∑ l ∈ A, x l ∧
    ∃ z ∈ A, 0 < x z ∧ ReflTransGen (N.Transfer A) z j
  have step (x) (b : N.linked A r x) (j) (v : 0 < x j) :
      Reach j ∨ N.linked A r (unitCount j) := by
    by_cases d : 2 ≤ ∑ l ∈ A, x l
    · have m : j ∈ A := by
        by_contra out
        exact v.ne' (b.support s j out)
      exact .inl ⟨x,memLinkage.mpr b,d,j,m,v,.refl⟩
    exact .inr ((lowUnit (b.support s) d v) ▸ b)
  have follow (j) (path : ReflTransGen (N.route A (donors A F)) i.val j) :
      Reach j ∨ N.linked A r (unitCount j) := by
    induction path with
    | refl => exact .inr mem
    | @tail j l _ t ih =>
      rcases ih with ⟨x,m,d,z,c,w,r'⟩|link
      · exact .inl ⟨x,m,d,z,c,w,r'.trans (routeTransfer (.single t))⟩
      rcases t with rfl|⟨_,e',u',v⟩
      · exact .inr link
      exact step _ (link.tail ⟨e',u',rfl⟩) _ v
  obtain ⟨j,b,path⟩ := a
  rcases follow j.val path with ⟨x,m,d,z,c,w,r'⟩|link
  · exact ⟨x,m,d,z,c,w,fun l b' => r'.trans
      (terminalTransfer (fam.1 _ k.property) j l b b')⟩
  have sm : ¬ 2 ≤ ∑ l ∈ A, unitCount j.val l := by
    simp [unitCount,Pi.single_apply,j.property]
  obtain ⟨z,m,_,e'⟩ := h.lowDonor fam cut s high free link sm
  have v := (Finset.mem_filter.mp m).2 k j b
  have b' := congrFun e' j.val
  simp [unitCount,v] at b'

end SpatialBarrier.Network

end


/-! ### TraceHighMotionFloor (Part20) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.linkMotionFloor (h : N.Balanced q) {L : S → ℝ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) i (Y i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : S → ℝ) (T J Z H : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ 1 → N.dissipation u q ≤ J → 0 ≤ H →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T ≤ monomial (missingPart A u) a ∧
        Z ≤ H*monomial (missingPart A u) a) →
      ∀ v : S → ℝ, (∀ i, i ∉ A → 0 < v i) → (∀ i, i ∉ A → v i < M i) →
      ∀ (n : ℕ) (k : F), N.linkMotion A F M n r v k ≠ 0 →
        ∀ j ∈ k.val, Z ≤ H*C*T*u j.val := by
  obtain ⟨K,kp,g⟩ := N.transferUniform h.1 lp mp
  refine ⟨2*K,by linarith only [kp],?_⟩
  intro u T J Z H up low ub tube tp tu paid hp large v vp vm n k nz j mj
  obtain ⟨a,m,d,z,b,y,path⟩ := h.linkMotionWitness fam cut s high free c vp vm n k nz
  have sm (i) (b : i ∈ A) := (tube i b).trans tu
  have t := g u J up low ub sm paid _ b _ j.property (path j mj)
  have f := spareFactor up sm tube d b y
  have w := large a m d
  have q' : monomial (missingPart A u) a ≤ 2*K*T*u j.val := by
    linarith only [f,w.1,mul_le_mul_of_nonneg_right t tp]
  exact w.2.trans ((mul_le_mul_of_nonneg_left q' hp).trans_eq (by ring))

end SpatialBarrier.Network

end


/-! ### TraceHighMotionSize (Part20) -/


section

open Real Set Filter Topology SpatialBarrier.Entry
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L u : S → ℝ} {Y : A → F → ℕ} {r : S → ℕ}
    {U : Set (S → ℝ)}

theorem Balanced.motionVelocity (h : N.Balanced q)
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, (∀ j, 0 < u j) →
      ∀ (J Z : ℝ) (b : S → ℝ), N.dissipation u q ≤ J → 0 ≤ Z →
      (∀ i ∈ donors A F, |b i| ≤ Z) → ∀ k, |N.yieldMotion A F M n u b k| ≤ C*Z*√J := by
  let f := fun p : S × ↥F => fun x => N.faceYield A F x M n p.1 p.2
  obtain ⟨K,kp,d⟩ := operatorFamily compact f (fun p x hx =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (faceSmooth (N := N) c (pos x hx) (ub x hx) n) p.1) p.2).of_le
      (by simp))
  obtain ⟨W,wp,v⟩ := compactField h compact
  refine ⟨(donors A F).card*(K*W),by positivity,?_⟩
  intro u hu up J Z b paid zp size k
  have field := (v u hu up).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt paid) wp)
  unfold yieldMotion
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have cost (i) (hi : i ∈ donors A F) :
      |b i * fderiv ℝ (fun y => N.faceYield A F y M n i k) u (N.field u)| ≤
        Z*(K*(W*√J)) := by
    rw [abs_mul]
    exact mul_le_mul (size i hi) ((d u hu _ (i,k)).trans
      (mul_le_mul_of_nonneg_left field kp)) (abs_nonneg _) zp
  exact (Finset.sum_le_sum cost).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; ring)

theorem Balanced.linkMotionSize (h : N.Balanced q)
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, (∀ j, 0 < u j) →
      ∀ (J Z D : ℝ) (r : S → ℕ), N.dissipation u q ≤ J → 0 ≤ Z → 0 ≤ D →
      (∀ i ∈ donors A F, unitCount i ∈ N.linkage A r → u i ≤ D*Z) →
      ∀ k, |N.linkMotion A F M n r u k| ≤ (C*D)*Z*√J := by
  classical
  obtain ⟨C,cp,d⟩ := h.motionVelocity c compact pos ub n
  refine ⟨C,cp,?_⟩
  intro u hu up J Z D r paid zp dp size k
  rw [mul_assoc C]
  refine d _ hu up J (D*Z) (fun i => if unitCount i ∈ N.linkage A r then u i else 0)
    paid (mul_nonneg dp zp) ?_ k
  intro i hi

  split
  next a => exact (abs_of_pos (up i)).trans_le (size i hi a)
  rw [abs_zero]
  exact mul_nonneg dp zp

end SpatialBarrier.Network

end


/-! ### TraceHighMotionJump (Part20) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

open MeasureTheory
variable [Fintype ι] {y : S → ℕ}

theorem Balanced.motionJump (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ)
    {G : (Fin m → ℝ) → ℝ} {X D V B : ℝ} (g : ValidPrice G X D V B) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧
      ∀ H A' : ℝ, 0 ≤ H → 0 ≤ A' → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J Z W v : ℝ) (i : Fin m),
      N.LinkDraw e o p r U q L M n u P a T J → 0 ≤ T → T ≤ ε → 0 ≤ J →
      (∀ j, R*T ≤ P.K j*a) → (∀ j, P.P j ≤ A') → a ≤ A'*T → 0 ≤ W → W*T ≤ A' →
      Z ≤ H*T*P.anchorInput a i → |v| ≤ H*√Z*√J →
      |(W*countSlope P G a i - W*ScaleData.slopeField G i (P.anchorInput a))*v| ≤ K*J := by
  obtain ⟨δ,R,δp,rp,w⟩ := h.liveDraw (o := o) (r := r) (U := U) (n := n) fam pick lp mp
  obtain ⟨B',_,weight⟩ := yieldRootBox c compact pos ub mp n
  refine ⟨δ,R,δp,rp,?_⟩
  intro H A' hp ap
  let S' := Fintype.card ι * B'^2 * max (A'^2) R
  let K := max (max H (√H)) (max A' (√S'))
  have l : H ≤ K := le_max_of_le_left (le_max_left _ _)
  have m' : √H ≤ K := le_max_of_le_left (le_max_right _ _)
  have b : A' ≤ K := le_max_of_le_right (le_max_left _ _)
  have k : √S' ≤ K := le_max_of_le_right (le_max_right _ _)
  have kp := hp.trans l
  have d := g.dp
  refine ⟨2*D*m*K^5,by positivity,?_⟩
  intro u P a T J Z W v i f tp sm jp cap amp scale wp wt floor size
  have active := w u P a T J f tp sm jp cap
  have weights (j) : √(P.w j) ≤ B' := by
    rw [f.rate j]
    exact (weight _ _ (f.donor j) _ (f.loc _)).1
  obtain ⟨p',h',b'⟩ := scaleCost P f.scale jp tp rp ap active weights amp scale
    (sqrt_le_iff.mp k).2
  have xp : P.anchorInput a ∈ positiveCone (Fin m) :=
    fun j => (P.pos j).trans_le (P.anchorLower f.scale j)
  have eq (z : ι → ℕ) : jumpPoint (P.anchorInput a) P.slot 0 (P.j a) z =
      jumpPoint P.x P.slot (P.z a) (P.j a) z := by
    simpa only [add_zero] using! P.anchorJump a 0 z
  have floor' := sqrt_le_sqrt floor
  rw [sqrt_mul (mul_nonneg hp tp),sqrt_mul hp] at floor'
  rw [← mul_sub,mul_right_comm,countSlope]
  simp_rw [← eq]
  exact g.exactJumpLoss _ P.slot _ _ xp p' i tp jp kp wp (wt.trans b) h' b'
    (floor'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right m' (sqrt_nonneg _)) (sqrt_nonneg _)))
    (size.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right l (sqrt_nonneg _)) (sqrt_nonneg _)))

end SpatialBarrier.Network

end


/-! ### TraceHighMotionPrice (Part20) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {m : ℕ} {G : (Fin m → ℝ) → ℝ} {X D V B T J Z H W A K : ℝ}

theorem motionSize (tp : 0 < T) (tu : T ≤ 1) (zt : Z ≤ T^2) (zp : 0 < Z)
    (hp : 0 ≤ H) {v : ℝ} (size : |v| ≤ H*Z*√J) :
    |v| ≤ H*√Z*√J ∧ |v| ≤ H*√(T*Z*J) := by
  have a := (sqrt_le_iff.mpr ⟨tp.le,zt⟩ : √Z ≤ T)
  have b := a.trans tu
  have z : Z ≤ √Z := (mul_self_sqrt zp.le).symm.trans_le
    (mul_le_of_le_one_left (sqrt_nonneg _) b)
  refine ⟨size.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left z hp) (sqrt_nonneg _)),size.trans ?_⟩
  have k : Z ≤ √(T*Z) := by
    rw [sqrt_mul tp.le]
    exact (mul_self_sqrt zp.le).symm.trans_le (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (z.trans a)) (sqrt_nonneg _))
  rw [sqrt_mul (mul_pos tp zp).le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k hp) (sqrt_nonneg _)

theorem motionPrice (g : ValidPrice G X D V B) (i : Fin m)
    (x y : Fin m → ℝ) (xp : ∀ j, 0 < x j) (yp : ∀ j, 0 < y j) (small : x i ≤ 1)
    (tp : 0 < T) (jp : 0 ≤ J) (zp : 0 < Z) (hp : 1 ≤ H)
    (floorX : Z ≤ H*T*x i) (floorY : Z ≤ H*T*y i)
    (diff : ∀ j, |√(x j)-√(y j)| ≤ K * √J)
    (late : 1 ≤ -log T) (zt : Z ≤ T^2)
    {p q v δ : ℝ} (dp : 0 < δ) (ap : 0 ≤ A)
    (weight : |p-q| ≤ A*outerWeight δ (T*(-log T))*√(J/T))
    (size : |q| ≤ A*outerWeight δ (T*(-log T))) (rate : |v| ≤ H*√(T*Z*J))
    (wk : H ≤ W) (price : X+1 ≤ W) (variation : 2*D*m*K*√H ≤ W) :
    |(p*ScaleData.slopeField G i x - q*ScaleData.slopeField G i y)*v| ≤
      A*W*W*(1*(1+|log H|)+3)*J := by
  have p' := mul_pos tp (one_pos.trans_le late)
  have w₀ := outerBounds dp p'
  have hz : √Z ≤ 1*T := by
    rw [one_mul]
    exact sqrt_le_iff.mpr ⟨tp.le,zt⟩
  have lg : 1 ≤ log (H*T/Z) := by
    have a : T⁻¹ ≤ H*T/Z := by
      rw [← one_div,div_le_div_iff₀ tp zp,one_mul]
      exact zt.trans (by rw [sq,mul_assoc]; exact le_mul_of_one_le_left (by positivity) hp)
    exact (by rw [log_inv]; exact late : 1 ≤ log T⁻¹).trans (log_le_log (by positivity) a)
  have cover := (le_div_iff₀ p').mp w₀.2.1
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left rate (abs_nonneg _)).trans
    (linkCovarianceBound g i x y xp yp small tp jp zp (one_pos.trans_le hp) floorX floorY diff
      lg late hz zero_le_one w₀.1.le cover ap weight size (zero_le_one.trans (hp.trans wk))
      price variation (zero_le_one.trans hp) wk)

end SpatialBarrier.Network

end


/-! ### TraceHighMotionDraw (Part20) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

open MeasureTheory
variable [Fintype ι] {y : S → ℕ}

variable {α : Type*} [Fintype α]
open Filter
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem Balanced.motionDraw (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (I : Finset (Fin m))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val) :
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ (G : (Fin m → ℝ) → ℝ) (X D V B : ℝ), ValidPrice G X D V B →
    ∃ R S' : ℝ, 0 ≤ R ∧ 1 ≤ S' ∧
    ∀ H A' C : ℝ, 1 ≤ H → 0 ≤ A' → 1 ≤ C → ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
    ∀ (u v : Fin m → S → ℝ) (P Q : DrawTable m ι α) (T J Z δ : ℝ) (s : ι → Fin m),
      N.InBand e o p r U q L M n u P T J R H A' s →
      N.InBand e o p r U q L M n v Q T J R H A' s →
      0 < T → T ≤ ε → 0 ≤ J → S'*J ≤ T → 0 < δ → 0 < Z → Z ≤ T^2 →
      (∀ i j, |√(u i j)-√(v i j)| ≤ √J) →
      (∀ i, 0 < Q.z i) ∧ (∀ i, Q.z i ≤ T) ∧
      (∀ (x : S → ℝ), (∀ i, 0 < x i) → (∀ i j, |√(x j)-√(v i j)| ≤ √J) →
        ∀ k : F, ∃ j ∈ k.val, TwoWay V₀ J (x j.val) (Q.z (e.symm k))) ∧
      ∀ i b, |b| ≤ C*Z*√J →
        (∀ j ∈ (e i).val, Z ≤ C*T*u i j.val) → (∀ j ∈ (e i).val, Z ≤ C*T*v i j.val) →
        |(P.W G I ν δ*countSlope P.active G P.a i -
          Q.W G I ν δ*ScaleData.slopeField G i Q.z)*b| ≤ K*J := by
  obtain ⟨V₀,vp,rep⟩ := drawRepresentative (o := o) (r := r) (n := n) fam pick compact pos
  refine ⟨V₀,vp,?_⟩
  intro G X D V B g
  obtain ⟨ε,R₁,ep,r₁,jump⟩ := h.motionJump (o := o) (r := r) fam pick c lp mp compact pos ub n g
  obtain ⟨δ₀,R₂,K₀,dp₀,_,_,variation⟩ := h.drawVariation (o := o) (r := r)
    fam pick c lp mp compact pos ub n
  obtain ⟨R,S',rr,sp,table⟩ := h.tablePrices (o := o) (r := r) (α := α)
    fam pick c lp mp compact pos ub n g supp I mark (r₁.trans (le_max_left R₁ R₂))
  have rp : 0 ≤ R := r₁.trans ((le_max_left _ _).trans rr)
  refine ⟨R,S',rp,sp,?_⟩
  intro H A' C hp ap cp
  obtain ⟨δ₁,Aw,dp₁,aw,t⟩ := table H A' hp ap
  obtain ⟨K,kp,j⟩ := jump C (max A' (4*H)) (zero_le_one.trans cp) (ap.trans (le_max_left _ _))
  let Bw := max C (max (X+1) (2*D*m*K₀*√C))
  have k : C ≤ Bw := le_max_left _ _
  have q' : X+1 ≤ Bw := le_max_of_le_right (le_max_left _ _)
  have f : 2*D*m*K₀*√C ≤ Bw := le_max_of_le_right (le_max_right _ _)
  have bw := zero_le_one.trans (cp.trans k)
  refine ⟨min ε (min δ₀ δ₁),K+Aw*Bw*Bw*(1*(1+|log C|)+3),
    lt_min ep (lt_min dp₀ dp₁),by positivity,?_⟩
  intro u v P Q T J Z δ s a b tp sm jp js dp zp zt dist
  obtain ⟨a₁,a₂⟩ := le_min_iff.mp sm
  obtain ⟨a₃,a₄⟩ := le_min_iff.mp a₂
  obtain ⟨late,hP,x,_,wt⟩ := t u P T J δ s a tp a₄ jp js dp
  obtain ⟨_,p',y,size,_⟩ := t v Q T J δ s b tp a₄ jp js dp
  have tu := (log_nonpos_iff tp.le).mp (by linarith only [late])
  obtain ⟨xp,xm,_⟩ := rep _ _ _ _ _ _ _ _ hP jp x.budget x.upper
  obtain ⟨yp,ym,w⟩ := rep _ _ _ _ _ _ _ _ p' jp y.budget y.upper
  refine ⟨yp,ym,w,?_⟩
  intro i z size' zx zy
  have lift {a : Fin m → S → ℝ} {S' : ScaleData m ι} {d : ℝ}
      (h' : N.LinkDraw e o p r U q L M n a S' d T J)
      (z' : ∀ j ∈ (e i).val, Z ≤ C*T*a i j.val) : Z ≤ C*T*S'.anchorInput d i := by
    obtain ⟨l,m',b'⟩ := h'.base fam pick i
    exact (z' l m').trans (mul_le_mul_of_nonneg_left (b'.trans (S'.anchorLower h'.scale i))
      (mul_nonneg (zero_le_one.trans cp) tp.le))
  have fx := lift hP zx
  have fy := lift p' zy
  have diff := variation _ _ _ _ _ _ _ _ hP p' (x.slots.trans y.slots.symm) tp.le a₃ jp
    (fun i => (mul_le_mul_of_nonneg_right (le_max_right _ _) tp.le).trans (x.cap i))
    (fun i => (mul_le_mul_of_nonneg_right (le_max_right _ _) tp.le).trans (y.cap i)) dist
  obtain ⟨size₁,size₂⟩ := motionSize tp tu zt zp (zero_le_one.trans cp) size'
  have loss := j _ _ _ _ _ _ _ _ i hP tp.le a₁ jp
    (fun i => (mul_le_mul_of_nonneg_right (le_max_left _ _) tp.le).trans (x.cap i))
    x.amp x.scale x.wp x.wt fx size₁
  have stage := motionPrice g i _ _ xp yp ((xm i).trans tu) tp jp zp cp fx fy diff
    late zt dp aw (wt _ Q b dist) size size₂ k q' f
  rw [add_mul]
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add loss stage))
  apply le_of_eq
  congr 1
  unfold DrawTable.z
  ring

end SpatialBarrier.Network

end


/-! ### TraceHighMotionCancel (Part20) -/


section

open Real Set SpatialBarrier.Frame Filter Topology
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {m n : ℕ} {T J V₀ B ρ : ℝ}
    {e : Fin m ≃ ↥F} {G : (Fin m → ℝ) → ℝ}

def Motion (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (B J : ℝ) (v : F → ℝ) : Prop :=
  ∃ (c : S → ℝ) (w ξ : S → S → ℝ),
    (∀ i ∈ donors A F, c i ≠ 0 → B*J < u i ∧
      (∀ j, j ∉ A → 0 < w i j) ∧ (∀ j, j ∉ A → w i j < M j)) ∧
    ∀ k, v k = ∑ i ∈ donors A F,
      c i * fderiv ℝ (fun y => N.faceYield A F y M n i k) (w i) (ξ i)

def PriceCancellation (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (G : (Fin m → ℝ) → ℝ) (q L M : S → ℝ) (V₀ B ρ : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin m) →
        (∑ i, x i) ≤ G x ∧
        ∀ (u : S → ℝ) (Z : ℝ), (∀ j, 0 < u j) →
        (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
        (∀ j ∈ A, u j ≤ ρ) → N.dissipation u q ≤ Z →
        (∀ k : F, ∃ j ∈ k.val, TwoWay V₀ Z (u j.val) (x (e.symm k))) →
        ∀ i ∈ donors A F, B*Z < u i →
        ∀ w : S → ℝ, (∀ j, j ∉ A → 0 < w j) → (∀ j, j ∉ A → w j < M j) →
        ∀ (a : ℕ) (ξ : S → ℝ), (∑ k : F, ScaleData.slopeField G (e.symm k) x *
          fderiv ℝ (fun y => N.faceYield A F y M a i k) w ξ) = 0

theorem PriceCancellation.motion [Nonempty (Fin m)] (sel : N.PriceCancellation e G q L M V₀ B ρ) (rp : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : S → ℝ) (T J : ℝ) (v : F → ℝ) (n : ℕ),
    (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
    (∀ i ∈ A, u i ≤ T) → T ≤ ε → N.dissipation u q ≤ J → N.Motion A F u M n B J v →
    ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → (∀ i, x i ≤ T) →
      (∀ k : F, ∃ j ∈ k.val, TwoWay V₀ J (u j.val) (x (e.symm k))) →
      ∑ i, ScaleData.slopeField G i x * v (e i) = 0 := by
  obtain ⟨δ,dp,test⟩ := Metric.eventually_nhds_iff.mp sel
  refine ⟨min ρ (δ/2),lt_min rp (half_pos dp),?_⟩
  intro u T J v n up lo ub tube sm paid mot x xp xt rep
  obtain ⟨c,w,ξ,supp,f⟩ := mot
  have norm : ‖x‖ ≤ T := by
    have tp : 0 ≤ T := (xp (Classical.arbitrary (Fin m))).le.trans (xt _)
    exact (pi_norm_le_iff_of_nonneg tp).mpr fun i => by
      rw [Real.norm_eq_abs,abs_of_pos (xp i)]
      exact xt i
  have cancel := (test (y := x) (by rw [dist_zero_right]; exact norm.trans_lt ((sm.trans (min_le_right _ _)).trans_lt (half_lt_self dp))) xp).2
    u J up lo ub (fun i b => (tube i b).trans (sm.trans (min_le_left _ _))) paid rep
  simp_rw [f,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases z : c i = 0
  · simp [z]
  obtain ⟨b,vp,vm⟩ := supp i hi z
  have y := cancel i hi b (w i) vp vm n (ξ i)
  rw [← Equiv.sum_comp e] at y
  simp only [Equiv.symm_apply_apply] at y
  refine Eq.trans ?_ (show c i * _ = 0 from (congrArg (c i * ·) y).trans (mul_zero _))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end SpatialBarrier.Network

end


/-! ### TraceHighMotionInputs (Part20) -/


section

open Real Set Filter Topology SpatialBarrier.Entry
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L u : S → ℝ} {Y : A → F → ℕ} {r : S → ℕ}
    {U : Set (S → ℝ)}

theorem Balanced.linkMotionInputs (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) i (Y i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H D : ℝ, 0 ≤ H → 0 ≤ D → ∃ K : ℝ, 1 ≤ K ∧
    ∀ (m : ℕ) (u : Fin m → S → ℝ) (T J Z B : ℝ),
      (∀ j, u j ∈ U) → (∀ j i, 0 < u j i) → (∀ j i, i ∉ A → L i ≤ u j i) →
      (∀ j i, i ∉ A → u j i < M i) → (∀ j i, i ∈ A → u j i ≤ T) →
      0 ≤ T → T ≤ 1 → 0 ≤ Z → (∀ j, N.dissipation (u j) q ≤ J) →
      (∀ j x, x ∈ N.linkage A r → B*J < monomial (missingPart A (u j)) x ∧
          monomial (missingPart A (u j)) x ≤ D*Z) →
      (∀ j x, x ∈ N.linkage A r → 2 ≤ ∑ i ∈ A, x i → C*J*T ≤ monomial (missingPart A (u j)) x ∧
        Z ≤ H*monomial (missingPart A (u j)) x) →
      let v := fun j => N.linkMotion A F M n r (u j)
      (∀ j, N.Motion A F (u j) M n B J (v j)) ∧
      (∀ j k, |v j k| ≤ K*Z*√J) ∧
      (∀ j k, v j k ≠ 0 → ∀ i, ∀ a ∈ k.val, Z ≤ K*T*u i a.val) := by
  classical
  obtain ⟨C,cp,f⟩ := h.linkMotionFloor fam cut s high free c lp mp
  obtain ⟨W,_,w⟩ := h.linkMotionSize c compact pos ub n
  refine ⟨C,cp,?_⟩
  intro H D hp dp
  let K := max 1 (max (W*D) (H*C))
  have a : W*D ≤ K := le_max_of_le_right (le_max_left _ _)
  have b : H*C ≤ K := le_max_of_le_right (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  intro m u T J Z B hu up lo bound tube tp tu zp paid off large v
  have mass (j : Fin m) (i : S) (hi : i ∈ donors A F) (e : unitCount i ∈ N.linkage A r) :
      B*J < u j i ∧ u j i ≤ D*Z := by
    have p := off j _ e
    rwa [missingUnit _ (Finset.mem_filter.mp hi).1] at p
  refine ⟨?_,?_,?_⟩
  · intro j
    refine ⟨(fun i => if unitCount i ∈ N.linkage A r then u j i else 0),
      (fun _ => u j),(fun _ => N.field (u j)),?_,fun _ => rfl⟩
    intro i hi nz
    have e : unitCount i ∈ N.linkage A r := by
      by_contra no
      exact nz (ite_eq_right no)
    exact ⟨(mass j i hi e).1,fun i _ => up j i,bound j⟩
  · intro j k
    exact (w _ (hu j) (up j) J Z D r (paid j) zp dp (fun i hi e => (mass j i hi e).2) k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a zp) (sqrt_nonneg _))
  intro j k nz i x hx
  exact (f _ T J Z H (up i) (lo i) (ub _ (hu i)) (tube i) tp tu (paid i) hp (large i)
    (u j) (fun a _ => up j a) (bound j) n k nz x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b tp) (up _ _).le)

end SpatialBarrier.Network

end


/-! ### TraceHighMotionPaid (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

variable {Y : A → F → ℕ} {W W' Z₀ H₀ S' B₀ : ℝ}

def MotionControl (d : D.Regular U) (q L : S → ℝ) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (B₀ S' R H A' : ℝ) :=
  ∀ C : ℝ, 1 ≤ C → ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
  ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (T J Z δ : ℝ) (v : Fin n → F → ℝ),
    0 < T → T ≤ ε → 0 ≤ J → S'*J ≤ T → 0 < δ → 0 < Z → Z ≤ T^2 →
    (∀ i j k, |√(u i k)-√(u j k)| ≤ √J) →
    (∀ j, N.Motion A F (u j) D.cap D.level B₀ J (v j)) →
    (∀ j k, |v j k| ≤ C*Z*√J) →
    (∀ j k, v j k ≠ 0 → ∀ i, ∀ a ∈ k.val, Z ≤ C*T*u i a.val) →
    (∀ σ : Perm (Fin n), ∀ l a x, x ∈ scaleWindow →
      N.InBand e (fun i : PatchColumns N A F e => i.2.val)
        (fun i => D.pick (e i)) (fun i => D.root (e i)) U q L D.cap D.level (u ∘ σ)
        (D.sample (u ∘ σ) a x d (fun j => hu (σ j)) (fun j => up (σ j)) l)
        T J R H A' (fun i => i.1)) →
    0 ≤ (uniform (Perm (Fin n))).avg (fun σ =>
      D.motionAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G
        (fun i => v (σ i) (e i))) + K*J

set_option maxHeartbeats 700000 in
theorem motionPaid (d : D.Regular U) (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) i (Y i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ D.cap i)
    (move : D.MotionControl d q L G I B₀ S' R H A')
    {D' : ℝ} (hp : 0 ≤ H₀) (dp : 0 ≤ D')
    (L' X P C E' B κ : ℝ) (m : ℕ) :
    ∃ W ε K : ℝ, 1 ≤ W ∧ 0 < ε ∧ 0 ≤ K ∧
    ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
      (T J Z δ : ℝ),
      D.PaidSample d u hu up q L G I T J R H A' L' X P C E' B δ κ m →
      T ≤ ε → S'*J ≤ T → 0 < Z → Z ≤ T^2 →
      (∀ i j k, |√(u i k)-√(u j k)| ≤ √J) →
      Spread N A r u T J Z H₀ W →
      (∀ j, ∀ x ∈ N.linkage A r, B₀*J < monomial (missingPart A (u j)) x ∧
          monomial (missingPart A (u j)) x ≤ D'*Z) →
      D.Moved d u hu up G I δ r K J := by
  obtain ⟨W,wp,b⟩ := h.linkMotionInputs fam cut s high free c lp mp compact pos ub D.level
  obtain ⟨V,vp,t⟩ := b H₀ D' hp dp
  obtain ⟨ε,K,ep,kp,pay⟩ := move V vp
  refine ⟨W,ε,K,wp,ep,kp,?_⟩
  intro u hu up T J Z δ z sm js zp zt dist large off
  obtain ⟨mot,size,low⟩ := t n u T J Z B₀ hu up z.lo z.ub z.tube z.tp.le z.tu zp.le z.paid off
    (fun j x a d => ⟨(large x a d j).1.le,(large x a d j).2.2⟩)
  exact pay u hu up T J Z δ (fun j => N.linkMotion A F D.cap D.level r (u j))
    z.tp sm z.jp js z.dp zp zt dist mot size low (fun σ => (z.regular σ).band)

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighPaidPanel (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

theorem paidSample (d : D.Regular U)
    (g : ValidPrice G L' X Z' V) (vp : 0 ≤ Z') (kp : ∀ a i, 0 < (D.T a).K i)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k))
    (lp : ∀ i, i ∉ A → 0 < L i)
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    {W Z₀ : ℝ} (wp : 1 ≤ W) (I : Finset (Fin n))
    (hp : 1 ≤ H) (pp : 0 ≤ P) (cp : 0 ≤ C) (ep : 0 ≤ E') (bp : 0 ≤ B) (R A' : ℝ) :
    ∃ (ε κ : ℝ) (m : ℕ), 0 < ε ∧ 0 < κ ∧
    ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j) (T J δ : ℝ),
      Primary N A q L D.cap u W Z₀ T J → T ≤ ε → 0 < δ →
      (∀ σ : Perm (Fin n), D.Prepared d (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i))
        q L I T J R H A' L' P C E' B) →
      D.PaidSample d u hu up q L G I T J R H A' L' X P C E' B δ κ m := by
  obtain ⟨ε,κ,Y,m,ap,bp',_,f⟩ := D.exchangeLine I g vp kp fam pk lp compact pos
  have p := one_pos.trans_le hp
  refine ⟨ε/(2*H),κ,m,by positivity,bp',?_⟩
  intro u hu up T J δ z sm dp prep
  refine ⟨z.lo,z.ub,z.localBound wp up,z.tp,z.tu,dp,z.jp,hp,pp,cp,ep,bp,z.paid,prep,?_⟩
  intro σ
  refine (f (u ∘ σ) 0 δ d (fun i => hu (σ i)) (fun i => up (σ i))
    (fun i => z.lo (σ i)) le_rfl dp ?_).2
  intro l
  rw [translateZero]
  exact ((prep σ).upper l).trans_lt (by linarith only [ap,(le_div_iff₀ (by positivity : 0 < 2*H)).mp sm])

theorem chargePositive (lp : 0 ≤ L') (big : P < B) (kp : 0 < C) :
    0 ≤ L'+3-log (min 1 ((B-P)/C)) := by
  have t := log_nonpos (le_min zero_le_one (div_nonneg (sub_nonneg.mpr big.le) kp.le))
    (min_le_left _ _)
  linarith only [lp,t]

end SpatialBarrier.Network.Selection

end

/-! ### TraceHighFullRows (Part21) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

theorem fullRows (d : D.Regular U)
    (h : ∀ k, D.IndependentFull d q L r k G I L' X)
    {H₀ : ℝ} (hp : 0 < H₀) (ep : 0 < η)
    (high : 2 ≤ ∑ j ∈ A, r j)
    (R A' P C E' B κ : ℝ) (m : ℕ) :
    ∃ F₀ : ℝ, 1 ≤ F₀ ∧ ∃ Y : Fin n → ℝ,
    ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j) (T J Z δ : ℝ),
      D.PaidSample d u hu up q L G I T J R H A' L' X P C E' B δ κ m →
      0 < Z → Spread N A r u T J Z H₀ F₀ → J ≤ Z → (∀ j, ∀ x ∈ N.linkage A r, C*J < monomial (missingPart A (u j)) x) →
      ∀ (σ : Perm (Fin n)) (k : Fin n), D.IndependentRow (u ∘ σ) G I δ k d
        (fun i => hu (σ i)) (fun i => up (σ i)) r (N.linkDrift A r (u (σ k))) 0 η (Y k) J := by
  unfold IndependentFull at h
  choose F' K B' A fp kp bp ap f using h
  let M := 1+∑ i, F' i
  have nn (i) := zero_le_one.trans (fp i)
  have mn : 1 ≤ (1:ℝ) := le_rfl
  have cm : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nn i)
  let Y := fun k => signedFee (K k) (B' k) (H₀*F' k*H) (∑ i, (D.T i).curveMax X) η +
    A k*(H₀*F' k*H)*(2*signedLoss X P E' C B)
  refine ⟨M,mn.trans cm,Y,?_⟩
  intro u hu up T J Z δ z zp large jz off σ k
  have sub : F' k ≤ M :=
    (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (zero_le_one.trans mn))
  have p := large.weaken z.jp z.tp.le sub
  refine f k (u ∘ σ) T J Z H₀ H δ η κ P C E' B m
    (fun i => hu (σ i)) (fun i => up (σ i)) ?_
  intro l
  exact ⟨(fun i => hu (σ i)),(fun i => up (σ i)),z.lo (σ k),fun i a => (z.ub (σ k) i a).le,
    z.tube (σ k),z.tp.le,z.tu,z.dp,ep,zp,hp,one_pos.trans_le z.hp,z.pp,z.cp,z.ep,z.bp,
    z.paid (σ k),jz,(p r (memLinkage.mpr .refl) high (σ k)).2.1,
    fun x hx d => ⟨(p x hx d (σ k)).1.le,(p x hx d (σ k)).2.2⟩,
    off (σ k),fun _ => (z.regular σ).lower _,z.line σ k l,rfl,fun _ => (z.regular σ).step _⟩

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighSmallRows (Part21) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

theorem smallRows (d : D.Regular U)
    (h : ∀ k, D.IndependentSmall d q L r k G I L' X)
    {H₀ : ℝ} (hp : 0 < H₀) (ep : 0 < η)
    {D' C₀ U₀ Q : ℝ} (dn : 0 ≤ D') (floor : N.RecipientFloor A F q L D.cap r C₀ U₀)
    (qp : 0 < Q) (tune : ∀ i j, Q*H₀*C₀*H ≤ (D.T i).K j)
    (R A' P C E' B κ : ℝ) (m : ℕ) :
    ∃ F₀ : ℝ, 1 ≤ F₀ ∧ ∃ Y : Fin n → ℝ,
    ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j) (T J Z δ : ℝ),
      D.PaidSample d u hu up q L G I T J R H A' L' X P C E' B δ κ m →
      0 < Z → Spread N A r u T J Z H₀ F₀ → Z ≤ D'*J →
      ∀ (σ : Perm (Fin n)) (k : Fin n), D.IndependentRow (u ∘ σ) G I δ k d
        (fun i => hu (σ i)) (fun i => up (σ i)) r (N.upperDrift A r (u (σ k))) (U₀/Q) η (Y k) J := by
  unfold IndependentSmall at h
  choose F' K B' A fp kp bp ap f using h
  let M := C₀+∑ i, F' i
  have nn (i) := zero_le_one.trans (fp i)
  have mn : 1 ≤ (C₀:ℝ) := floor.1
  have cm : C₀ ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nn i)
  let Y := fun k => signedFee (K k) (B' k*A k*√D') (H₀*F' k*H) (∑ i, (D.T i).curveMax X) η +
    A k*(H₀*F' k*H)*(2*signedLoss X P E' C B)
  refine ⟨M,mn.trans cm,Y,?_⟩
  intro u hu up T J Z δ z zp large small σ k
  have sub : F' k ≤ M :=
    (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (zero_le_one.trans mn))
  have p := large.weaken z.jp z.tp.le sub
  refine f k C₀ U₀ floor (u ∘ σ) T J Z H₀ H δ η κ P C E' B D' m
    (fun i => hu (σ i)) (fun i => up (σ i)) ?_ ?_ (z.regular σ).small Q qp (fun i j => tune i ⟨k,j⟩)
  · intro l
    exact ⟨(fun i => hu (σ i)),(fun i => up (σ i)),z.lo (σ k),fun i a => (z.ub (σ k) i a).le,
      z.tube (σ k),z.tp.le,z.tu,z.dp,ep,zp,hp,one_pos.trans_le z.hp,z.pp,z.cp,z.ep,z.bp,
      z.paid (σ k),dn,small,
      fun x hx d => ⟨(p x hx d (σ k)).1.le,(p x hx d (σ k)).2.2,(p x hx d (σ k)).2.1⟩,
      fun _ => (z.regular σ).lower _,z.line σ k l,rfl,fun _ => (z.regular σ).step _⟩
  intro x hx dx
  exact (large.weaken z.jp z.tp.le cm x hx dx (σ k)).1.le

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighCoverFlag (Part21) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

variable {Y : A → F → ℕ} {W W' Z₀ H₀ S' B₀ : ℝ}


theorem coverFlag (d : D.Regular U) (g : ValidPrice G L' X Z' V)
    (high : 2 ≤ ∑ j ∈ A, r j)
    (full : ∀ k, D.IndependentFull d q L r k G I L' X)
    (small : ∀ k, D.IndependentSmall d q L r k G I L' X)
    {C₀ U₀ Q c D' : ℝ} (floor : N.RecipientFloor A F q L D.cap r C₀ U₀)
    (qp : 0 < Q) (tune : ∀ i j, Q*H₀*C₀*H ≤ (D.T i).K j)
    (cp : 0 ≤ c) (pay : U₀/Q ≤ c) (hp : 0 < H₀) (ep : 0 < η)
    (dn : 0 ≤ D') (R A' P C E' B κ : ℝ) (m : ℕ) (C₁ C₂ D₁ D₂ : ℝ) (off : C ≤ D₁) :
    ∃ F₀ K : ℝ, 1 ≤ F₀ ∧ 0 ≤ K ∧
    ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j) (T J Z δ : ℝ),
      D.PaidSample d u hu up q L G I T J R H A' L' X P C E' B δ κ m →
      0 < Z → Spread N A r u T J Z H₀ F₀ →
      D.Grouped d u hu up G I δ r C₁ J →
      ∀ flag, N.LinkFlag A r u J Z D₁ D₂ D' flag →
      (flag = true → D.Moved d u hu up G I δ r C₂ J) →
      D.Covered d u hu up G I δ r flag c η K J := by
  obtain ⟨A₁,a₁,Y₁,f⟩ := D.fullRows (H := H) d full hp ep high R A' P C E' B κ m
  obtain ⟨A₂,_,Y₂,b⟩ := D.smallRows d small hp ep dn floor qp tune R A' P C E' B κ m
  let K₁ := C₁+C₂+∑ k, Y₁ k
  let K₂ := C₁+0+∑ k, Y₂ k
  refine ⟨max A₁ A₂,max 0 (max K₁ K₂),a₁.trans (le_max_left _ _),le_max_left _ _,?_⟩
  intro u hu up T J Z δ z zp large group flag lab moved
  have res := D.reserveMean_nonneg d hu up g I δ (fun σ => (z.regular σ).small)
  cases flag with
  | true =>
    obtain ⟨jz,t⟩ := lab.1 rfl
    have rows := f u hu up T J Z δ z zp (large.weaken z.jp z.tp.le (le_max_left _ _))
      jz (fun j x a => (mul_le_mul_of_nonneg_right off z.jp).trans_lt (t j x a).1)
    exact (group.full (moved rfl) rows).weaken res z.jp cp
      (le_max_of_le_right (le_max_left K₁ K₂))
  | false =>
    have rows := b u hu up T J Z δ z zp (large.weaken z.jp z.tp.le (le_max_right _ _))
      (lab.2 rfl).1
    exact (group.small rows).weaken res z.jp pay (le_max_of_le_right (le_max_right K₁ K₂))

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighPlanEstimate (Part21) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

variable {Y : A → F → ℕ} {W W' Z₀ H₀ S' B₀ : ℝ}

def ExactEstimate (d : D.Regular U) (q L : S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (r : S → ℕ) (W Z₀ H₀ R H A' L' P C E' B c η t : ℝ) :=
  ∃ ε S' F₀ D' K : ℝ, 0 < ε ∧ 1 ≤ S' ∧ 1 ≤ F₀ ∧ 0 ≤ D' ∧ 0 ≤ K ∧
  ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (T J Z δ : ℝ), Primary N A q L D.cap u W Z₀ T J →
    T ≤ ε → S'*J ≤ T → 0 < Z → Z ≤ T^2 → 0 < δ →
    Spread N A r u T J Z H₀ F₀ →
    (∀ σ : Perm (Fin n), D.Prepared d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
      q L I T J R H A' L' P C E' B) →
    ∃ flag : Bool,
      (∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j) ∧
      (flag = true → ∀ j, ∀ x ∈ N.linkage A r, t*J < monomial (missingPart A (u j)) x) ∧
      (flag = false → ∀ j, ∀ x ∈ N.linkage A r, monomial (missingPart A (u j)) x ≤ D'*J) ∧
      D.Covered d u hu up G I δ r flag c η K J

set_option maxHeartbeats 1200000 in
theorem exactEstimate [Nonempty (Fin n)] (d : D.Regular U) (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) i (Y i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ D.cap i)
    (g : ValidPrice G L' X Z' V) (vp : 0 ≤ Z') (kp : ∀ a i, 0 < (D.T a).K i)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k))
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    (wp : 1 ≤ W) (hp : 1 ≤ H) (h₀ : 1 ≤ H₀) (pp : 0 ≤ P)
    (cp : 0 ≤ C) (yp : 0 ≤ E') (bp : 0 ≤ B)
    {C₀ U₀ Q a : ℝ} (floor : N.RecipientFloor A F q L D.cap r C₀ U₀)
    (qp : 0 < Q) (tune : ∀ i j, Q*H₀*C₀*H ≤ (D.T i).K j)
    (ap : 0 ≤ a) (pay : U₀/Q ≤ a) (ep : 0 < η)
    {S₀ F₀ ε K : ℝ} (ordered : D.Ordered d q L G I r W Z₀ S₀ H₀ F₀ ε K)
    (sm : 0 < ε) (fp : 1 ≤ F₀) (move : D.MotionControl d q L G I B₀ S' R H A')
    (t : ℝ) :
    D.ExactEstimate d q L G I r W Z₀ H₀ R H A' L' P C E' B a η t := by
  have posH := one_pos.trans_le h₀
  have off := D.paidSample (q := q) (Z₀ := Z₀) d g vp kp fam pk lp compact pos
    wp I hp pp cp yp bp R A'
  obtain ⟨ε₁,κ,m,e₁,_,line⟩ := off
  let b := max (max 1 t) (max C B₀)
  have b1 : 1 ≤ b := le_max_of_le_left (le_max_left _ _)
  have b2 : C ≤ b := le_max_of_le_right (le_max_left _ _)
  have b3 : B₀ ≤ b := le_max_of_le_right (le_max_right _ _)
  have b4 : t ≤ b := le_max_of_le_left (le_max_right _ _)
  obtain ⟨D₁,d₁,f⟩ := h.exactFlag (n := n) lp mp high
  obtain ⟨D₂,d₂,branch⟩ := f H₀ b posH.le b1
  obtain ⟨F₁,ε₂,K₁,f₁,e₂,_,motion⟩ := D.motionPaid d h fam cut s high free c lp mp
    compact pos ub move posH.le d₁ L' X P C E' B κ m
  have large (k) := D.independentFull h fam c cut s high free lp mp compact pos d k (pk (e k))
    slot donor g (mark k)
  have small (k) := D.independentSmall h fam c cut s high free lp mp compact pos d k (pk (e k))
    slot donor g (mark k)
  obtain ⟨F₂,K₂,_,k₂,payment⟩ := D.coverFlag d g high large small floor qp tune ap pay posH ep
    d₂ R A' P C E' B κ m K K₁ b D₁ b2
  refine ⟨min ε (min ε₁ ε₂),max 1 (max S₀ S'),max F₀ (max F₁ F₂),D₂,K₂,by positivity,
    le_max_left _ _,fp.trans (le_max_left _ _),d₂,k₂,?_⟩
  intro u hu up T J Z δ z ts js zp zt dp big prep
  obtain ⟨ts₀,ts'⟩ := le_min_iff.mp ts
  obtain ⟨ts₁,ts₂⟩ := le_min_iff.mp ts'
  have time := (mul_le_mul_of_nonneg_right (le_max_right 1 (max S₀ S')) z.jp).trans js
  have pr := line u hu up T J δ z ts₁ dp prep
  have ord := ordered u hu up T J Z δ z ts₀
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) z.jp).trans time) zp zt dp
    (big.weaken z.jp z.tp.le (le_max_left _ _))
  obtain ⟨flag,lab⟩ := branch u W Z₀ T J Z _ up wp z big
  refine ⟨flag,free,fun w j x mx => (mul_le_mul_of_nonneg_right b4 z.jp).trans_lt
    ((lab.1 w).2 j x mx).1,fun w => (lab.2 w).2,payment _ hu up T J Z δ pr zp
      (big.weaken z.jp z.tp.le (le_max_of_le_right (le_max_right _ _))) ord flag lab ?_⟩
  intro w
  refine motion _ hu up T J Z δ pr ts₂
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) z.jp).trans time) zp zt z.dist
    (big.weaken z.jp z.tp.le (le_max_of_le_right (le_max_left _ _))) ?_
  intro j x mx
  have h' := (lab.1 w).2 j x mx
  exact ⟨(mul_le_mul_of_nonneg_right b3 z.jp).trans_lt h'.1,h'.2⟩

end SpatialBarrier.Network.Selection

end


/-! ### SingletonCeiling (Part21) -/


section

open Real
namespace SpatialBarrier

variable {V I G : Type*} [Fintype V] [Fintype I] [Fintype G]
    {J : V ⊕ I → V ⊕ I → ℝ}

theorem StrongRates.singletonCeiling (h : StrongRates J) (v : V)
    (P : V ⊕ I → ℝ) {B : ℝ}
    (cap : ∀ i, P (.inl i) ≤ B)
    (harm : ∀ i, rateChange J P (.inr i) = 0) :
    ∀ i, P (.inr i) ≤ B := by
  have pos (a) : 0 ≤ boundaryMap J (fun j => B-P j) a := by
    cases a with
    | inl k => exact sub_nonneg.mpr (cap k)
    | inr i =>
      change 0 ≤ -rateChange J (fun j => B-P j) (.inr i)
      have eq : rateChange J (fun j => B-P j) (.inr i) = -rateChange J P (.inr i) := by
        unfold rateChange
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [eq,harm,neg_zero,neg_zero]
  exact fun i => sub_nonneg.mp (h.boundaryPositive v _ pos (.inr i))

theorem StrongRates.singletonFee (h : StrongRates J) (v : V)
    (P : V ⊕ I → ℝ) (X : G → ℝ) (w : I → G → ℝ) {T M : ℝ}
    (xp : ∀ k, 0 < X k) (wp : ∀ i k, 0 ≤ w i k)
    (val : ∀ i, P (.inr i) = -∑ k, w i k*log (X k))
    (cap : ∀ i, P (.inl i) ≤ T-log M)
    (harm : ∀ i, rateChange J P (.inr i) = 0)
    (i : I) {m : ℝ} (mp : 0 < m) (le : m ≤ M) :
    Correction.fee X (w i) T m = 0 := by
  have z := h.singletonCeiling v P cap harm i
  rw [val] at z
  have a := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_left (log_le_log (xp k) (le_add_of_nonneg_right mp.le)) (wp i k)
  unfold Correction.fee Correction.score
  apply switchLeft
  linarith only [a,z,log_le_log mp le]

end SpatialBarrier

end


/-! ### LinkFee (Part21) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E V I : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    [Fintype V] [Fintype I] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {q M u : S → ℝ} {r : S → ℕ}

theorem Balanced.linkFee {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (X : F → ℝ) (xp : ∀ k, 0 < X k)
    (f : V ⊕ I ≃ ↥(N.linkage A r)) (v : V)
    (hi : ∀ a, 2 ≤ ∑ j ∈ A, linkPoint f (.inl a) j)
    (lo : ∀ a, ¬ 2 ≤ ∑ j ∈ A, linkPoint f (.inr a) j)
    {T R : ℝ}
    (cost : ∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j →
      charge a (N.donorPrice A (donors A F) u M n (terminalBill A F (fun k => -log (X k)))) ≤
        T - log R) (i : S) (path : N.linked A r (unitCount i)) (b : i ∈ A)
    {m : ℝ} (mp : 0 < m) (small : m ≤ R) :
    Correction.fee X (N.faceYield A F u M n i) T m = 0 := by
  classical
  have link (j) : N.linked A r (linkPoint f j) := memLinkage.mp (f j).property
  choose a d z eq using fun j => h.lowDonor fam cut s high free (link (.inr j)) (lo j)
  let g := fun k => -log (X k)
  let P := N.donorPrice A (donors A F) u M n (terminalBill A F g)
  let H := (fun x => charge x P) ∘ linkPoint f
  have val (j) : H (.inr j) = -∑ k, N.faceYield A F u M n (a j) k * log (X k) := by
    change charge (linkPoint f (.inr j)) P = _
    rw [eq j,show charge (unitCount (a j)) P = P (a j) by
      simp [charge,unitCount,Pi.single_apply,ite_mul]]
    unfold P
    rw [yieldBill c p ub n g (a j) (d j)]
    simp only [g,mul_neg,Finset.sum_neg_distrib]
  have bound := (h.linkStrong f p).singletonFee v H X
    (fun j => N.faceYield A F u M n (a j)) xp
    (fun j k => (yieldSupport c p ub n (d j) k).1) val
    (fun j => cost _ (link (.inl j)) (hi j))
    (fun j => linkHarmonic c p ub n g f _ _ (d j) (z j) (eq j))
  obtain ⟨j,mj⟩ := f.surjective ⟨_,memLinkage.mpr path⟩
  have t : linkPoint f j = unitCount i := congrArg Subtype.val mj
  cases j with
  | inl j =>
    have y := hi j
    simp [t,unitCount,Pi.single_apply,b] at y
  | inr j =>
    have y := congrFun ((eq j).symm.trans t) i
    have e : a j = i := by
      by_contra ne
      simp [unitCount,Ne.symm ne] at y
    simpa only [e] using! bound j mp small

end SpatialBarrier.Network

end


/-! ### ExactLinkFee (Part21) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E V I : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    [Fintype V] [Fintype I] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {q L M : S → ℝ} {r : S → ℕ}

theorem Balanced.exactLinkFee {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k)
    (f : V ⊕ I ≃ ↥(N.linkage A r)) (v : V)
    (hi : ∀ a, 2 ≤ ∑ j ∈ A, linkPoint f (.inl a) j)
    (lo : ∀ a, ¬ 2 ≤ ∑ j ∈ A, linkPoint f (.inr a) j) :
    ∃ ε C B : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ B ∧
    ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ) (T J R H t : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ T) → 0 ≤ T → T ≤ ε → N.dissipation u q ≤ J →
      (∀ k, 0 < X k) → (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) →
      0 < H → C*J*T < R/H → B + log H ≤ t →
      (∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j → R/H ≤ monomial (missingPart A u) a) →
      ∀ i ∈ A, N.linked A r (unitCount i) → ∀ m, 0 < m → m ≤ R →
        Correction.fee X (N.faceYield A F u M n i) t m = 0 := by
  classical
  obtain ⟨δ,D,B,dp,dl,bp,bound⟩ := h.highCeiling fam c lp mp
  obtain ⟨ε,C,ep,cl,sep⟩ := h.highSeparation lp mp (zero_le_one.trans dl)
  let cost := fun a : S → ℕ => (∑ i, (a i : ℝ))*B
  have nn (a) (_ : a ∈ N.linkage A r) : 0 ≤ cost a :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) bp
  refine ⟨min δ ε,C,∑ a ∈ N.linkage A r, cost a,lt_min dp ep,dl.trans cl,
    Finset.sum_nonneg nn,?_⟩
  intro u n X T J R H t up l m tube tp sm paid xp b hp big late floor i y path w wp wr
  have supp (a) (g : N.linked A r a) (j) (e : 0 < a j) : j ∈ A :=
    Classical.byContradiction fun o => e.ne' (g.support s j o)
  have free (a) (g : N.linked A r a) (z : 2 ≤ ∑ j ∈ A, a j) (j) (e : 0 < a j) :=
    (sep u T J up l m tube (sm.trans (min_le_right _ _)) paid a z
      (big.trans_le (floor a g z)) j (supp a g j e) e).2
  refine h.linkFee fam c cut s high free (fun j _ => up j) m n X xp f v hi lo ?_ i path y wp wr
  intro a g z
  have jp := (N.entropyPositive h.1 up).trans paid
  have pr := wp.trans_le wr
  have large := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cl jp) tp).trans_lt
    (big.trans_le (floor a g z))
  have d := bound u n X T J up l m tube (sm.trans (min_le_left _ _)) paid xp b
    a z (supp a g) large 0 le_rfl
  simp only [add_zero] at d
  have e := log_le_log (div_pos pr hp) (floor a g z)
  rw [log_div pr.ne' hp.ne'] at e
  refine d.trans ?_
  have y' := Finset.single_le_sum nn (memLinkage.mpr g)
  change cost a - _ ≤ _
  linarith only [e,late,y']

end SpatialBarrier.Network

end


/-! ### LinkReach (Part21) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] {N : Network S E} {A : Finset S}
    {r : S → ℕ} {i j : S}

theorem linked.reach (path : N.linked A r (unitCount i))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (w : ReflTransGen (N.Transfer A) i j) (m : j ∈ A) :
    N.linked A r (unitCount j) ∨ ∃ a, N.linked A r a ∧ 2 ≤ ∑ k ∈ A, a k ∧
      ∃ l ∈ A, 0 < a l ∧ ReflTransGen (N.Transfer A) l j := by
  induction w with
  | refl => exact Or.inl path
  | @tail x y _ e ih =>
    obtain ⟨t,h⟩ := transferInside cut m e
    rcases ih t with z|⟨a,b,c,l,d,p,u⟩
    · rcases h with rfl|⟨k,s,p⟩
      · exact Or.inl z
      have g : N.linked A r (projection A (N.dst k)) := z.tail ⟨k,s,rfl⟩
      by_cases b : 2 ≤ ∑ j ∈ A, projection A (N.dst k) j
      · exact Or.inr ⟨_,g,b,y,m,p,.refl⟩
      rw [lowUnit (fun j o => by simp [projection,o]) b p] at g
      exact Or.inl g
    exact Or.inr ⟨a,b,c,l,d,p,u.tail e⟩

end SpatialBarrier.Network

end


/-! ### RouteFee (Part21) -/


section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ}

theorem Balanced.routeFee {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ) (T J R H t : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ T) → T ≤ ε → N.dissipation u q ≤ J →
      (∀ k, 0 < X k) → (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) →
      0 < H → C*J*T < R/H → log C + log H ≤ t →
      ∀ a : S → ℕ, 2 ≤ ∑ k ∈ A, a k → R/H ≤ monomial (missingPart A u) a →
      ∀ i ∈ A, 0 < a i → ∀ j ∈ donors A F, ReflTransGen (N.Transfer A) i j →
      ∀ m, 0 < m → m ≤ R → Correction.fee X (N.faceYield A F u M n j) t m = 0 := by
  classical
  let W := {b : S × S // b.1 ∈ A ∧ b.2 ∈ donors A F ∧ ReflTransGen (N.Transfer A) b.1 b.2}
  choose e B ep bp r using fun i : W =>
    h.routePrice fam c lp mp i.property.1 i.property.2.1 i.property.2.2
  obtain ⟨ε,d,w⟩ := Frame.commonSmall e ep
  let C := 1 + ∑ i, B i
  have p (i) := zero_le_one.trans (bp i)
  have z : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => p i)
  refine ⟨min ε 1,C,lt_min d one_pos,z,?_⟩
  intro u n X T J R H t up lo ub sm small paid xp b hp big late a high floor i hi y j hj path m q' mr
  let k : W := ⟨(i,j),hi,hj,path⟩
  have l : B k ≤ C := (Finset.single_le_sum (fun x _ => p x) (Finset.mem_univ k)).trans
    (le_add_of_nonneg_left zero_le_one)
  have tu := small.trans (min_le_right _ _)
  have tp := (up i).trans_le (sm i hi)
  have a' := floor.trans (spareFactor up (fun j e => (sm j e).trans tu) sm high hi y)
  have large := (mul_lt_mul_iff_left₀ tp).mp (big.trans_le a')
  have x := r k u n X up lo ub (fun j e => (sm j e).trans
    ((small.trans (min_le_left _ _)).trans (w k).le)) xp b
    ((mul_le_mul l paid (N.entropyPositive h.1 up) (zero_le_one.trans z)).trans_lt large) m q'.le
  have rp := q'.trans_le mr
  have f := log_le_log (div_pos rp hp) (a'.trans (mul_le_of_le_one_right (up i).le tu))
  rw [log_div rp.ne' hp.ne'] at f
  unfold Correction.fee Correction.score
  apply switchLeft
  change -(∑ g, N.faceYield A F u M n j g * log (X g + m)) ≤ log (B k) - log (u i) at x
  linarith only [f,late,x,log_le_log q' mr,log_le_log (one_pos.trans_le (bp k)) l]

end SpatialBarrier.Network

end


/-! ### ReachFee (Part21) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E V I : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    [Fintype V] [Fintype I] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {q L M : S → ℝ} {r : S → ℕ}

theorem Balanced.reachFee {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k)
    (f : V ⊕ I ≃ ↥(N.linkage A r)) (v : V)
    (hi : ∀ a, 2 ≤ ∑ j ∈ A, linkPoint f (.inl a) j)
    (lo : ∀ a, ¬ 2 ≤ ∑ j ∈ A, linkPoint f (.inr a) j) :
    ∃ ε C B : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ B ∧
    ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ) (T J R H t : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ T) → 0 ≤ T → T ≤ ε → N.dissipation u q ≤ J →
      (∀ k, 0 < X k) → (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) →
      0 < H → C*J*T < R/H → B + log H ≤ t →
      (∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j → R/H ≤ monomial (missingPart A u) a) →
      ∀ i ∈ A, N.linked A r (unitCount i) →
        ∀ j ∈ donors A F, Relation.ReflTransGen (N.Transfer A) i j → ∀ m, 0 < m → m ≤ R →
        Correction.fee X (N.faceYield A F u M n j) t m = 0 := by
  obtain ⟨ε,C,B,ep,cp,bp,l⟩ := h.exactLinkFee fam c cut s high lp mp f v hi lo
  obtain ⟨δ,D,dp,dl,y⟩ := h.routeFee fam c lp mp
  refine ⟨min ε δ,max C D,max B (log D),lt_min ep dp,cp.trans (le_max_left _ _),
    bp.trans (le_max_left _ _),?_⟩
  intro u n X T J R H t up low ub tube tp sm paid xp b hp big late floor i ia z j jd path w wp wr
  have jp := (N.entropyPositive h.1 up).trans paid
  have red (a) (ha : a ≤ max C D) : a*J*T < R/H :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha jp) tp).trans_lt big
  have m : j ∈ A := (Finset.mem_filter.mp jd).1
  rcases z.reach cut path m with g|⟨a,r',q',k,ka,ak,y'⟩
  · exact l u n X T J R H t up low ub tube tp (sm.trans (min_le_left _ _)) paid xp b hp
      (red C (le_max_left _ _)) ((add_le_add (le_max_left _ _) le_rfl).trans late)
      floor j m g w wp wr
  exact y u n X T J R H t up low ub tube (sm.trans (min_le_right _ _)) paid xp b hp
    (red D (le_max_right _ _)) ((add_le_add (le_max_right _ _) le_rfl).trans late)
    a q' (floor a r' q') k ka ak j jd y' w wp wr

end SpatialBarrier.Network

end


/-! ### ExactForcing (Part21) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E V I : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    [Fintype V] [Fintype I] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {q L M : S → ℝ} {r : S → ℕ}

theorem Balanced.exactForcing {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k)
    (f : V ⊕ I ≃ ↥(N.linkage A r)) (v : V)
    (hi : ∀ a, 2 ≤ ∑ j ∈ A, linkPoint f (.inl a) j)
    (lo : ∀ a, ¬ 2 ≤ ∑ j ∈ A, linkPoint f (.inr a) j) :
    ∃ ε C B : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ B ∧
    ∀ (u : S → ℝ) (n : ℕ) (X : F → ℝ) (T J R H t : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ T) → 0 ≤ T → T ≤ ε → N.dissipation u q ≤ J →
      (∀ k, 0 < X k) → (∀ k : F, ∀ a ∈ k.val, u a.val ≤ X k) →
      0 < H → C*J*T < R/H → B + log H ≤ t →
      (∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j → R/H ≤ monomial (missingPart A u) a) →
      ∀ e ∈ N.linkHigh A r, ∀ i : donors A F, 0 < N.dst e i.val →
        ∀ m, 0 < m → m ≤ R →
        Correction.reachableFees (N.faceInverse A F u M n) X
          (fun j => N.faceYield A F u M n j.val) t i m = 0 := by
  obtain ⟨ε,C,B,ep,cp,bp,l⟩ := h.reachFee fam c cut s high lp mp f v hi lo
  obtain ⟨δ,D,dp,dl,y⟩ := h.routeFee fam c lp mp
  refine ⟨min ε δ,max C D,max B (log D),lt_min ep dp,cp.trans (le_max_left _ _),
    bp.trans (le_max_left _ _),?_⟩
  intro u n X T J R H t up low ub tube tp sm paid xp b hp big late floor e a i z w wp wr
  have jp := (N.entropyPositive h.1 up).trans paid
  have red (a) (ha : a ≤ max C D) : a*J*T < R/H :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha jp) tp).trans_lt big
  have m : i.val ∈ A := (Finset.mem_filter.mp i.property).1
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  next pos =>
    have path := inverseRoute c (fun j _ => up j) ub n j i pos.ne'
    rcases linkOutput a i z with g|⟨g,q',y'⟩
    · exact l u n X T J R H t up low ub tube tp (sm.trans (min_le_left _ _)) paid xp b hp
        (red C (le_max_left _ _)) ((add_le_add (le_max_left _ _) le_rfl).trans late)
        floor i.val m g j.val j.property path w wp wr
    exact y u n X T J R H t up low ub tube (sm.trans (min_le_right _ _)) paid xp b hp
      (red D (le_max_right _ _)) ((add_le_add (le_max_right _ _) le_rfl).trans late)
      _ q' (floor _ g q') i.val m y' j.val j.property path w wp wr
  rfl

end SpatialBarrier.Network

end


/-! ### ClassInlet (Part21) -/


section

open Real
namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {r : S → ℕ}

theorem Balanced.classInlet {Y : A → F → ℕ} (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < M k) :
    ∃ ε C B : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ B ∧
    ∀ (u : S → ℝ) (n : ℕ) (T J R H t : ℝ),
      (∀ k, 0 < u k) → (∀ k, k ∉ A → L k ≤ u k) → (∀ k, k ∉ A → u k ≤ M k) →
      (∀ k ∈ A, u k ≤ T) → 0 ≤ T → T ≤ ε → N.dissipation u q ≤ J →
      0 < R → B + log H ≤ t →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ j ∈ A, a j →
        C*J*T < monomial (missingPart A u) a ∧ R ≤ H*monomial (missingPart A u) a) →
      (∀ e ∈ N.linkHigh A r, monomial (missingPart A u) (N.src e) ≤ R) →
      ∑ e ∈ N.linkHigh A r, N.inlet A F u M n (totals A F u) t e = 0 := by
  classical
  let P := fun a : N.linkage A r => 2 ≤ ∑ i ∈ A, a.val i
  let V := {a // P a}
  let I := {a // ¬P a}
  let f : V ⊕ I ≃ ↥(N.linkage A r) := Equiv.sumCompl P
  let v : V := ⟨⟨r,memLinkage.mpr .refl⟩,high⟩
  obtain ⟨ε,C,B,ep,cp,bp,force⟩ := h.exactForcing fam c cut s high lp mp f v
    (fun i => i.property) (fun i => i.property)
  refine ⟨ε,C,B,ep,cp,bp,?_⟩
  intro u n T J R H t up lo ub tube tp sm paid rp late bounds top
  let a := monomial (missingPart A u)
  have pos (x) : 0 < a x := by
    apply monomialPos
    intro i
    unfold missingPart
    split
    · exact up _
    exact one_pos
  obtain ⟨x,m,mn⟩ := Finset.exists_min_image
    ((N.linkage A r).filter fun x => 2 ≤ ∑ j ∈ A, x j) a
    ⟨r,Finset.mem_filter.mpr ⟨memLinkage.mpr .refl,high⟩⟩
  obtain ⟨b,d⟩ := Finset.mem_filter.mp m
  obtain ⟨big,w⟩ := bounds x b d
  have hx := pos x
  have eq : R / (R / a x) = a x := by field_simp
  have tot (k : F) : 0 < totals A F u k := by
    obtain ⟨i,y⟩ := (fam.1 _ k.property).1.1
    exact (up i.val).trans_le (memberTotal up k i y)
  have z := force u n _ T J R (R/a x) t up lo ub tube tp sm paid tot (memberTotal up)
    (div_pos rp hx) (by rw [eq];exact big)
    ((add_le_add le_rfl (log_le_log (div_pos rp hx) ((div_le_iff₀ hx).mpr w))).trans late)
    (fun y l g => by rw [eq]; exact mn y (Finset.mem_filter.mpr ⟨memLinkage.mpr l,g⟩))
  refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun i hi => ?_
  have m := (Finset.mem_filter.mp hi).2
  have b : 0 < N.dst e i.val := by
    simpa only [projection,ite_eq_left (Finset.mem_filter.mp i.property).1] using! m
  exact mul_eq_zero_of_right _ (z e he i b _ (pos _) (top e he))

end SpatialBarrier.Network

end


/-! ### TraceHighClassChoice (Part21) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

variable {Y : A → F → ℕ} {W W' Z₀ H₀ S' B₀ : ℝ}


variable {D} {d : D.Regular U} {c t : ℝ} {y : N.highClasses A}

set_option maxHeartbeats 400000 in
theorem ExactEstimate.classChoice [Nonempty (Fin n)]
    (ex : D.ExactEstimate d q L G I (highRoot y) W Z₀ H₀ R H A' L' P C E' B c η t)
    (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (completion : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < D.cap k)
    (wp : 1 ≤ W) :
  ∃ ε S' F₀ D' K B₁ : ℝ, 0 < ε ∧ 1 ≤ S' ∧ 1 ≤ F₀ ∧ 0 ≤ D' ∧ 0 ≤ K ∧ 0 ≤ B₁ ∧
  ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (T J Z δ : ℝ), Primary N A q L D.cap u W Z₀ T J →
    T ≤ ε → S'*J ≤ T → 0 < Z → Z ≤ T^2 → 0 < δ →
    Spread N A (highRoot y) u T J Z H₀ F₀ →
    (∀ σ : Perm (Fin n), D.Prepared d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
      q L I T J R H A' L' P C E' B) →
    ∀ (m : ℕ) (Hfee a Bcorr : ℝ), 0 ≤ a → 0 ≤ N.feeMean A F u D.cap m Hfee →
      (∀ i, B₁ + log H₀ ≤ feeLevel A Hfee (u i)) →
      N.ClassChoice A u J t D' (highRoot y)
        (fun flag => D.classMean d u hu up G I δ (highRoot y) flag +
          c*D.reserveMean d u hu up G I δ + η*D.exchangeMean d u hu G I δ +
          a*N.feeMean A F u D.cap m Hfee + K*J)
        (Bcorr*N.inletMean A F u D.cap m Hfee y) := by
  have hw := (highWitness y).choose_spec
  obtain ⟨ε₁,C₁,B₁,ep,_,bp,zero⟩ := h.classInlet fam completion cut
    (r := highRoot y) hw.1 hw.2.1 lp mp
  obtain ⟨ε,S',F₀,D',K,p,s,f,b,k,row⟩ := ex
  refine ⟨min ε ε₁,S',max F₀ C₁,D',K,B₁,lt_min p ep,s,f.trans (le_max_left _ _),b,k,bp,?_⟩
  intro u hu up T J Z δ prim sm sj zp zt dp spread prep m Hfee a Bcorr ap fp late
  obtain ⟨flag,free,full,small,paid⟩ := row u hu up T J Z δ prim (le_min_iff.mp sm).1 sj zp zt dp
    (spread.weaken prim.jp prim.tp.le (le_max_left _ _)) prep
  refine ⟨flag,fun ht => ⟨free,?_⟩,?_,?_⟩
  · intro i hi hunit j
    rw [← missingUnit (u j) hi]
    exact full ht j _ hunit
  · intro hf i hi hunit j
    rw [← missingUnit (u j) hi]
    exact small hf j _ hunit
  have z := spread.weaken prim.jp prim.tp.le (le_max_right _ _)
  have vanish : N.inletMean A F u D.cap m Hfee y = 0 := by
    unfold inletMean avg
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    apply zero (u j) m T J Z H₀ (feeLevel A Hfee (u j)) (up j) (prim.lo j)
      (fun i _ => prim.hi j i) (fun i hi =>
        (le_mul_of_one_le_left (up j i).le wp).trans (prim.tube j i hi))
      prim.tp.le (le_min_iff.mp sm).2 (prim.paid j) zp (late j)
    · exact fun x hx deg => ⟨(z x hx deg j).1,(z x hx deg j).2.2⟩
    · intro e he
      obtain ⟨memb,deg⟩ := (Finset.mem_filter.mp he).2
      rw [← projectMass A (u j) (N.src e)]
      exact (z _ memb (by rw [projectedDegree]; exact deg) j).2.1
  rw [vanish,mul_zero]
  unfold Covered at paid
  linarith only [paid,mul_nonneg ap fp]

end SpatialBarrier.Network.Selection

end


/-! ### TrialChoice (Part21) -/


section

open Real Set Filter Topology Equiv SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ} [NeZero n]
    {e : Fin n ≃ ↥F}
    {D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {U : Set (S → ℝ)} {q L : S → ℝ} {y : N.highClasses A}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {H R A' P C E' B η L' : ℝ} {m : ℕ} {W Z₀ H₀ : ℝ}
    {d : D.Regular U} {c t γ O P₀ Hfee Bstar ε ε₀ a Bcorr KJ : ℝ}

set_option maxHeartbeats 1900000 in
theorem ExactEstimate.branchEstimate {Y : A → F → ℕ}
    (ex : D.ExactEstimate d q L G I (highRoot y) W Z₀ H₀ R H A' L' P C E' B c η t)
    (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (completion : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) i (Y i))
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (lp : ∀ k, k ∉ A → 0 < L k) (mp : ∀ k, k ∉ A → 0 < D.cap k)
    (wp : 1 ≤ W) (zp : 1 ≤ Z₀)
    (trial : N.ClassTrial A F q L D.cap U m e I γ O P₀ Hfee Bstar ε₀ H₀ y)
    (gp : 0 < γ) (op : 0 ≤ O) (pp : 0 ≤ P₀) (hp : 1 ≤ Hfee)
    (ep : 0 < ε) (es : ε ≤ ε₀) (ap : 0 ≤ a) (Bcorr KJ : ℝ) :
    ∃ s Y Csrc Ksrc : ℝ, 0 < s ∧ 1 ≤ Y ∧ 0 ≤ Csrc ∧ 0 ≤ Ksrc ∧
    D.BranchEstimate d q L G I W Z₀ R H A' L' P C E' B c η t Hfee Bcorr a ε Bstar
      (a/(3*O+1)) (Bcorr/γ) KJ m y s Y Csrc Ksrc := by
  obtain ⟨v,S',F₀,D',K,B₁,vp,sp,fp,dp,kp,_,exactPay⟩ :=
    ex.classChoice h fam completion cut lp mp wp
  obtain ⟨k,K',kn,kn',split⟩ := trial F₀ (zero_le_one.trans fp)
  obtain ⟨s,st,probe⟩ := split W Z₀ ε (B₁+log H₀) wp zp ep es
  let Z := (O+k)*(a/(3*O+1)) + 3*O*(2*Hfee+2+5*P₀)*(22*H) + KJ
  refine ⟨min v s,max S' (4*Z₀*W),max D' K',max K Z,lt_min vp st,sp.trans
    (le_max_left _ _),dp.trans (le_max_left _ _),kp.trans (le_max_left _ _),?_⟩
  intro u hu up T J δ prim ts jt delta prep other
  obtain ⟨z,rep,tot,size,pay⟩ := other.peaks
  obtain ⟨late,b,bp,bu,le,alt⟩ := probe u J T z hu up prim (le_min_iff.mp ts).2
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) prim.jp).trans jt) tot rep size
  have fee := feeMean_nonneg (N := N) (A := A) (F := F) (M := D.cap) (m := m) (H := Hfee) up
  rcases alt with spread | ⟨low,w⟩
  · have one := exactPay u hu up T J b δ prim (le_min_iff.mp ts).1
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) prim.jp).trans jt) bp bu delta spread
      prep m Hfee a Bcorr ap fee late
    exact one.mono prim.jp (le_max_left _ _) (fun _ =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) prim.jp))
  refine ⟨false,fun q => Bool.noConfusion q,fun _ i m l j =>
    (low i m l j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) prim.jp),?_⟩
  have bill := pay y b (γ*N.inletMean A F u D.cap m Hfee y)
    (3*O*T*N.feeMean A F u D.cap m Hfee +
      (O*(1+3*((2*Hfee+2+5*P₀)*(-log T)))+k)*T*J)
    bp bu le (by rw [← add_assoc];exact w)
  have hp' := zero_le_one.trans hp
  have rate := nonexactRate prim.jp fee (inletMean_nonneg up y) op kn
    (show 0 ≤ 2*Hfee+2+5*P₀ by positivity) gp ap other.low other.high other.cap bill
  exact rate.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) prim.jp))

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighMotion (Part21) -/


section

open Real Set SpatialBarrier.Frame Equiv MeasureTheory SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ} {m n : ℕ} [Nonempty (Fin m)]
    {e : Fin m ≃ ↥F} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)}

def MotionBound (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (p : ∀ i, E → ↥(e i).val) (r : ∀ i, ↥(e i).val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (β : Type*) [Fintype β] (I : Finset (Fin m)) :=
    ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ (G : (Fin m → ℝ) → ℝ) (X D V B ρ B₀ : ℝ), ValidPrice G X D V B →
    0 < ρ → N.PriceCancellation e G q L M V₀ B₀ ρ →
    ∃ R S' : ℝ, 0 ≤ R ∧ 1 ≤ S' ∧
    ∀ H A' C : ℝ, 1 ≤ H → 0 ≤ A' → 1 ≤ C → ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
    ∀ (D' : Selection N A F e (fun _ : Fin m → β => PatchColumns N A F e)) (d : D'.Regular U)
      (u : Fin m → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
      (T J Z δ : ℝ) (v : Fin m → F → ℝ),
      0 < T → T ≤ ε → 0 ≤ J → S'*J ≤ T → 0 < δ → 0 < Z → Z ≤ T^2 →
      (∀ i j k, |√(u i k)-√(u j k)| ≤ √J) →
      (∀ j, N.Motion A F (u j) M n B₀ J (v j)) →
      (∀ j k, |v j k| ≤ C*Z*√J) →
      (∀ j k, v j k ≠ 0 → ∀ i, ∀ a ∈ k.val, Z ≤ C*T*u i a.val) →
      (∀ σ : Perm (Fin m), ∀ l a x, x ∈ scaleWindow →
        N.InBand e (fun i : PatchColumns N A F e => i.2.val) p r U q L M n (u ∘ σ)
          (D'.sample (u ∘ σ) a x d (fun j => hu (σ j)) (fun j => up (σ j)) l)
          T J R H A' (fun i => i.1)) →
      0 ≤ (uniform (Perm (Fin m))).avg (fun σ =>
        D'.motionAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G
          (fun i => v (σ i) (e i))) + K*J

theorem Balanced.motionBound (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ)
    (I : Finset (Fin m))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val) :
    N.MotionBound e p r U q L M n β I := by
  let o := fun i : PatchColumns N A F e => i.2.val
  obtain ⟨V₀,vp,w⟩ := h.motionDraw (o := o) (r := r) (α := Fin m → β)
    fam pick c lp mp compact pos ub n doubleSupport I mark
  refine ⟨V₀,vp,?_⟩
  intro G X D V B ρ B₀ g rp sel
  obtain ⟨η,ep,cancel⟩ := sel.motion rp
  obtain ⟨R,S',rr,sp,t⟩ := w G X D V B g
  refine ⟨R,S',rr,sp,?_⟩
  intro H A' C hp ap cp
  obtain ⟨ε,K,δp,kp,b⟩ := t H A' C hp ap cp
  refine ⟨min ε η,m*K,lt_min δp ep,by positivity,?_⟩
  intro D' d u hu up T J Z δ v tp sm jp js dp zp zt dist motion size floor data
  let σ₀ := Equiv.refl (Fin m)
  have law := d.closed r hu (fun i j => (up i j).le)
  obtain ⟨a,_⟩ := Selection.lowerSample (⟨(D'.raw r u).p,law.prob,law.mass⟩ :
    FinLaw (Fin m → β)) (fun _ => 0)
  obtain ⟨x,hx⟩ := doubleSupport.exists
  let Q := D'.sample u a x d hu up r
  have q₀ : N.InBand e o p r U q L M n u Q T J R H A' (fun i => i.1) := data σ₀ r a x hx
  have draw := (q₀.data Q.patch).physical
  obtain ⟨xp,xt,rep,_⟩ := b u u Q Q T J Z δ _ q₀ q₀ tp (sm.trans (min_le_left _ _)) jp js dp zp zt
    (fun i j => dist i i j)
  let price := fun i => Q.W G I doubleLaw δ * ScaleData.slopeField G i Q.z
  have sign (j) : ∑ i, price i * v j (e i) = 0 := by
    have y := cancel _ T J _ n (up j) (draw.lower j) (fun i _ => draw.upper j i)
      (draw.tube j) (sm.trans (min_le_right _ _)) (draw.paid j) (motion j) Q.z xp xt
      (rep _ (up j) (fun i => dist j i))
    simp only [price,mul_assoc,← Finset.mul_sum,y,mul_zero]
  refine D'.motionAverageBound d u hu up I δ g v price sign (K := K) (J := J) ?_
  intro σ l a' x' hx' i
  by_cases z : v (σ i) (e i) = 0
  · rw [z,mul_zero,abs_zero]
    exact mul_nonneg kp jp
  have f := floor _ _ z
  exact (b _ _ _ Q T J Z δ _ (data σ l a' x' hx') q₀ tp (sm.trans (min_le_left _ _)) jp js dp zp zt
    (fun j => dist (σ j) j)).2.2.2 i _ (size _ _) (f (σ i)) (f i)

end SpatialBarrier.Network

end


/-! ### TraceHighMarkedEstimate (Part21) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}

variable {Y : A → F → ℕ} {W W' Z₀ H₀ S' B₀ : ℝ}

theorem markedEstimate [Nonempty (Fin n)] (d : D.Regular U) (h : N.Balanced q)
    (s : ∀ i, i ∉ A → r i = 0) (lp : ∀ i, i ∉ A → 0 < L i)
    (mp : ∀ i, i ∉ A → 0 < D.cap i) (wp : 1 ≤ W)
    (notfree : ¬∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (Z₀ H₀ R H A' L' P C E' B a η t : ℝ) :
    D.ExactEstimate d q L G I r W Z₀ H₀ R H A' L' P C E' B a η t := by
  obtain ⟨ε,F₀,ep,fp,sep⟩ := h.highSeparation lp mp zero_le_one
  refine ⟨ε,1,F₀,0,0,ep,le_rfl,fp,le_rfl,le_rfl,?_⟩
  intro u hu up T J Z δ z sm _ _ _ _ big _
  let i := Classical.arbitrary (Fin n)
  refine False.elim (notfree ?_)
  intro x link high j v
  have b : j ∈ A := by
    by_contra no
    exact v.ne' (link.support s j no)
  exact (sep (u i) T J (up i) (z.lo i) (fun j _ => z.hi i j) (z.localBound wp up i)
    sm (z.paid i) x high (big x (memLinkage.mpr link) high i).1 j b v).2

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighAmplitude (Part21) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {H H₀ a : ℝ}

theorem Balanced.reserveAmplitude (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (P : Finset (S → ℕ)) (s : ∀ r ∈ P, ∀ i, i ∉ A → r i = 0)
    (high : ∀ r ∈ P, 2 ≤ ∑ i ∈ A, r i)
    (hp : 0 ≤ H) (h₀ : 0 ≤ H₀) (ap : 0 < a) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r ∈ P,
    (∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j) →
    ∃ C U Q : ℝ, N.RecipientFloor A F q L M r C U ∧ 0 < Q ∧ U/Q ≤ a ∧ Q*H₀*C*H ≤ R := by
  classical
  let free := fun r : ↥P => ∀ x, N.linked A r.val x → 2 ≤ ∑ k ∈ A, x k →
    ∀ j, 0 < x j → ¬ N.Marked A j
  let D := {r : ↥P // free r}
  choose C U f using fun i : D =>
    h.recipientFloor fam cut (s _ i.val.property) (high _ i.val.property) i.property lp mp
  let Q := fun i => 1+U i/a
  have qp (i) : 0 < Q i := add_pos_of_pos_of_nonneg one_pos (div_nonneg (f i).2.1 ap.le)
  have z (i) : 0 ≤ Q i*H₀*C i*H := mul_nonneg (mul_nonneg (mul_nonneg (qp i).le h₀)
    (zero_le_one.trans (f i).1)) hp
  refine ⟨∑ i, Q i*H₀*C i*H,Finset.sum_nonneg fun i _ => z i,?_⟩
  intro r hr b
  let i : D := ⟨⟨r,hr⟩,b⟩
  refine ⟨C i,U i,Q i,f i,qp i,?_,Finset.single_le_sum (fun j _ => z j) (Finset.mem_univ i)⟩
  rw [div_le_iff₀ (qp i),mul_comm,← div_le_iff₀ ap]
  exact le_add_of_nonneg_left zero_le_one

end SpatialBarrier.Network

end


/-! ### TraceHighSetup (Part21) -/


section

open Real Set Equiv SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {m n : ℕ} [NeZero m]
    {e : Fin m ≃ ↥F} {p : ∀ i : F, E → ↥i.val} {r : ∀ i : F, ↥i.val}
    {U : Set (S → ℝ)} {Y : A → F → ℕ}

def PatchData.Setup (d : PatchData N A F M n U β) (q L : S → ℝ)
    (e : Fin m ≃ ↥F) (p : ∀ i : F, E → ↥i.val) (r : ∀ i : F, ↥i.val)
    (χ : (S → ℝ) → ℝ) (I : Finset (Fin m)) (X Z₀ W : ℝ) :=
    ∃ W' H C V ε : ℝ, 1 ≤ W' ∧ 1 ≤ H ∧ 0 ≤ C ∧ 0 ≤ V ∧ 0 < ε ∧
    ∀ R : ℝ, 0 ≤ R → ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (K B P : ℝ) (kp : 0 < K) (big : K < B) (pp : 0 < P), K₀ ≤ K →
    let D := d.selection e p r kp big pp χ
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ (reg : D.Regular U) (u : Fin m → S → ℝ) (T J : ℝ)
      (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
      (∀ i j, j ∉ A → L j ≤ u i j) → (∀ i, u i ≤ M) →
      (∀ i, N.dissipation (u i) q ≤ J) →
      0 < T → T ≤ ε → 0 ≤ J → H*J ≤ T →
      (∀ i j k, |√(u i k)-√(u j k)| ≤ √J) →
      (∀ i, ∀ j ∈ A, (W*W')*u i j ≤ T) → (∃ i, ∃ j ∈ A, T ≤ Z₀*(W*W')*u i j) →
      ∀ σ : Perm (Fin m), D.Prepared reg (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
        q L I T J R H A' X (K/P) C (X+3-log (min 1 ((B-K)/P))) V

theorem PatchData.setup (d : PatchData N A F M n U β) (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (pick : ∀ i, N.Picks A i.val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (I : Finset (Fin m)) (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {X Z₀ W : ℝ} (xp : 0 ≤ X) (z₀ : 1 ≤ Z₀) (wp : 1 ≤ W) (χ : (S → ℝ) → ℝ) :
    d.Setup q L e p r χ I X Z₀ W := by
  let o := fun i : PatchColumns N A F e => i.2.val
  let s := fun i : PatchColumns N A F e => i.1
  obtain ⟨W',H,w',hp,t⟩ := h.assignedBand (o := o) (r := fun i => r (e i)) (α := Fin m → β)
    (n := n) fam (fun i => pick (e i)) c cut lp mp compact pos (one_le_mul_of_one_le_of_one_le z₀ wp)
  obtain ⟨δ,C,V,K₁,dp,cp,vp,k₁,b⟩ := d.physicalBand (e := e) (r := r) h fam c pick lp mp
    compact pos ub I mark xp (zero_le_one.trans hp) χ
  have hn := one_pos.trans_le hp
  refine ⟨W',H,C,V,min δ (min 1 (exp (-1)/H)),w',hp,cp,vp,by positivity,?_⟩
  intro R rp
  obtain ⟨K₂,k₂,tune⟩ := d.tune (mul_nonneg rp hn.le)
  refine ⟨max K₁ K₂,k₁.trans_le (le_max_left _ _),?_⟩
  intro K B P kp big pp k D
  obtain ⟨A',ap,bounds⟩ := tune K B P ((le_max_right _ _).trans k) big pp
  refine ⟨A',ap,?_⟩
  intro reg u T J hu up lo hi paid tp sm jp js dist tube full σ
  obtain ⟨d₁,t₁⟩ := le_min_iff.mp sm
  obtain ⟨tu,t₂⟩ := le_min_iff.mp t₁
  have bound (i j) (a : j ∈ A) : W'*u i j ≤ T :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans w') wp)
      (up i j).le).trans (tube i j a)
  have cover (i j) (a : j ∈ A) : u i j ≤ T :=
    (le_mul_of_one_le_left (up i j).le w').trans (bound i j a)
  have hit : ∃ i, ∃ j ∈ A, T ≤ Z₀*W*W'*u i j := by simpa only [mul_assoc] using! full
  have data (l : ∀ j, ↥(e j).val) (a : Fin m → β) (x : ℝ) (hx : x ∈ scaleWindow) :=
    D.sampleData reg l (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i)) a x hx o s
      (fun _ => rfl) (fun _ => rfl) (fun i => i.2.property) (fun i => lo (σ i))
      (fun i => hi (σ i)) (fun i => cover (σ i)) (fun i => paid (σ i))
      (R := R*H) (A' := A') (fun a j => (bounds (a j.1) j.2.val).1)
      (fun a j => (bounds (a j.1) j.2.val).2.1) (fun a j => (bounds (a j.1) j.2.val).2.2)
  have band (l a x) (hx : x ∈ scaleWindow) :=
    t u σ _ s T J R A' (data l a x hx) tu dist bound hit js
  have law := reg.closed (fun i => r (e i)) hu (fun i j => (up i j).le)
  obtain ⟨a,_⟩ := Selection.lowerSample
    (⟨(D.raw (fun i => r (e i)) u).p,law.prob,law.mass⟩ : FinLaw (Fin m → β)) (fun _ => 0)
  have draw l := (band l a (3/2) (by norm_num [scaleWindow])).data a
  have pos' (l) : 0 < (D.raw l (u ∘ σ)).total := (draw l).physical.scale
  have time (l) : (D.raw l (u ∘ σ)).total ≤ exp (-1) :=
    (draw l).upper.trans (by rw [mul_comm]; exact (le_div_iff₀ hn).mp t₂)
  have small (l) : (D.raw l (u ∘ σ)).total ≤ 1 := (time l).trans (exp_le_one_iff.mpr (by norm_num))
  have late (l) : 1 ≤ -log (D.raw l (u ∘ σ)).total := by
    have z := log_le_log (pos' l) (time l)
    rw [log_exp] at z
    linarith only [z]
  refine ⟨fun l => (draw l).lower,fun l => (draw l).upper,fun l => (draw l).size,
    pos',small,late,band,?_⟩
  intro l
  exact b K B P kp big pp ((le_max_left _ _).trans k) reg (u ∘ σ) T J
    (fun i => hu (σ i)) (fun i => up (σ i)) (fun i => lo (σ i)) (fun i => hi (σ i))
    (fun i => cover (σ i)) (fun i => paid (σ i)) tp.le d₁ jp l (small l) (late l) (draw l).lower

end SpatialBarrier.Network

end


/-! ### TraceHighPlan (Part21) -/


section

open Real Set Equiv SpatialBarrier.Frame
open scoped ContDiff
namespace SpatialBarrier.Network
open Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {m n : ℕ} [NeZero m]
    {e : Fin m ≃ ↥F} {p : ∀ i : F, E → ↥i.val} {r : ∀ i : F, ↥i.val}
    {U : Set (S → ℝ)} {Y : A → F → ℕ}

def PatchData.ExactPlan (d : PatchData N A F M n U β) (q L : S → ℝ)
    (e : Fin m ≃ ↥F) (p : ∀ i : F, E → ↥i.val) (r : ∀ i : F, ↥i.val)
    (χ : (S → ℝ) → ℝ) (I : Finset (Fin m)) (P : Finset (S → ℕ)) (Z₀ : ℝ) :=
  ∃ (G : (Fin m → ℝ) → ℝ) (X D V U' V₀ B₀ ρ : ℝ), ValidPrice G X D V U' ∧
    0 ≤ V ∧ G 0 = 0 ∧ 1 ≤ V₀ ∧ 1 ≤ B₀ ∧ 0 < ρ ∧
    N.PriceCancellation e G q L M V₀ B₀ ρ ∧
  ∃ W H C B ε R₀ : ℝ, 1 ≤ W ∧ 1 ≤ H ∧ 0 ≤ C ∧ 0 ≤ B ∧ 0 < ε ∧ 0 ≤ R₀ ∧
  ∀ R H₀ a : ℝ, R₀ ≤ R → 1 ≤ H₀ → 0 < a →
  ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K B' P' : ℝ, ∀ (kp : 0 < K) (big : K < B') (pp : 0 < P'), K₀ ≤ K →
    let D' := d.selection e p r kp big pp χ
    let E' := X+3-log (min 1 ((B'-K)/P'))
    ∃ A' : ℝ, 0 ≤ A' ∧ ∃ reg : D'.Regular U,
      (∀ (u : Fin m → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
        (T J : ℝ), Primary N A q L M u W Z₀ T J → T ≤ ε → H*J ≤ T →
        ∀ σ : Perm (Fin m), D'.Prepared reg (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i))
          q L I T J R H A' X (K/P') C E' B) ∧
      ∀ y ∈ P, ∀ η t : ℝ, 0 < η →
        D'.ExactEstimate reg q L G I y W Z₀ H₀ R H A' X (K/P') C E' B a η t

set_option maxHeartbeats 1800000 in
theorem Balanced.exactPlan (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (p k)) (r : ∀ k : F, k.val)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (P : Finset (S → ℕ)) (s : ∀ y ∈ P, ∀ i, i ∉ A → y i = 0)
    (high : ∀ y ∈ P, 2 ≤ ∑ i ∈ A, y i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (d : PatchData N A F M n U β)
    (χ : (S → ℝ) → ℝ) (valid : ∀ x ∈ U, 0 ≤ χ x ∧ χ x ≤ 1 ∧ ContDiffAt ℝ ∞ χ x) (I : Finset (Fin m))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {Z₀ : ℝ} (z₀ : 1 ≤ Z₀) :
    d.ExactPlan q L e p r χ I P Z₀ := by
  obtain ⟨V₀,v₀,movement⟩ := h.motionBound (e := e) (p := fun i => p (e i))
    (r := fun i => r (e i)) (β := β) fam (fun i => pick (e i)) c lp mp compact pos ub n I mark
  obtain ⟨W,wp,G,X,D,V,U',ρ,B₀,g,v,gz,ρp,b₀,sel,F₀,K₀,S₀,f₀,k₀,s₀,assign⟩ :=
    h.assignmentRows (e := e) fam pick r c leaf cut P s high lp mp compact pos ub d χ valid
      I mark v₀ z₀
  obtain ⟨R₀,S',r₀,_,move⟩ := movement G X D V U' ρ B₀ g ρp sel
  obtain ⟨W',H,C,B,ε,w',hp,cp,bp,ep,t⟩ := d.setup (e := e) (r := r) h fam c cut pick lp mp
    compact pos ub I mark g.lp z₀ wp χ
  have w := one_le_mul_of_one_le_of_one_le wp w'
  refine ⟨G,X,D,V,U',V₀,B₀,ρ,g,v,gz,v₀,b₀,ρp,sel,W*W',H,C,B,ε,R₀,w,hp,cp,bp,ep,r₀,?_⟩
  intro R H₀ a rr h₀ ap
  have hn := zero_le_one.trans hp
  obtain ⟨K₁,k₁,b⟩ := t R (r₀.trans rr)
  obtain ⟨M',m',reserve⟩ := h.reserveAmplitude fam cut lp mp P s high hn (zero_le_one.trans h₀) ap
  obtain ⟨K₂,k₂,tune⟩ := d.tune m'
  refine ⟨max K₀ (max K₁ K₂),k₀.trans_le (le_max_left _ _),?_⟩
  intro K B' P' kp big pp limit D' E'
  obtain ⟨reg,z⟩ := assign K B' P' kp big pp ((le_max_left _ _).trans limit)
  obtain ⟨A',α,ready⟩ := b K B' P' kp big pp
    ((le_max_of_le_right (le_max_left _ _)).trans limit)
  obtain ⟨_,_,bounds⟩ := tune K B' P' ((le_max_of_le_right (le_max_right _ _)).trans limit)
    big pp
  refine ⟨A',α,reg,?_,?_⟩
  · intro u hu up T J pr sm ht
    exact ready reg u T J hu up pr.lo pr.hi pr.paid pr.tp sm pr.jp ht pr.dist pr.tube pr.full
  intro y hy η t' ηp
  by_cases free : ∀ x, N.linked A y x → 2 ≤ ∑ i ∈ A, x i → ∀ j, 0 < x j → ¬ N.Marked A j
  case neg =>
    exact D'.markedEstimate reg h (s y hy) lp mp w free G I Z₀ H₀ R H A' X
      (K/P') C E' B a η t'
  obtain ⟨C₀,U₀,Q,floor,qp,pay,tuned⟩ := reserve y hy free
  obtain ⟨ζ,L₀,ζp,_,cost⟩ := z H₀ h₀
  have ordered : D'.Ordered reg q L G I y W Z₀ S₀ H₀ F₀ ζ L₀ := by
    intro u hu up T J Z δ pr sm st zp zt dp spread
    exact cost y hy u T J Z δ hu up pr.lo pr.hi pr.paid pr.tp sm zp zt pr.jp st dp spread
      pr.dist pr.tube pr.full
  have motion : D'.MotionControl reg q L G I B₀ S' R H A' := by
    intro X' x'
    obtain ⟨δ,A₁,δp,a₁,f⟩ := move H A' X' hp α x'
    refine ⟨δ,A₁,δp,a₁,?_⟩
    intro u hu up T J Z δ' v tp sm jp st dp zp zt dist m' size low data
    exact f D' reg u hu up T J Z δ' v tp sm jp st dp zp zt dist m' size low
      (fun σ l i x hx => (data σ l i x hx).weaken rr hn)
  exact D'.exactEstimate reg h fam cut (s y hy) (high y hy) free c lp mp compact pos ub g v
    (d.kpos e kp big pp) pick (fun _ _ => rfl) (fun _ _ => rfl) mark w hp h₀
    (div_nonneg kp.le pp.le) cp (chargePositive g.lp big pp) bp floor qp
    (fun i j => tuned.trans (bounds (i j.1) j.2.val).1) ap.le pay ηp
    (ordered.rescale wp w' (zero_le_one.trans f₀)) ζp f₀ motion t'

end SpatialBarrier.Network

end


/-! ### ChartBridgePressure (Part21) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem meanLargeWeight (g : ValidPrice G L D H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j)
    (C : ℝ) :
    ∃ η > (0:ℝ), ∀ (P : Profile n ι), ClosedInputs S P → 0 < P.total → P.total ≤ η →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → C ≤ outerWeight δ (P.mean S G I) := by
  obtain ⟨ε,ep,_,r⟩ := meanClosedRange S g gz I k hp kp
  obtain ⟨b,bp,t⟩ := unitEnvelope S g gz I k hp kp
  have h : Tendsto (fun x : ℝ => 11*negMulLog x) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_negMulLog.tendsto 0).const_mul 11
  have y : Tendsto (fun x : ℝ => C*(√(11*negMulLog x)*√2)) (𝓝 0) (𝓝 0) := by
    simpa using! ((h.sqrt.mul_const (√2)).const_mul C)
  obtain ⟨ρ,pp,f⟩ := Metric.eventually_nhds_iff.mp (y.eventually (gt_mem_nhds one_pos))
  let a := min ε (min b ρ)
  have ap : 0 < a := lt_min ep (lt_min bp pp)
  refine ⟨a/2,by positivity,?_⟩
  intro P d tp tu δ dp du
  have u := tu.trans_lt (half_lt_self ap)
  obtain ⟨s,x⟩ := lt_min_iff.mp u
  obtain ⟨l,m⟩ := lt_min_iff.mp x
  obtain ⟨_,ub,pos⟩ := t P d l
  have z := pos tp
  have w : P.mean S G I ≤ 11*negMulLog P.total := by
    simpa only [mul_assoc,mul_neg,negMulLog_eq_neg] using! (r P d s).2
  have v : dist P.total 0 < ρ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos tp]
    exact m
  unfold outerWeight
  rw [← one_div,le_div_iff₀ (by positivity : 0 < √(P.mean S G I)*√(P.mean S G I+δ))]
  rcases le_total C 0 with cp|cp
  · exact (mul_nonpos_of_nonpos_of_nonneg cp (by positivity)).trans zero_le_one
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (sqrt_le_sqrt w)
    (sqrt_le_sqrt (by linarith only [ub,du] : P.mean S G I+δ ≤ 2)) (sqrt_nonneg _)
      (sqrt_nonneg _)) cp).trans (f v).le

end SpatialBarrier.Frame.Profile

end


/-! ### ChartBridgeSmallPay (Part21) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Correction

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

open FinLaw Equiv

set_option maxHeartbeats 900000 in
theorem PatchData.paySmall [Nonempty (Fin n)] {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (w : d.OfferBox e p r kp big pp R) {s C J : ℝ}
    (bounds : N.SparseBounds A F q L M m J C s)
    (g : ValidPrice G X D H Z) (gz : G 0 = 0) (hp : 0 ≤ H) (I : Finset (Fin n)) (α : ℝ) :
    ∃ ε > (0:ℝ), ∀ χ (reg : (d.selection e p r kp big pp χ).Regular U)
      (u : Fin n → S → ℝ) (hu : ∀ j, u j ∈ U) (up : ∀ j i, 0 < u j i)
      (_box : ∀ j, DriftBox A L M s (u j)) (δ : ℝ) (a₀ : Fin n → β)
      (_dp : 0 < δ) (_du : δ ≤ 1) (_ap : 0 ≤ α) (_su : ∀ j, missing A (u j) ≤ ε),
      let T := d.selection e p r kp big pp χ
      (∀ σ : Perm (Fin n), ∀ l,
        let f := T.raw l (u ∘ σ)
        f.total ≤ ε ∧ ∀ k, missing A (u (σ k)) ≤ R*f.total) →
      α * (uniform (Fin n)).avg (fun j => N.extraCharge A F (u j) M m J) ≤
        (uniform (Perm (Fin n))).avg (fun σ =>
          (independent (T.shares (u ∘ σ) reg (fun i => hu (σ i)))).avg
            (fun l => d.extraPrice e p r kp big pp χ reg (u ∘ σ) (fun i => hu (σ i))
              (fun i => up (σ i)) l G I δ a₀)) := by
  classical
  let k : Fin n := Classical.arbitrary _
  obtain ⟨ε,ep,pay⟩ := d.extraPayment e p r kp big pp c w bounds g I
  obtain ⟨η,hp,large⟩ := Profile.meanLargeWeight (d.template e kp big pp)
    g gz I k hp (d.kpos e kp big pp) (α*creditFactor A F C J*(2*R))
  refine ⟨min ε η,lt_min ep hp,?_⟩
  intro χ reg v hv vp box δ a₀ dp du ap su T conds
  refine pay χ reg v hv vp box δ α a₀ ap (fun j => (su j).trans (min_le_left _ _)) ?_
  intro σ l
  obtain ⟨h,t⟩ := conds σ l
  have loc : ∀ i, (v ∘ σ) i ∈ U := fun i => hv (σ i)
  have pos : ∀ i j, 0 < (v ∘ σ) i j := fun i => vp (σ i)
  have x := reg.positive l loc pos
  have b := reg.closed l loc (fun i j => (pos i j).le)
  have tp : 0 < (T.raw l (v ∘ σ)).total :=
    (x.xp k).trans_le (Finset.single_le_sum (f := (T.raw l (v ∘ σ)).x)
      (fun i _ => (x.xp i).le) (Finset.mem_univ k))
  exact ⟨h.trans (min_le_left _ _),t,
    large (T.raw l (v ∘ σ)) b tp (h.trans (min_le_right _ _)) δ dp du⟩

end SpatialBarrier.Network

end


/-! ### ChartBridgeExtraReady (Part21) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}

open Equiv FinLaw Selection Correction

set_option maxHeartbeats 1300000 in
theorem PatchData.extraReady [Nonempty (Fin n)] {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.Picks A k.val (p k))
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i)
    (mp : ∀ i, i ∉ A → 0 < M i)
    {s C H₀ : ℝ} (sp : 0 < s) (bounds : N.SparseBounds A F q L M m H₀ C s)
    (g : ValidPrice G X D H Z) (gz : G 0 = 0) (hp : 0 ≤ H) (I : Finset (Fin n))
    (vp : 1 ≤ V) {α : ℝ} (ap : 0 ≤ α) :
    ∃ τ > (0:ℝ), ∀ χ (reg : (d.selection e p r kp big pp χ).Regular U)
      (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
      (δ : ℝ) (a₀ : Fin n → β) (T J w₀ z₀ R A' R' C' E' B' : ℝ),
      0 < δ → δ ≤ 1 → 1 ≤ w₀ → T ≤ τ →
      Primary N A q L M u w₀ z₀ T J →
      let W := d.selection e p r kp big pp χ
      (∀ σ : Perm (Fin n), W.Prepared reg (u ∘ σ) (fun i => hu (σ i))
        (fun i => up (σ i)) q L I T J R V A' X R' C' E' B') →
      α * (FinLaw.uniform (Fin n)).avg (fun j => N.extraCharge A F (u j) M m H₀) ≤
        (FinLaw.uniform (Perm (Fin n))).avg (fun σ =>
          (independent (W.shares (u ∘ σ) reg (fun i => hu (σ i)))).avg
            (fun l => d.extraPrice e p r kp big pp χ reg (u ∘ σ) (fun i => hu (σ i))
              (fun i => up (σ i)) l G I δ a₀)) := by
  obtain ⟨R,bound,box⟩ := ((eventually_ge_atTop (A.card*V)).and
    (d.offerBoxLate e p r kp big pp fam c pk compact pos ub mp)).exists
  obtain ⟨ε,ep,pay⟩ := d.paySmall e p r kp big pp c box bounds g gz hp I α
  have v := one_pos.trans_le vp
  let a : ℝ := A.card+V
  have a₀ : 0 < a := by unfold a; positivity
  refine ⟨min ε s/a,div_pos (lt_min ep sp) a₀,?_⟩
  intro χ reg u hu up δ y T J w₀ z₀ R₁ A' R' C' E' B' dp du wp ts primary W pre
  have tp := primary.tp
  have b := (le_div_iff₀ a₀).mp ts
  rw [mul_comm] at b
  have p : A.card*T ≤ min ε s :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right v.le) tp.le).trans b
  have m (i) : missing A (u i) ≤ A.card*T := by
    simpa [nsmul_eq_mul] using! (Finset.sum_le_sum (fun j h =>
      primary.localBound wp up i j h))
  obtain ⟨_,j,hj,_⟩ := primary.full
  have bx (i) : DriftBox A L M s (u i) :=
    ⟨up i,primary.lo i,primary.hi i,(m i).trans (p.trans (min_le_right _ _)),
      Finset.sum_pos (fun k _ => up i k) ⟨j,hj⟩⟩
  refine pay χ reg u hu up bx δ y dp du ap (fun i => (m i).trans (p.trans (min_le_left _ _))) ?_
  intro σ l
  have h := pre σ
  refine ⟨(h.upper l).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) tp.le).trans (b.trans (min_le_left _ _))),?_⟩
  intro k
  refine (m _).trans ((mul_le_mul_of_nonneg_left (h.lower l) (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (h.pos l).le

end SpatialBarrier.Network

end


/-! ### ChartBridgeScaledCost (Part21) -/


section

open Filter Topology Set Real Equiv
namespace SpatialBarrier.Network
open FinLaw SpatialBarrier.Frame Entry Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q : S → ℝ} {m : ℕ} {κ : ℝ}
    (d : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {X D H Z ρ W B₀ V : ℝ}

variable [NeZero n]


set_option maxHeartbeats 3600000 in
theorem PatchData.scaledCost [Nonempty β] {Y : A → F → ℕ}
    (h : N.Balanced q) (fam : terminalFamily (departureSupport (N.departure A)) F)
    (path : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun x (k : F) => x ∈ k.val) j (Y j))
    (cut : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (pick : ∀ k : F, N.Picks A k.val (p k))
    (κp : 0 < κ) (mp : ∀ i, 0 < M i)
    (g : ValidPrice G X D H Z) (gz : G 0 = 0) (hp : 0 ≤ H) (I : Finset (Fin n))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I)
    {γ c η a Hfee C s₀ Bcorr Dcorr t : ℝ}
    (hlen : ∀ y i, γ*d.length y i ≤ 1)
    (small : Fintype.card ↥(N.highClasses A)*c ≤ γ)
    (thin : Fintype.card ↥(N.highClasses A)*η ≤ 1/2)
    (fee : Fintype.card ↥(N.highClasses A)*a ≤ 1)
    (sp : 0 < s₀) (bounds : N.SparseBounds A F q (fun _ => κ) (fun i => M i+2) m Hfee C s₀)
    (dp : 0 ≤ Dcorr) (tp : 0 < t)
    (corr : ∀ (u : Fin n → S → ℝ), (∀ i j, 0 < u i j) → Plateau A M κ t u →
      ∀ i, fderiv ℝ (N.localDonor A F (fun j => M j+2) m Hfee (fun _ => 1))
        (u i) (N.field (u i)) ≤ N.donorBill A F (u i) q (fun j => M j+2) m Hfee Bcorr Dcorr)
    (vp : 1 ≤ V)
    (reg : (d.selection e p r kp big pp (fun _ => 1)).Regular (residentBox A M κ))
    (rp : 0 < ρ) (wp : 1 ≤ W) (B₀ : ℝ) (R : ℕ)
    {Csrc Ksrc : ℝ} (cp : 0 ≤ Csrc) (ks : 0 ≤ Ksrc) (stepC : ℝ)
    {w₀ : ℝ} (w : 1 ≤ w₀) (z₀ : ℝ) :
    d.ScaledCost e p r kp big pp reg q G I X D H ρ W B₀ R V w₀ z₀ Hfee Bcorr c η a stepC Csrc Ksrc := by
  classical
  unfold PatchData.ScaledCost
  extract_lets D₀ b
  have compact : IsCompact (residentBox A M κ) := isCompact_Icc
  have pp' : ∀ i, i ∉ A → 0 < M i+2 := fun i _ => by have := mp i; positivity
  have f (i) (hi : i ∈ I) := (mark (e i)).mpr (by simpa only [e.symm_apply_apply] using! hi)
  obtain ⟨ε₀,C₁,e₀,c₁,marked⟩ := markedCaps (n := n) h κp pp'
  obtain ⟨ε₁,e₁,C₂,c₂,selected⟩ := D₀.markedSum h fam κp pp' I f reg wp
  obtain ⟨ε₂,e₂,extra⟩ := d.extraReady e p r kp big pp fam path pick compact
    (fun _ hu => residentBoxPos κp hu) (fun _ hu i _ => hu.2 i) pp' sp bounds
    g gz hp I vp zero_le_one
  let C₃ := max Csrc (max C₁ C₂)
  have c₃ : 0 ≤ C₃ := le_max_of_le_left cp
  have pay := d.classBudget e p r kp big pp path h fam cut pick g I κ W B₀ R rp c₃
    stepC compact hp mark hlen
  obtain ⟨L,lp,cost⟩ := d.orbitPayment e p r kp big pp I h fam pay reg
  let s := min 1 (min t (min ε₀ (min ε₁ ε₂)))
  refine ⟨L+Dcorr+Fintype.card ↥(N.highClasses A)*Ksrc,by positivity,s,
    lt_min one_pos (lt_min tp (lt_min e₀ (lt_min e₁ e₂))),min_le_left _ _,?_⟩
  intro s' _ ss δ δp δs z u up hu pl T J je primary ts plat R₁ A' R' E' B' pre res ex choice
  simp only [s,le_min_iff] at ss
  obtain ⟨su,st,s₀',s₁,s₂⟩ := ss
  have jp := primary.jp
  let a₀ : Fin n → β := fun _ => Classical.arbitrary _
  have credit := extra (fun _ => 1) reg u hu up δ a₀ T J w₀ z₀ R₁ A' R' stepC E' B'
    δp (δs.trans su) w (ts.trans s₂) primary pre
  rw [one_mul] at credit
  obtain ⟨Y,free,large,low,each⟩ := classChoiceSet _ _ choice
  have mk := marked primary w up (ts.trans s₀')
  have h₁ : C₁*J ≤ C₃*J :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) jp
  have h₂ : C₂*J ≤ C₃*J :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) jp
  have h₃ : Csrc*J ≤ C₃*J := mul_le_mul_of_nonneg_right (le_max_left _ _) jp
  have item := cost u z s' δ J X R' E' B' a₀ Y je δp plat hu up primary.ub free large
    (fun σ l => (selected (plat σ) s₁ jp (fun i => primary.paid (σ i)) l).trans h₂)
    (fun i mi ma k => (mk i mi ma k).trans h₁)
    (fun y hy i mi h k => (low y hy i mi h k).trans h₃)
    (fun σ => (pre σ).step)
  have orbit := correctionOrbit N u (fun l v => (D₀.raw l v).kernel D₀.T G I δ) b _
    (corr u up (pl.mono st))
  have bill := h.classCorrection (A := A) (F := F) (M := D₀.cap) (m := m)
    (H := Hfee) (B := Bcorr) u dp primary.paid
  have gp : 0 ≤ N.feeMean A F u D₀.cap m Hfee := feeMean_nonneg up
  exact classAbsorption (fun y => D₀.classMean reg u hu up G I δ (highRoot y) (decide (y ∈ Y)))
    (N.inletMean A F u D₀.cap m Hfee) res ex gp orbit item bill credit small thin fee each

end SpatialBarrier.Network

end


/-! ### ScaledFace (Part21) -/


section

open Filter Topology Set Real Equiv
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame Network Network.Selection

universe us ue
variable {S : Type us} {E : Type ue} [Fintype S] [Fintype E] [DecidableEq S]

set_option maxHeartbeats 5500000 in
theorem scaledFaces (N : Network S E) : ScaledPlans N := by
  classical
  intro q h A ne cut κ kp M mp F _ fam Y c leaf _ p pick r n e np
  have : NeZero n := ⟨np.ne'⟩
  let U := residentBox A M κ
  let L := fun _ : S => κ
  let M₀ := fun i => M i + 2
  have lp : ∀ i, i ∉ A → 0 < L i := fun _ _ => kp
  have pos : ∀ i, i ∉ A → 0 < M₀ i := fun i _ => by unfold M₀; linarith only [mp i]
  have compact : IsCompact U := isCompact_Icc
  have lower : ∀ u ∈ U, ∀ i, i ∉ A → 0 < u i := fun _ x => residentBoxPos kp x
  have ub : ∀ u ∈ U, ∀ i, i ∉ A → u i ≤ M₀ i := fun _ x i _ => x.2 i
  obtain ⟨I,mark,marked⟩ := markedSlots N e
  obtain ⟨roots,supp,high,mem⟩ := highTests N A
  obtain ⟨m,γ,O,P₀,gp,op,pp,trials⟩ :=
    (h.classTrials fam c cut lp pos compact lower ub e I mark).exists
  refine ⟨m,?_⟩
  intro β inst non d
  obtain ⟨γ₀,g₀,len⟩ := d.lengthRate
  obtain ⟨c₀,η,a,cp,ep,ap,small,thin,fee⟩ := classFractions ↥(N.highClasses A) g₀
  obtain ⟨G,X,D,H,Z,_,_,_,g,hp,gz,_,_,_,_,w,V,C,B₁,τ,R₀,wp,vp,_,wt,τp,rp,exactPlan⟩ :=
    h.exactPlan (e := e) fam pick r c leaf cut roots supp high lp pos compact lower ub d
      (fun _ => 1) (fun _ _ => ⟨zero_le_one,le_rfl,contDiffAt_const⟩) I marked (le_refl (1:ℝ))
  obtain ⟨R,Dmin,Bstar,rr,_,bs,upper⟩ :=
    d.nonexactSetup e p r h fam pick c lp pos compact lower ub g I marked hp vp wt rp cp ep
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*P₀),
    sparseLate fam c cut h lp pos m,plateauCorrection ne fam c cut h kp mp m]
    with Hfee hf big sparse corr
  obtain ⟨cost,bounds⟩ := sparse.exists
  obtain ⟨s₀,bound,sp⟩ := (bounds.and (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin)).exists
  obtain ⟨Bcorr,bp,Dcorr,dp,_,_,t,tp,dr⟩ := corr
  obtain ⟨ε,H₀,εp,εu,h₀,trial⟩ := trialBounds (trials Hfee Bstar hf big bs)
  obtain ⟨Bmin,P,bmin,pmin,price⟩ := upper ε εp εu
  obtain ⟨K,k,plan⟩ := exactPlan R H₀ c₀ rr h₀ cp
  let B := max Bmin (K+1)
  have bk : K < B := (lt_add_one K).trans_le (le_max_right _ _)
  obtain ⟨A',α,reg,ready,ex⟩ := plan K B P k bk pmin le_rfl
  let S₀ := d.selection e p r k bk pmin (fun _ => 1)
  let E' := X+3-log (min 1 ((B-K)/P))
  refine ⟨K,B,P,k,bk,pmin,G,I,X,D,H,Z,g,gz,hp,?_⟩
  have hi : S₀.UpperReady reg q L G I κ X D H w 1 R V A' (K/P) C E' B₁ c₀ η ε Bstar
      (a/(3*O+1)) (Bcorr/γ) Dmin m := by
    intro ρ W j ρp wp'
    obtain ⟨σ,KJ,σp,kj,gain⟩ := price K B P k bk pmin (le_max_left _ _) le_rfl
      A' α ρ W j ρp wp' (K/P) C E' (a/(3*O+1)) (Bcorr/γ) (by positivity) (by positivity)
    refine ⟨σ,KJ,σp,kj,?_⟩
    intro s B₀ u hu up δ T J δp δu st jt prim prep data
    exact gain κ s B₀ (fun _ => 1) reg u hu up δ w 1 T J δp δu wp st jt prim prep data
  suffices ScaledPlan d e p r k bk pmin G I Hfee Entry.uniform q X D H by
    have wgt : (Entry.uniform : Fin n → ℝ) = (fun _ => (n:ℝ)⁻¹) := by
      funext i
      simp only [Entry.uniform,Fintype.card_fin]
    rw [wgt] at this
    exact this
  apply d.scaledAssembly e p r k bk pmin (Bcorr := Bcorr) (a := a) reg wp le_rfl τp ready hi
  · intro KJ y
    exact (ex _ (mem y) η C ep).branchEstimate h fam c cut lp pos wp le_rfl (trial y)
      gp op pp hf εp le_rfl ap.le Bcorr KJ
  intro ρ W B₀ j ρp wp' _ Csrc Ksrc cs ks
  exact d.scaledCost e p r k bk pmin h fam c cut pick kp mp g gz hp I mark len small thin fee
    sp bound dp tp (fun u up pl i => (dr n u up pl i).1) vp reg ρp wp' B₀ j cs ks C wp 1

end SpatialBarrier.Entry

end


