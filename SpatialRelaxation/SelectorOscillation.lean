module

public import SpatialRelaxation.SelectorRate

/- Adapted from Spatial.Parts 12–16 of spatial-global-attractor (Apache-2.0).
Finite-dimensional estimates for the signed multipoint reaction. -/
@[expose] public section

/-! ### ChartBridgeMatrices (Part12) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


theorem principalFace {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (n : ℕ) :
    (∀ j i : donors A F, 0 ≤ N.inverseField A F M n u j i) ∧
    (∀ j i : donors A F, ∑ k : donors A F, N.inverseField A F M n u j k *
      N.faceMatrix A F u M n k.val i.val = if j = i then -1 else 0) ∧
    (∀ j i : donors A F, j ≠ i → 0 ≤ N.faceMatrix A F u M n j.val i.val) := by
  have h := N.physicalRouting A (donors A F) p ub
  have m := h.mixed (completionEscape c)
  refine ⟨?_,?_,?_⟩
  · intro j i
    let f := fun a => if j.val = a then (1:ℝ) else 0
    have z (a) : 0 ≤ f a := by unfold f; split <;> norm_num
    exact div_nonneg ((m.solve n f z).2 i.val) (zero_lt_one.trans h.large).le
  · intro j i
    have w := (physicalInverse c p ub n).2.2 j.val j.property i.val
    rw [← Finset.sum_attach] at w
    simpa only [Subtype.val_inj] using! w
  intro j i ne
  unfold faceMatrix donorMatrix drift
  rw [ite_eq_right (show j.val ≠ i.val from fun t => ne (Subtype.ext t)),sub_zero]
  exact mul_nonneg (zero_lt_one.trans h.large).le (h.nonneg _ _)

theorem inverseFlat {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i ∧ u i < M i) (n : ℕ)
    (j i : donors A F) (h : N.inverseField A F M n u j i = 0) :
    fderiv ℝ (fun v => N.inverseField A F M n v j i) u = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  have ev : ∀ᶠ y in 𝓝 u, ∀ i, i ∉ A → 0 < y i ∧ y i ≤ M i := by
    apply eventually_all.mpr
    intro l
    by_cases b : l ∈ A
    · exact Eventually.of_forall fun _ g => False.elim (g b)
    have a := (continuous_apply l : Continuous (fun y : S → ℝ => y l)).tendsto u
    filter_upwards [a.eventually (lt_mem_nhds (p l b).1),
      a.eventually (gt_mem_nhds (p l b).2)] with y t k
    exact fun _ => ⟨t,le_of_lt k⟩
  exact ev.mono fun y b => h.trans_le ((principalFace c
    (fun l t => (b l t).1) (fun l t => (b l t).2) n).1 j i)

end SpatialBarrier.Network

end


/-! ### HitPayment (Part12) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {A : Finset S} {F : Finset (Finset A)} {q M u : S → ℝ} {r : S → ℕ} {m : ℕ}

theorem Balanced.endPayment {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (high : 2 ≤ ∑ j ∈ A, r j) (e : Fin m ≃ ↥F) (I : Finset (Fin m))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) → e.symm k ∈ I)
    (Z : F → ℝ) (n : ℕ) {h s L : ℝ}
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (zp : ∀ k, 0 ≤ Z k)
    (hp : 0 < h) (sp : 0 < s) (su : s ≤ 1) (lp : 0 ≤ L)
    (x : ∀ k : F, ∀ j ∈ k.val, Z k ≤ L*(u j.val+h))
    (y : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) → Z k ≤ L*h)
    (i : S) (b : i ∈ A) (a : i ∉ donors A F) (path : N.linked A r (unitCount i)) :
    -log (s*h) ≤ N.donorPrice A (donors A F) u M n (proxyBill A F e I Z h s) i + log (L+1) := by
  have d := g.terminalBaseline fam high e I mark u Z up zp hp sp su le_rfl lp x y i a
  rw [missingPart,ite_eq_left b,linkMass,ite_eq_left path] at d
  have t := log_le_log (exp_pos _) d
  rw [log_exp,log_mul (by positivity) (mul_pos sp hp).ne'] at t
  rw [pricedLeaf c (fun j _ => up j) ub n _ i a]
  unfold proxyBill
  linarith only [t]

end SpatialBarrier.Network

end


/-! ### ProxyEstimates (Part12) -/


section

open Real Filter Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {m : ℕ}

noncomputable def totals (A : Finset S) (F : Finset (Finset A)) (u : S → ℝ) (k : F) :=
  groupTotal A k.val u

omit [Fintype S] [DecidableEq S] in
theorem memberTotal {u : S → ℝ} (up : ∀ j, 0 < u j) (k : F) (i : A) (b : i ∈ k.val) :
    u i.val ≤ totals A F u k :=
  Finset.single_le_sum (f := fun j : k.val => u j.val.val) (fun j _ => (up j.val.val).le)
    (Finset.mem_univ (⟨i,b⟩ : k.val))

theorem Balanced.proxyEstimates {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (cut : ∀ j, touches A (N.src j) ↔ touches A (N.dst j))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {U : Set (S → ℝ)} (compact : IsCompact U) (p : ∀ u ∈ U, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ U, ∀ i, i ∉ A → u i ≤ M i)
    (e : Fin m ≃ ↥F) (I : Finset (Fin m))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) → e.symm k ∈ I) :
    ∀ᶠ n : ℕ in atTop, ∃ ε ρ C W : ℝ, 0 < ε ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ C ∧ 1 ≤ W ∧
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
      N.ShareBaseline A (donors A F) (N.linkPrice A r u R h)
        (N.billPrice A F u M n e I Z h s) ρ C ∧
      (∀ k, Z k+h ≤ W*(totals A F u k+h)) ∧
      (∀ t, s*h ≤ t → ∀ j ∈ A, j ∉ donors A F → N.linked A r (unitCount j) →
        -log t ≤ N.billPrice A F u M n e I Z h s j + log W) := by
  obtain ⟨ε,B,ep,bp,y⟩ := g.proxyTotal fam lp mp
  filter_upwards [g.proxyShare fam c cut lp mp compact p ub e I mark] with n z
  obtain ⟨δ,ρ,C,dp,rp,ru,cp,f⟩ := z
  refine ⟨min δ ε,ρ,C,B+1,lt_min dp ep,rp,ru,cp,by linarith only [bp],?_⟩
  intro u t r Z R h T s up l a b tube tp tu paid th sp su sh high mass zp small rep
  have hp := a.trans_le b
  have m (k : F) :=
    show (∀ i ∈ k.val, Z k ≤ B*(u i.val+h)) ∧
        ((∃ j ∈ k.val, N.Marked A j.val) → Z k ≤ B*h) by
      obtain ⟨v,vk,vp,vl,vu,vs,vc,vr⟩ := rep k
      rw [vk]
      exact y u h k v up vp vl vu (fun j q => (vs j q).trans (min_le_right _ _)) vc vr
  refine ⟨f u t r Z R h T s up l a b tube tp tu paid th sp su sh high mass zp small ?_,?_,?_⟩
  · intro k
    obtain ⟨v,vk,vp,vl,vu,vs,vc,vr⟩ := rep k
    exact ⟨v,vk,vp,vl,vu,fun j q => (vs j q).trans (min_le_left _ _),vc,vr⟩
  · intro k
    obtain ⟨i,w⟩ := (fam.1 _ k.property).1.1
    have d := memberTotal up k i w
    linarith only [(m k).1 i w,d,mul_le_mul_of_nonneg_left d (zero_le_one.trans bp),up i.val]
  intro v l j mj off path
  exact (neg_le_neg (log_le_log (mul_pos sp hp) l)).trans
    (g.endPayment fam c high e I mark Z n up (ub u t) zp hp sp su (zero_le_one.trans bp)
      (fun k => (m k).1) (fun k => (m k).2) j mj off path)

end SpatialBarrier.Network

end


/-! ### ChartBridgeActive (Part13) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


structure DriftBox (A : Finset S) (L M : S → ℝ) (s : ℝ) (u : S → ℝ) : Prop where
  pos : ∀ i, 0 < u i
  lower : ∀ i, i ∉ A → L i ≤ u i
  upper : u ≤ M
  tiny : missing A u ≤ s
  nonempty : 0 < missing A u

omit [Fintype S] [DecidableEq S] in
theorem DriftBox.point {s : ℝ} (h : DriftBox A L M s u) (i : S) (hi : i ∈ A) :
    u i ≤ s :=
  (Finset.single_le_sum (f := u) (fun j _ => (h.pos j).le) hi).trans h.tiny

theorem lateUniform {ι : Type*} [Finite ι] {P : ℝ → ℝ → ι → Prop}
    (h : ∀ i, ∀ᶠ C in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), P C s i) :
    ∀ᶠ C in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, P C s i :=
  (eventually_all.mpr h).mono fun _ b => eventually_all.mpr b

def donorActive (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (q L M : S → ℝ)
    (C s : ℝ) (i j : donors A F) :=
  ∀ u, DriftBox A L M s u → ∀ n : ℕ, 0 < N.inverseField A F M n u j i →
    ∀ T v : ℝ, 0 < v → 0 < score (totals A F u) (N.yieldField A F M n u j) T v →
      u i.val ≤ C*(exp (-T)*v+N.dissipation u q) ∧
      (v = u i.val → C*exp (-T) ≤ 1/2 → u i.val ≤ C*N.dissipation u q ∧
        |N.field u i.val| ≤ C*N.dissipation u q)

theorem activeLate {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (hq : ∀ i, 0 < q i) (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∀ᶠ C in atTop, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i j, N.donorActive A F q L M C s i j := by
  refine lateUniform fun i => lateUniform fun j => ?_
  by_cases path : ReflTransGen (N.Transfer A) i.val j.val
  · obtain ⟨ε,H,ep,hp,b⟩ := faceActivity fam c hq lp mp
      (Finset.mem_filter.mp i.property).1 j.property path
    filter_upwards [eventually_ge_atTop (2*H),eventually_ge_atTop (N.speed q M i.val*(2*H+1))]
      with C a d
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ep)] with s se
    intro u box m _ T v vp score
    have z := b u m (totals A F u) v T box.pos box.lower (fun i _ => box.upper i)
      (fun k t => (box.point k t).trans se.le) vp
      (fun _ => Finset.sum_nonneg fun _ _ => (box.pos _).le)
      (fun k i t => memberTotal box.pos k i t) score
    have p := N.entropyPositive hq box.pos
    have w : H ≤ C := by linarith
    refine ⟨z.trans (mul_le_mul_of_nonneg_right w (by positivity)),?_⟩
    rintro rfl t
    obtain ⟨h,l⟩ := activeSpeed hq box.pos box.upper
      ((mul_le_mul_of_nonneg_right w (exp_pos _).le).trans t) z
    exact ⟨h.trans (mul_le_mul_of_nonneg_right a p),l.trans (mul_le_mul_of_nonneg_right d p)⟩
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ u h m p =>
    (path (inverseRoute c (fun i _ => h.pos i) (fun i _ => h.upper i) m j i p.ne')).elim

end SpatialBarrier.Network

end


/-! ### ChartBridgeRates (Part13) -/


section

open Filter Topology Set
open scoped ContDiff
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


def shelf (A : Finset S) (L M : S → ℝ) :=
  Icc (fun i => if i ∈ A then (0:ℝ) else L i) M

omit [Fintype S] in
theorem DriftBox.shelfMem {s : ℝ} (box : DriftBox A L M s u) : u ∈ shelf A L M := by
  refine ⟨fun i => ?_,box.upper⟩
  by_cases b : i ∈ A
  · simpa [b] using! (box.pos i).le
  simpa [b] using! box.lower i b

omit [Fintype S] in
theorem shelfPos (lp : ∀ i, i ∉ A → 0 < L i) (h : u ∈ shelf A L M) :
    ∀ i, i ∉ A → 0 < u i := by
  intro i b
  exact (lp i b).trans_le (by simpa [b] using! h.1 i)

def rateBound (N : Network S E) (q : S → ℝ) (C : ℝ) (f : (S → ℝ) → ℝ) (u : S → ℝ) :=
  f u ∈ Icc 0 C ∧ |fderiv ℝ f u (N.field u)| ≤ C*√(N.dissipation u q)

theorem rateLate (h : N.Balanced q) (f : (S → ℝ) → ℝ)
    (p : ∀ u ∈ shelf A L M, 0 ≤ f u)
    (sm : ∀ u ∈ shelf A L M, ContDiffAt ℝ ∞ f u) :
    ∀ᶠ C in atTop, ∀ u ∈ shelf A L M, (∀ i, 0 < u i) → N.rateBound q C f u := by
  have k : IsCompact (shelf A L M) := isCompact_Icc
  obtain ⟨B,a⟩ := k.exists_bound_of_continuousOn (f := f) (fun x z =>
    (sm x z).continuousAt.continuousWithinAt)
  obtain ⟨J,b⟩ := k.exists_bound_of_continuousOn (f := fderiv ℝ f)
    (fun x z => ((sm x z).continuousAt_fderiv (by decide)).continuousWithinAt)
  obtain ⟨D,dp,d⟩ := Entry.compactField h k
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (J*D)] with C bc jc
  intro x z xp
  refine ⟨⟨p x z,(le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (a x z).trans bc)⟩,?_⟩
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ f x).le_opNorm _).trans ?_
  have jp := (norm_nonneg _).trans (b x z)
  apply (mul_le_mul (b x z) (d x z xp) (norm_nonneg _) jp).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right jc (sqrt_nonneg _)

theorem ratesLate {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (h : N.Balanced q) (lp : ∀ i, i ∉ A → 0 < L i) (M : S → ℝ) (n : ℕ) :
    ∀ᶠ C in atTop, ∀ u ∈ shelf A L M, (∀ i, 0 < u i) →
      (∀ j i, N.rateBound q C (fun y => N.inverseField A F M n y j i) u) ∧
      (∀ j k, N.rateBound q C (fun y => N.yieldField A F M n y j k) u) := by
  have a : ∀ᶠ C in atTop, ∀ j i, ∀ u ∈ shelf A L M, (∀ i, 0 < u i) →
      N.rateBound q C (fun y => N.inverseField A F M n y j i) u := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => rateLate h _ ?_ ?_
    · exact fun _ z => (principalFace c (shelfPos lp z) (fun l _ => z.2 l) n).1 j i
    intro u z
    have w := (physicalInverse c (shelfPos lp z) (fun l _ => z.2 l) n).2.1
    exact contDiffAt_pi.mp (contDiffAt_pi.mp w j.val) i.val
  have b : ∀ᶠ C in atTop, ∀ j k, ∀ u ∈ shelf A L M, (∀ i, 0 < u i) →
      N.rateBound q C (fun y => N.yieldField A F M n y j k) u := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => rateLate h _ ?_ ?_
    · exact fun _ z => (yieldSupport c (shelfPos lp z) (fun l _ => z.2 l) n j.property k).1
    intro u z
    have w := faceSmooth c (shelfPos lp z) (fun l _ => z.2 l) n
    exact contDiffAt_pi.mp (contDiffAt_pi.mp w j.val) k
  filter_upwards [a,b] with C p t
  exact fun u z up => ⟨fun j i => p j i u z up,fun j k => t j k u z up⟩

end SpatialBarrier.Network

end


/-! ### ShareRate (Part13) -/


section

open Real Filter Topology Set
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {q L M : S → ℝ}

noncomputable def shareSpeed (k : Fin n) (u : S → ℝ) (j : (e k).val) :=
  fderiv ℝ (fun x => D.prob k x j) u (N.field u)

theorem shareSum (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k)))
    (g : terminalGroup (departureSupport (N.departure A)) (e k).val)
    {u : S → ℝ} (up : ∀ i, i ∉ A → 0 < u i) :
    ∑ j, D.shareSpeed k u j = 0 := by
  have p : ∀ᶠ x : S → ℝ in 𝓝 u, ∀ i, i ∉ A → 0 < x i := by
    refine eventually_all.mpr fun i => ?_
    by_cases t : i ∈ A
    · exact Eventually.of_forall fun _ h => (h t).elim
    filter_upwards [(continuous_apply i : Continuous (fun v : S → ℝ => v i)).continuousAt.eventually
      (lt_mem_nhds (up i t))] with v h _
    exact h
  have a : HasFDerivAt (fun x => ∑ j, D.prob k x j)
      (∑ j, fderiv ℝ (fun x => D.prob k x j) u) u := by
    apply HasFDerivAt.fun_sum
    intro i _
    have z := contDiffAt_pi.mp (pick.weight g up (D.root (e k))).2.2.2 i
    exact (z.differentiableAt (by decide)).hasFDerivAt
  have z : HasFDerivAt (fun x => ∑ j, D.prob k x j) (0 : (S → ℝ) →L[ℝ] ℝ) u := by
    apply (hasFDerivAt_const (1:ℝ) u).congr_of_eventuallyEq
    exact p.mono fun _ h => (pick.weight g h (D.root (e k))).2.1
  simpa [shareSpeed,sum_apply] using! DFunLike.congr_fun (a.unique z) (N.field u)

theorem shareRate (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (D.pick k))
    (h : N.Balanced q) (lp : ∀ i, i ∉ A → 0 < L i) (M : S → ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ k, ∀ u ∈ shelf A L M, (∀ i, 0 < u i) →
      ∑ j, |D.shareSpeed k u j| ≤ C*√(N.dissipation u q) := by
  refine eventually_all.mpr fun k => ?_
  have p (x) (z : x ∈ shelf A L M) :=
    (pick (e k)).weight (fam.1 _ (e k).property) (shelfPos lp z) (D.root (e k))
  have a : ∀ᶠ C in atTop, ∀ j, ∀ u ∈ shelf A L M, (∀ i, 0 < u i) →
      N.rateBound q C (fun x => D.prob k x j) u :=
    eventually_all.mpr fun j => rateLate h _ (fun x z => ((p x z).1 j).le)
      (fun x z => contDiffAt_pi.mp (p x z).2.2.2 j)
  obtain ⟨B,b⟩ := a.exists
  filter_upwards [eventually_ge_atTop ((Fintype.card ↥(e k).val : ℝ)*B)] with C c
  intro u z up
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (b i u z up).2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right c (sqrt_nonneg _)

end SpatialBarrier.Network.Selection

end


/-! ### CutMotion (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ) (k : Fin n)
    {U : Set (S → ℝ)} {X κ η : ℝ} {R : ℕ}


noncomputable def mask := ∏ j, D.cut (u j)
noncomputable def maskSpeed :=
  ∑ j, (∏ k ∈ Finset.univ.erase j, D.cut (u k))*fderiv ℝ D.cut (u j) (N.field (u j))

theorem cutMotion (d : D.Regular U) (hu : ∀ i, u i ∈ U) (l : ∀ j, ↥(e j).val) :
    fderiv ℝ (fun v => (D.raw l v).χ) u (N.field ∘ u) =
      (independent (D.shares u d hu)).w l *
      (D.maskSpeed u + D.mask u * ∑ i, D.shareSpeed i (u i) (l i)/D.prob i (u i) (l i)) := by
  let c := fun i (r : ℝ) => D.cut (u i+r • N.field (u i))
  let p := fun i (r : ℝ) => D.prob i (u i+r • N.field (u i)) (l i)
  have hc (i) (_ : i ∈ Finset.univ) :
      HasDerivAt (c i) (fderiv ℝ D.cut (u i) (N.field (u i))) 0 :=
    along _ _ ((d.cut _ (hu i)).2.2.differentiableAt (by decide))
  have hp (i) (_ : i ∈ Finset.univ) :
      HasDerivAt (p i) (D.shareSpeed i (u i) (l i)) 0 :=
    along _ _ ((contDiffAt_pi.mp (d.speed i _ (hu i)) (l i)).differentiableAt (by decide))
  have b := (HasDerivAt.fun_finsetProd hc).mul (HasDerivAt.fun_finsetProd hp)
  have z := along u (N.field ∘ u) ((d.smooth l hu).cut.differentiableAt one_ne_zero)
  have eq : (fun r : ℝ => (D.raw l (u+r • (N.field ∘ u))).χ) =
      (fun r => (∏ i, c i r)*(∏ i, p i r)) := by
    funext r
    unfold raw
    simp only [Finset.prod_mul_distrib]
    rfl
  rw [eq] at z
  refine (z.unique b).trans ?_
  simp only [c,p,zero_smul,add_zero,smul_eq_mul,independent,shares,maskSpeed,mask]
  have t (i) :
      (∏ j ∈ Finset.univ.erase i, D.prob j (u j) (l j))*D.shareSpeed i (u i) (l i) =
      (∏ j, D.prob j (u j) (l j))*(D.shareSpeed i (u i) (l i)/D.prob i (u i) (l i)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_assoc,
      mul_div_cancel₀ _ (d.share i _ (hu i) (l i)).1.ne']
  simp_rw [t,← Finset.mul_sum]
  ring

end SpatialBarrier.Network.Selection

end


/-! ### ExchangePayment (Part13) -/


section

open MeasureTheory Set Filter

namespace SpatialBarrier

variable {ι : Type*} [Fintype ι]

/-- Transport the coefficient of the probability derivative between
two members along any admissible directed path. -/
theorem memberPath (J : ι → ι → ℝ) (V : ℝ → ℝ) (y : ι → ℝ)
    (a b τ C c : ℝ) (t0 : 0 ≤ τ) (ta : τ ≤ a) (ab : a ≤ b)
    (mem : ∀ i, y i ∈ Icc a b)
    (hv : AbsolutelyContinuousOnInterval V a b)
    (hd : AbsolutelyContinuousOnInterval (deriv V) a b)
    (curv : ∀ᵐ x ∂volume.restrict (Icc a b),
      0 ≤ deriv (deriv V) x ∧ x^2 * deriv (deriv V) x ≤ C)
    (pos : ∀ i j, 0 ≤ J i j)
    (support : ∀ i j, 0 ≤ V (y i) - V (y j) - deriv V (y j) * (y i - y j))
    (hc : 0 < c) (hC : 0 ≤ C)
    (path : ℕ → ι) (N : ℕ) (edges : ∀ n < N, c ≤ J (path n) (path (n+1))) :
    memberCoeff V τ (y (path 0)) - memberCoeff V τ (y (path N)) ≤
      N * Real.sqrt (2*C * exchangeCost J (V ∘ y) (deriv V ∘ y) y / c) := by
  have localEst (x z : ℝ) (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) (xz : x ≤ z) :=
    memberVariation V x z τ C t0 (ta.trans hx.1) xz
      (hv.mono (by rw [uIcc_of_le xz, uIcc_of_le ab]; exact Icc_subset_Icc hx.1 hz.2))
      (hd.mono (by rw [uIcc_of_le xz, uIcc_of_le ab]; exact Icc_subset_Icc hx.1 hz.2))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1 hz.2) curv)
  let p := fun x => max a (min b x)
  have hp (x : ℝ) : p x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le ab (min_le_left _ _)⟩
  have mono : Monotone (memberCoeff V τ ∘ p) := by
    intro x z h
    exact sub_nonneg.mp (localEst _ _ (hp x) (hp z)
      (max_le_max le_rfl (min_le_min le_rfl h))).1
  have yp (i : ι) : p (y i) = y i :=
    (congrArg (max a) (min_eq_right (mem i).2)).trans (max_eq_right (mem i).1)
  have e := exchangePath J (V ∘ y) (deriv V ∘ y) y (memberCoeff V τ ∘ p)
    mono pos support (2*C) c hc (by positivity) (by
      intro i j _ h
      simp only [Function.comp_apply, yp]
      exact (localEst _ _ (mem j) (mem i) h).2) path N edges
  simpa only [Function.comp_apply, yp] using! e

/-- Centering removes the common coefficient. The error is paid by
any prescribed positive fraction of the exchange dissipation. -/
theorem centeredPayment (h P : ι → ℝ) (Q A η : ℝ) (q0 : 0 ≤ Q) (e : 0 < η)
    (sum : ∑ i, h i = 0) (j : ι)
    (osc : ∀ i, |P i - P j| ≤ A * Real.sqrt Q) :
    |∑ i, h i * P i| ≤ η * Q + (A * ∑ i, |h i|)^2 / (4 * η) := by
  have eq : (∑ i, h i * P i) = ∑ i, h i * (P i - P j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum, zero_mul, sub_zero]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have step (i : ι) : |h i * (P i - P j)| ≤ |h i| * (A * Real.sqrt Q) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (osc i) (abs_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => step i)).trans ?_
  rw [← Finset.sum_mul, ← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4 * η)]
  have sq := sq_nonneg (2 * η * Real.sqrt Q - A * ∑ i, |h i|)
  rw [sub_sq, mul_pow, Real.sq_sqrt q0] at sq
  linarith

end SpatialBarrier

end


/-! ### CenterLine (Part13) -/


section

open Real Set MeasureTheory
namespace SpatialBarrier.Network

theorem centerLine {ι : Type*} [Fintype ι] {f t : ℝ → ℝ} {C L τ δ κ η : ℝ}
    (J : ι → ι → ℝ) (y v : ι → ℝ) (path : ℕ → ι) (m R : ℕ)
    (count : m ≤ R) (kp : 0 < κ) (cp : 0 ≤ C) (cl : C ≤ L) (tp : 0 ≤ τ)
    (dp : 0 < δ) (ep : 0 < η) (lo : τ ≤ y (path m)) (ab : y (path m) ≤ y (path 0))
    (mem : ∀ i, y i ∈ Icc (y (path m)) (y (path 0))) (pos : ∀ i j, 0 ≤ J i j)
    (edges : ∀ a < m, κ ≤ J (path a) (path (a+1)))
    (line : LineData f t C (y (path m)) (y (path 0))) (sum : ∑ i, v i = 0) :
    |∑ i, v i * memberCoeff (outer δ ∘ f) τ (y i)| ≤ η*signedCost J f δ y +
      ((R:ℝ)*√(2*(4*L+400)/κ)*(∑ i, |v i|))^2/(4*η) := by
  obtain ⟨s,j,k⟩ := weakEight ab line cp dp
  have lp := cp.trans cl
  have q := signedCostPos line cp dp mem pos
  have h := memberPath J (outer δ ∘ f) y _ _ τ (4*L+400) κ tp lo ab mem s j
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc,k] with x hx hk
      have z := (lineBounds (line x hx).self_of_nhds cp dp).1
      exact ⟨by linarith only [z,hk.1.1],by linarith only [cl,hk.2]⟩)
    pos (fun i l => lineSupport line cp dp (mem i) (mem l)) kp (by positivity) path m edges
  refine centeredPayment v _ _ _ _ q ep sum (path m) ?_
  intro i
  have a := (lineVariation (mem i).1 (fun x hx => line x
    ⟨hx.1,hx.2.trans (mem i).2⟩) cp dp tp lo).1
  have b := (lineVariation (mem i).2 (fun x hx => line x
    ⟨(mem i).1.trans hx.1,hx.2⟩) cp dp tp (lo.trans (mem i).1)).1
  rw [abs_of_nonneg a]
  refine (sub_le_sub (sub_nonneg.mp b) le_rfl).trans (h.trans ?_)
  rw [mul_assoc (R:ℝ),← sqrt_mul (by positivity : 0 ≤ 2*(4*L+400)/κ),div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (sqrt_nonneg _)

end SpatialBarrier.Network

end


/-! ### ChoiceData (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (D : Selection N A F e ι)
    {G : (Fin n → ℝ) → ℝ} {L X H M : ℝ}

theorem choiceData (I : Finset (Fin n)) (g : ValidPrice G L X H M)
    (hp : 0 ≤ H) (kp : ∀ a i, 0 < (D.T a).K i) :
    ∃ ε > (0:ℝ), ∀ (U : Set (S → ℝ)) (_d : D.Regular U)
      (u : Fin n → S → ℝ) (τ : ℝ),
      (∀ j, u j ∈ U) → (∀ j i, 0 < u j i) → 0 ≤ τ →
      (∀ l, (translate τ 1 (D.raw l u)).total < ε) →
      ∀ k l, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        (∀ j, D.memberInput u τ k j ∈ Icc a b) ∧
        (∃ j, a = D.memberInput u τ k j) ∧ (∃ j, b = D.memberInput u τ k j) ∧
        LineData (D.response u τ k l G I) ((translate τ 1 (D.raw l u)).slotTime k)
          (ScaleData.mixCost D.T X (D.raw l u).p) a b ∧
        0 ≤ ScaleData.mixCost D.T X (D.raw l u).p ∧
        ScaleData.mixCost D.T X (D.raw l u).p ≤ ∑ i, (D.T i).curveMax X := by
  obtain ⟨ε,ep,h⟩ := Profile.choiceSlice D.T I g hp kp
  refine ⟨ε,ep,?_⟩
  intro U d u τ hu up tn sm k l
  have : Nonempty ↥(e k).val := ⟨l k⟩
  let y := D.memberInput u τ k
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  obtain ⟨j,_,hi⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have yp (b) : 0 < y b := add_pos_of_pos_of_nonneg
    (div_pos (up k _) (d.share k _ (hu k) b).1) tn
  let P := translate τ 1 (D.raw l u)
  have p := d.positive l hu up
  have z := d.closed l hu (fun i j => (up i j).le)
  have pp : P.Positive :=
    ⟨fun a => add_pos_of_pos_of_nonneg (p.xp a) tn,
      fun a b => add_pos_of_pos_of_nonneg (p.bp a b) tn,p.wp⟩
  have b : P.slotTime k (y j) < ε := by
    rw [← P.resetTime]
    unfold Profile.total
    rw [show (P.reset k (y j)).x = _ from D.memberReset u τ k l j]
    exact sm _
  have line := h P k (y i) (y j) pp z.cover z.prob z.mass (yp i) b
  have eq : ScaleData.mixCost (P.atPoint D.T pp) X P.p =
      ScaleData.mixCost D.T X (D.raw l u).p := by
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (P.p a * ·) ((P.cover D.T pp z.cover a).maxEq)
  rw [eq] at line
  refine ⟨y i,y j,yp i,lo j (Finset.mem_univ _),fun a =>
    ⟨lo a (Finset.mem_univ _),hi a (Finset.mem_univ _)⟩,⟨i,rfl⟩,⟨j,rfl⟩,line,?_,?_⟩
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (z.prob i) (add_nonneg (abs_nonneg _) zero_le_one)
  refine Finset.sum_le_sum fun i w => mul_le_of_le_one_left
    (add_nonneg (abs_nonneg _) zero_le_one) ?_
  exact (Finset.single_le_sum (fun a _ => z.prob a) w).trans_eq z.mass

end SpatialBarrier.Network.Selection

end


/-! ### FlowPath (Part13) -/


section

namespace SpatialBarrier

theorem StrongRates.walk {ι : Type*} [Fintype ι] {J : ι → ι → ℝ} (s : StrongRates J)
    (i j : ι) : ∃ (p : ℕ → ι) (m : ℕ), p 0 = i ∧ p m = j ∧
      ∀ a < m, 0 < J (p (a+1)) (p a) := by
  induction s.path i j with
  | refl => exact ⟨fun _ => i,0,rfl,rfl,fun a h => (Nat.not_lt_zero a h).elim⟩
  | @tail j k _ e ih =>
    obtain ⟨p,m,h,z,b⟩ := ih
    refine ⟨fun a => if a ≤ m then p a else k,m+1,by simpa using! h,by simp,?_⟩
    intro a ha
    change 0 < J (if a+1 ≤ m then p (a+1) else k) (if a ≤ m then p a else k)
    rw [ite_eq_left (Nat.le_of_lt_succ ha)]
    split
    · exact b a (by omega)
    have : a = m := by omega
    rw [this,z]
    exact e

theorem flowPath {A : Type*} [Fintype A] {B : A → Type*} [∀ k, Fintype (B k)]
    (J : ∀ k, B k → B k → ℝ) (s : ∀ k, StrongRates (J k)) :
    ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧ ∀ k (i j : B k),
      ∃ (p : ℕ → B k) (m : ℕ), m ≤ N ∧ p 0 = i ∧ p m = j ∧
        ∀ a < m, κ ≤ J k (p (a+1)) (p a) := by
  classical
  let X := Σ k, B k × B k
  let Y := {x : X // 0 < J x.1 x.2.2 x.2.1}
  obtain ⟨κ,kp,f⟩ := Frame.commonSmall (fun x : Y => J x.val.1 x.val.2.2 x.val.2.1)
    (fun x => x.property)
  choose p m b h w using fun x : X => (s x.1).walk x.2.1 x.2.2
  refine ⟨κ,∑ x, m x,kp,?_⟩
  intro k i j
  let x : X := ⟨k,i,j⟩
  refine ⟨p x,m x,Finset.single_le_sum (fun y _ => Nat.zero_le (m y))
    (Finset.mem_univ x),b x,h x,?_⟩
  intro a ha
  exact (f ⟨⟨k,p x a,p x (a+1)⟩,w x a ha⟩).le

end SpatialBarrier

end


/-! ### ExchangeLine (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (D : Selection N A F e ι)
    {G : (Fin n → ℝ) → ℝ} {L X H M : ℝ}


def PaidLine (u : Fin n → S → ℝ) (τ δ : ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (X κ : ℝ) (R : ℕ) (k : Fin n) (l : ∀ i, ↥(e i).val) : Prop :=
  let y := D.memberInput u τ k
  let t := (translate τ 1 (D.raw l u)).slotTime k
  let C := ScaleData.mixCost D.T X (D.raw l u).p
  0 ≤ C ∧ C ≤ ∑ i, (D.T i).curveMax X ∧
    0 ≤ D.exchange u τ k l G I δ ∧ (∀ i j, 0 ≤ D.flow u k i j) ∧
    ∃ (path : ℕ → ↥(e k).val) (m : ℕ), m ≤ R ∧
      (∀ a < m, κ ≤ D.flow u k (path a) (path (a+1))) ∧
      0 < y (path m) ∧ y (path m) ≤ y (path 0) ∧
      (∀ i, y i ∈ Icc (y (path m)) (y (path 0))) ∧
      LineData (D.response u τ k l G I) t C (y (path m)) (y (path 0))

theorem exchangeLine (I : Finset (Fin n)) (g : ValidPrice G L X H M)
    (hp : 0 ≤ H) (kp : ∀ a i, 0 < (D.T a).K i)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k))
    {U : Set (S → ℝ)} {v : S → ℝ} (lp : ∀ i, i ∉ A → 0 < v i)
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i) :
    ∃ (ε κ W : ℝ) (R : ℕ), 0 < ε ∧ 0 < κ ∧ 1 ≤ W ∧
      ∀ (u : Fin n → S → ℝ) (τ δ : ℝ), D.Regular U →
      (∀ j, u j ∈ U) → (∀ j i, 0 < u j i) → (∀ j i, i ∉ A → v i ≤ u j i) →
      0 ≤ τ → 0 < δ → (∀ l, (translate τ 1 (D.raw l u)).total < ε) →
      (∀ k i, 1 ≤ W*D.prob k (u k) i) ∧ ∀ k l, D.PaidLine u τ δ G I X κ R k l := by
  classical
  obtain ⟨ε,ep,cost⟩ := D.choiceData I g hp kp
  choose J W strong wp h using fun k : Fin n =>
    (pk (e k)).flowFloor (fam.1 _ (e k).property) lp U compact pos (D.root (e k))
  obtain ⟨κ,R,rp,walk⟩ := flowPath J strong
  have w : 0 ≤ ∑ k, W k := Finset.sum_nonneg fun i _ => zero_le_one.trans (wp i)
  refine ⟨ε,κ,1+∑ k, W k,R,ep,rp,le_add_of_nonneg_right w,?_⟩
  intro u τ δ d hu up lo tn dp sm
  constructor
  · intro k i
    obtain ⟨p,_,b,_⟩ := h k _ (hu k) (lo k) i
    exact b.trans (mul_le_mul_of_nonneg_right
      ((Finset.single_le_sum (fun j _ => zero_le_one.trans (wp j)) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left zero_le_one)) p.le)
  intro k l
  obtain ⟨a,b,ap,ab,mem,⟨i,rfl⟩,⟨j,rfl⟩,line,cp,cu⟩ := cost U d u τ hu up tn sm k l
  obtain ⟨path,m,le,start,finish,edges⟩ := walk k j i
  have f (x y) : J k y x ≤ D.flow u k x y := (h k _ (hu k) (lo k) x).2.2.2 y
  have np (x y) := ((strong k).pos y x).trans (f x y)
  refine ⟨cp,cu,signedCostPos line cp dp mem np,np,path,m,le,
    fun a b => (edges a b).trans (f _ _),?_⟩
  rw [finish,start]
  exact ⟨ap,ab,mem,line⟩

end SpatialBarrier.Network.Selection

end


/-! ### ShareCost (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ) (k : Fin n)
    {U : Set (S → ℝ)} {X κ η : ℝ} {R : ℕ}

noncomputable def shareTerm (l : ∀ j, ↥(e j).val) :=
  D.shareSpeed k (u k) (l k)/D.prob k (u k) (l k) *
    (outer δ ((translate τ 1 (D.raw l u)).mean D.T G I) +
      (D.raw l u).x k*D.slopeAt u G I τ δ k l)

theorem shareCost (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (pick : N.Picks A (e k).val (D.pick (e k)))
    (g : terminalGroup (departureSupport (N.departure A)) (e k).val)
    (kp : 0 < κ) (tp : 0 ≤ τ) (dp : 0 < δ) (ep : 0 < η)
    (line : ∀ l, D.PaidLine u τ δ G I X κ R k l) :
    (independent (D.shares u d hu)).avg (D.shareTerm u G I τ δ k) ≤
      η*(independent (D.shares u d hu)).avg (fun l => D.exchange u τ k l G I δ) +
      ((R:ℝ)*√(2*(4*(∑ i, (D.T i).curveMax X)+400)/κ)*
        (∑ j, |D.shareSpeed k (u k) j|))^2/(4*η) := by
  let p := D.shares u d hu
  let v := D.shareSpeed k (u k)
  let y := D.memberInput u τ k
  let C := ∑ i, (D.T i).curveMax X
  let B := ((R:ℝ)*√(2*(4*C+400)/κ)*(∑ j, |v j|))^2/(4*η)
  have sum := D.shareSum k pick g (fun i _ => up k i)
  have t (l : ∀ j, ↥(e j).val) :
      (p k).avg (fun j => D.shareTerm u G I τ δ k (Function.update l k j)) ≤
        η*D.exchange u τ k l G I δ + B := by
    let f := D.response u τ k l G I
    have eq (j : (e k).val) :
        (p k).w j*D.shareTerm u G I τ δ k (Function.update l k j) =
          -(v j * memberCoeff (outer δ ∘ f) τ (y j)) := by
      have w := (d.share k _ (hu k) j).1
      unfold shareTerm slopeAt
      rw [D.responseFixed u τ k (Function.update l k j) G I l
        (fun i b => Function.update_of_ne b _ _),← D.responseValue]
      have r : (D.raw (Function.update l k j) u).x k = y j-τ := by
        simp [raw,y,memberInput]
      rw [r,Function.update_self]
      change D.prob k (u k) j*(v j/D.prob k (u k) j *
        (outer δ (f (y j)) + (y j-τ)* -deriv (outer δ ∘ f) (y j))) = _
      rw [← mul_assoc,mul_div_cancel₀ _ w.ne']
      unfold memberCoeff
      simp only [Function.comp_apply]
      ring
    obtain ⟨cp,cl,_,np,path,m,le,edges,_,ab,mem,h⟩ := line l
    have lo : τ ≤ y (path m) := le_add_of_nonneg_left
      (div_pos (up k _) (d.share k _ (hu k) _).1).le
    unfold avg
    simp_rw [eq,Finset.sum_neg_distrib]
    exact (neg_le_abs _).trans (centerLine (D.flow u k) y v path m R le kp cp cl tp dp ep
      lo ab mem np edges h sum)
  have a := (independent p).mono t
  rw [resample,FinLaw.add,FinLaw.mul,FinLaw.const] at a
  exact a

end SpatialBarrier.Network.Selection

end


/-! ### ShareMotion (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ) (k : Fin n)
    {U : Set (S → ℝ)} {X κ η : ℝ} {R : ℕ}


omit [∀ i, Fintype (ι i)] in
theorem inverseMotion (d : D.Regular U) (hu : ∀ i, u i ∈ U) (j : (e k).val) :
    fderiv ℝ (fun x => (D.prob k x j)⁻¹) (u k) (N.field (u k)) =
      -D.shareSpeed k (u k) j/(D.prob k (u k) j)^2 := by
  have h := (contDiffAt_pi.mp (d.speed k _ (hu k)) j).differentiableAt (by decide)
  have p := (d.share k _ (hu k) j).1.ne'
  have q := along (u k) (N.field (u k)) (h.inv p)
  have b := (along (u k) (N.field (u k)) h).inv (by simpa using! p)
  simpa [shareSpeed] using! q.unique b

theorem shareMotion (d : D.Regular U) (hu : ∀ i, u i ∈ U) (l : ∀ j, ↥(e j).val) :
    D.shareSpeed k (u k) (l k)/D.prob k (u k) (l k) *
        outer δ ((translate τ 1 (D.raw l u)).mean D.T G I) -
      D.slopeAt u G I τ δ k l * (u k (l k).val.val *
        fderiv ℝ (fun x => (D.prob k x (l k))⁻¹) (u k) (N.field (u k))) =
    D.shareTerm u G I τ δ k l := by
  rw [D.inverseMotion u k d hu]
  unfold shareTerm
  change _ = _ * (_ + (u k (l k).val.val / D.prob k (u k) (l k))*_)
  field_simp [(d.share k _ (hu k) (l k)).1.ne']
  ring

end SpatialBarrier.Network.Selection

end


/-! ### ReactionSplit (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ)
    {U : Set (S → ℝ)} {X κ η : ℝ} {R : ℕ}


noncomputable def bareTerm (l : ∀ j, ↥(e j).val) (k : Fin n) :=
  D.slopeAt u G I τ δ k l *
    ((N.field (u k) (l k).val.val -
      N.exchangeDrift A (e k).val (D.pick (e k)) (u k) (l k))/D.prob k (u k) (l k))

noncomputable def rawTerm (l : ∀ j, ↥(e j).val) (k : Fin n) :=
  D.slopeAt u G I τ δ k l *
    (N.field (u k) (l k).val.val / D.prob k (u k) (l k) +
      u k (l k).val.val*fderiv ℝ (fun x => (D.prob k x (l k))⁻¹) (u k) (N.field (u k)))

noncomputable def testValue (l : ∀ j, ↥(e j).val) :=
  outer δ ((translate τ 1 (D.raw l u)).mean D.T G I)

theorem reactionSplit (d : D.Regular U) (hu : ∀ i, u i ∈ U) (l : ∀ j, ↥(e j).val) (Z : ℝ) :
    fderiv ℝ (fun v => (D.raw l v).χ) u (N.field ∘ u)*D.testValue u G I τ δ l -
      (D.raw l u).χ*((∑ k, D.rawTerm u G I τ δ l k)+Z) =
      (independent (D.shares u d hu)).w l *
      (D.maskSpeed u*D.testValue u G I τ δ l +
        D.mask u*((∑ k, D.shareTerm u G I τ δ k l) -
          (∑ k, D.slopeAt u G I τ δ k l * (N.exchangeDrift A (e k).val (D.pick (e k))
            (u k) (l k)/D.prob k (u k) (l k))) - ((∑ k, D.bareTerm u G I τ δ l k)+Z))) := by
  have m : (D.raw l u).χ = D.mask u * (independent (D.shares u d hu)).w l := by
    change (∏ j, D.cut (u j)*D.prob j (u j) (l j)) = _
    rw [Finset.prod_mul_distrib]
    rfl
  rw [D.cutMotion u d hu l,m]
  have a (k : Fin n) :
      D.shareTerm u G I τ δ k l =
        D.shareSpeed k (u k) (l k)/D.prob k (u k) (l k) * D.testValue u G I τ δ l -
        D.rawTerm u G I τ δ l k +
        D.slopeAt u G I τ δ k l * (N.exchangeDrift A (e k).val (D.pick (e k))
          (u k) (l k)/D.prob k (u k) (l k)) + D.bareTerm u G I τ δ l k := by
    rw [← D.shareMotion u G I τ δ k d hu l]
    unfold rawTerm bareTerm testValue
    ring
  simp_rw [a,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

end SpatialBarrier.Network.Selection

end


/-! ### ExchangeOscillation (Part13) -/


section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier

variable {C δ a b : ℝ} {F t : ℝ → ℝ}

theorem exchangeOscillation {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (y : ι → ℝ)
    (ab : a ≤ b) (h : LineData F t C a b) (c : 0 ≤ C) (r : 0 < δ)
    (mem : ∀ i, y i ∈ Icc a b) (pos : ∀ i j, 0 ≤ J i j)
    {κ : ℝ} (kp : 0 < κ) (path : ℕ → ι) (N : ℕ)
    (edges : ∀ n < N, κ ≤ J (path n) (path (n+1)))
    {u v : ℝ} (hu : y (path N) ≤ u) (hv : v ≤ y (path 0)) (uv : u ≤ v)
    {K Q W T : ℝ} (k : 0 ≤ K) (qp : 0 ≤ Q)
    (ratio : outerWeight δ (F u)/F u ≤ K^2*(W/T))
    (share : exchangeCost J ((outer δ ∘ F) ∘ y) (deriv (outer δ ∘ F) ∘ y) y / κ ≤ K^2*Q) :
    |outerWeight δ (F u)-outerWeight δ (F v)| ≤
      56*N*K^2*√(Q*W/T) := by
  have l : LineData F t C u v := fun x hx =>
    h x ⟨(mem _).1.trans (hu.trans hx.1),hx.2.trans (hv.trans (mem _).2)⟩
  rw [abs_of_nonneg (weightDrop uv l r).1]
  refine (pathWeight J y ab h c r mem pos kp path N edges hu hv uv).trans ?_
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ratio)
    (by norm_num : (0:ℝ) ≤ 56)) (mul_le_mul_of_nonneg_left (sqrt_le_sqrt share)
      (Nat.cast_nonneg N)) (by positivity) (by positivity)) ?_
  rw [sqrt_mul (sq_nonneg K),sqrt_mul (sq_nonneg K),sqrt_sq k,mul_div_assoc Q W T,
    sqrt_mul qp]
  exact le_of_eq (by ring)

end SpatialBarrier

end


/-! ### ChoiceChain (Part13) -/


section

namespace SpatialBarrier

variable {A : Type*} [Fintype A] {B : A → Type*}

theorem choiceChain (W : (∀ i, B i) → ℝ) (C : A → ℝ)
    (step : ∀ i (x y : ∀ j, B j), (∀ j, j ≠ i → x j = y j) → |W x-W y| ≤ C i)
    (x y : ∀ i, B i) :
    |W x-W y| ≤ ∑ i, C i := by
  classical
  suffices h : ∀ s : Finset A, ∀ z : ∀ i, B i, (∀ j, j ∉ s → z j = y j) →
      |W z-W y| ≤ ∑ i ∈ s, C i from h Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    have e : z = y := funext fun j => hz j (by simp)
    simp [e]
  | @insert i s hi ih =>
    intro z hz
    let u := fun j => if j = i then y j else z j
    have a : |W z-W u| ≤ C i := step i z u fun j ne => (ite_eq_right ne).symm
    have b : |W u-W y| ≤ ∑ j ∈ s, C j := by
      apply ih
      intro j hj
      unfold u
      split
      · rfl
      next ne => exact hz j (by simp [ne,hj])
    rw [Finset.sum_insert hi]
    exact (abs_sub_le _ (W u) _).trans (add_le_add a b)

theorem FinLaw.nodeCost {X : Type*} [Fintype X] (p : FinLaw A) (q : A → FinLaw X)
    (Q : A → X → ℝ) (pos : ∀ i j, 0 ≤ Q i j) (i : A) (j : X) :
    p.w i*(q i).w j*Q i j ≤ p.avg (fun a => (q a).avg (Q a)) := by
  have h (a) : 0 ≤ (q a).avg (Q a) :=
    Finset.sum_nonneg fun b _ => mul_nonneg ((q a).pos b) (pos a b)
  have l : (q i).w j * Q i j ≤ (q i).avg (Q i) :=
    Finset.single_le_sum (f := fun b => (q i).w b*Q i b)
      (fun b _ => mul_nonneg ((q i).pos b) (pos i b)) (Finset.mem_univ j)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left l (p.pos i)).trans
    (Finset.single_le_sum (f := fun a => p.w a*(q a).avg (Q a))
      (fun a _ => mul_nonneg (p.pos a) (h a)) (Finset.mem_univ i))

end SpatialBarrier

end


/-! ### MemberOscillation (Part13) -/


section

open Real Set
namespace SpatialBarrier

variable {A D : Type*} [Fintype A] [Fintype D] {B : A → Type*} [∀ i, Fintype (B i)]
    [DecidableEq A]

theorem memberOscillation (p : FinLaw D) (q : D → FinLaw (∀ i, B i))
    (Q W : D → (∀ i, B i) → ℝ) (pos : ∀ d x, 0 ≤ Q d x)
    (d : D) (x y : ∀ i, B i) {δ K κ W₀ T : ℝ} (N : ℕ)
    (r : 0 < δ) (kp : 0 < κ) (k : 0 ≤ K)
    (lower : ∀ z, 1 ≤ K^2*κ*(p.w d*(q d).w z))
    (line : ∀ i (z w : ∀ j, B j), (∀ j, j ≠ i → z j = w j) →
      ∃ (F t : ℝ → ℝ) (C a b : ℝ) (J : B i → B i → ℝ) (Y : B i → ℝ) (path : ℕ → B i) (m : ℕ), m ≤ N ∧
      a ≤ b ∧ LineData F t C a b ∧ 0 ≤ C ∧ (∀ j, Y j ∈ Icc a b) ∧
      (∀ j l, 0 ≤ J j l) ∧ (∀ n < m, κ ≤ J (path n) (path (n+1))) ∧
      Y (path m) ≤ min (Y (z i)) (Y (w i)) ∧ max (Y (z i)) (Y (w i)) ≤ Y (path 0) ∧
      (∀ j, outerWeight δ (F (Y j))/F (Y j) ≤ K^2*(W₀/T)) ∧
      exchangeCost J ((outer δ ∘ F) ∘ Y) (deriv (outer δ ∘ F) ∘ Y) Y ≤ Q d z ∧
      W d z = outerWeight δ (F (Y (z i))) ∧ W d w = outerWeight δ (F (Y (w i)))) :
    |W d x-W d y| ≤ (Fintype.card A : ℝ)*(56*N*K^2)*
      √(p.avg (fun e => (q e).avg (Q e))*W₀/T) := by
  let R := p.avg (fun e => (q e).avg (Q e))
  have rp : 0 ≤ R := Finset.sum_nonneg fun i _ => mul_nonneg (p.pos i)
    (Finset.sum_nonneg fun j _ => mul_nonneg ((q i).pos j) (pos i j))
  rw [mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply choiceChain
  intro i z w same
  obtain ⟨F,t,C,a,b,J,Y,path,m,ml,ab,h,c,mem,jp,edges,lo,hi,ratio,pay,zv,wv⟩ := line i z w same
  have bill : Q d z / κ ≤ K^2*R := by
    apply (div_le_iff₀ kp).mpr
    calc
      _ ≤ (K^2*κ*(p.w d*(q d).w z))*Q d z := le_mul_of_one_le_left (pos d z) (lower z)
      _ = K^2*κ*(p.w d*(q d).w z*Q d z) := by ring
      _ ≤ K^2*κ*R := mul_le_mul_of_nonneg_left (p.nodeCost q Q pos d z) (by positivity)
      _ = _ := by ring
  have share := (div_le_div_of_nonneg_right pay kp.le).trans bill
  rw [zv,wv]
  rcases le_total (Y (z i)) (Y (w i)) with e|e
  · rw [min_eq_left e] at lo
    rw [max_eq_right e] at hi
    refine (exchangeOscillation J Y ab h c r mem jp kp path m edges lo hi e k rp (ratio _) share).trans ?_
    gcongr
  rw [min_eq_right e] at lo
  rw [max_eq_left e] at hi
  rw [abs_sub_comm]
  refine (exchangeOscillation J Y ab h c r mem jp kp path m edges lo hi e k rp (ratio _) share).trans ?_
  gcongr

end SpatialBarrier

end


/-! ### SampleFloor (Part13) -/


section

namespace SpatialBarrier.FinLaw

open Real
variable {A : Type*} [Fintype A] [DecidableEq A]
    {B : A → Type*} [∀ i, Fintype (B i)]

theorem sampleFloor (D : Type*) [Fintype D] [Nonempty D] {W κ H : ℝ}
    (wp : 1 ≤ W) (kp : 0 < κ) :
    ∃ K : ℝ, H ≤ K ∧ ∀ (p : ∀ i, FinLaw (B i)), (∀ i j, 1 ≤ W*(p i).w j) →
    ∀ d : D, ∀ l, 1 ≤ K^2*κ*((uniform D).w d*(independent p).w l) := by
  let n : ℝ := Fintype.card D
  have np : 0 < n := by unfold n; positivity
  let b := W^(Fintype.card A)
  have bp : 0 ≤ b := pow_nonneg (zero_le_one.trans wp) _
  let K := max H (√(b*n/κ))
  have z : b*n ≤ K^2*κ := by
    rw [← div_le_iff₀ kp]
    exact (sq_sqrt (by positivity : 0 ≤ b*n/κ)).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) _)
  refine ⟨K,le_max_left _ _,?_⟩
  intro p low d l
  have h : 1 ≤ b*(independent p).w l := by
    have v := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : A => (1:ℝ))
      (g := fun i => W*(p i).w (l i)) (fun _ _ => zero_le_one) (fun i _ => low i _)
    simpa only [Finset.prod_const_one,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      b,independent] using v
  refine h.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by
    change b ≤ K^2*κ*n⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ np]
    exact z) ((independent p).pos _)

end SpatialBarrier.FinLaw

end


/-! ### ChoiceOscillation (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    {G : (Fin n → ℝ) → ℝ} {L X H M : ℝ}


open FinLaw Equiv

noncomputable def commonCost (u : Fin n → S → ℝ) (τ δ : ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (l : ∀ i, ↥(e i).val) :=
  ∑ k, D.exchange u τ k l G I δ

theorem choiceOscillation (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    {κ W H : ℝ} (wp : 1 ≤ W) (kp : 0 < κ) (hp : 0 ≤ H) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin n → S → ℝ) (δ T W₀ X : ℝ)
      (p : Perm (Fin n) → ∀ i, FinLaw (e i).val),
      0 < δ → 0 ≤ W₀/T → (∀ σ i j, 1 ≤ W*(p σ i).w j) →
      (∀ (σ : Perm (Fin n)) k l, D.PaidLine (u ∘ σ) 0 δ G I X κ R k l) →
      (∀ (σ : Perm (Fin n)) l, outerWeight δ ((D.raw l (u ∘ σ)).mean D.T G I) /
        (D.raw l (u ∘ σ)).mean D.T G I ≤ H^2*(W₀/T)) →
      ∀ (σ : Perm (Fin n)) x y, |outerWeight δ ((D.raw x (u ∘ σ)).mean D.T G I) -
          outerWeight δ ((D.raw y (u ∘ σ)).mean D.T G I)| ≤
        C*√((FinLaw.uniform (Perm (Fin n))).avg (fun ν =>
          (independent (p ν)).avg (D.commonCost (u ∘ ν) 0 δ G I))*W₀/T) := by
  obtain ⟨K,hk,floor⟩ := sampleFloor (B := fun i => ↥(e i).val) (Perm (Fin n)) (H := H) wp kp
  refine ⟨(Fintype.card (Fin n) : ℝ)*(56*R*K^2),by positivity,?_⟩
  intro u δ T W₀ X p dp w0 low paid ratio σ x y
  have cost (ν : Perm (Fin n)) (l : ∀ i, ↥(e i).val) (k) :=
    (paid ν k l).2.2.1
  let W' := fun (ν : Perm (Fin n)) l => outerWeight δ ((D.raw l (u ∘ ν)).mean D.T G I)
  refine memberOscillation (FinLaw.uniform _) (fun ν => independent (p ν))
    (fun ν => D.commonCost (u ∘ ν) 0 δ G I) W' (fun ν l =>
      Finset.sum_nonneg fun k _ => cost ν l k) σ x y R dp kp (hp.trans hk)
    (floor (p σ) (low σ) σ) ?_
  intro i z w same
  obtain ⟨cp,_,_,pos,path,m,ml,edges,_,ab,mem,h⟩ := paid σ i z
  refine ⟨D.response (u ∘ σ) 0 i z G I,_,_,_,_,D.flow (u ∘ σ) i,
    D.memberInput (u ∘ σ) 0 i,path,m,ml,ab,h,cp,mem,pos,edges,
    le_min (mem _).1 (mem _).1,max_le (mem _).2 (mem _).2,?_,?_,?_,?_⟩
  · intro j
    rw [D.responseValue,translateZero]
    exact (ratio σ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hk 2) w0)
  · exact Finset.single_le_sum (f := fun k => D.exchange (u ∘ σ) 0 k z G I δ)
      (fun k _ => cost σ z k) (Finset.mem_univ i)
  · unfold W'
    rw [D.responseValue,translateZero,Function.update_eq_self]
  unfold W'
  rw [D.responseFixed (u ∘ σ) 0 i z G I w same,D.responseValue,translateZero,Function.update_eq_self]

end SpatialBarrier.Network.Selection

end


/-! ### ChoicePayment (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ)
    {U : Set (S → ℝ)} {X κ η : ℝ} {R : ℕ}


theorem choicePayment (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (pick : ∀ k : F, N.Picks A k.val (D.pick k))
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (kp : 0 < κ) (tp : 0 ≤ τ) (dp : 0 < δ) (ep : 0 < η)
    (line : ∀ k l, D.PaidLine u τ δ G I X κ R k l)
    (q m : S → ℝ) (B : ℝ)
    (speed : ∀ i, ∑ j, |D.shareSpeed i (u i) j| ≤ B*√(N.dissipation (u i) q))
    (qp : ∀ i, 0 < q i) :
    (independent (D.shares u d hu)).avg (fun l => ∑ k, D.shareTerm u G I τ δ k l) ≤
      η*(independent (D.shares u d hu)).avg (D.commonCost u τ δ G I) +
      ((R:ℝ)*√(2*(4*(∑ i, (D.T i).curveMax X)+400)/κ)*B)^2/(4*η)*joint N q m u := by
  let p := independent (D.shares u d hu)
  let A₀ := (R:ℝ)*√(2*(4*(∑ i, (D.T i).curveMax X)+400)/κ)
  have h (k : Fin n) : p.avg (D.shareTerm u G I τ δ k) ≤
      η*p.avg (fun l => D.exchange u τ k l G I δ) + (A₀*B)^2/(4*η)*deviation N q m (u k) := by
    refine (D.shareCost u G I τ δ k d hu up (pick (e k)) (fam.1 _ (e k).property)
      kp tp dp ep (line k)).trans (add_le_add le_rfl ?_)
    have nn : 0 ≤ ∑ j, |D.shareSpeed k (u k) j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have g := pow_le_pow_left₀ nn (speed k) 2
    rw [mul_pow,sq_sqrt (N.entropyPositive qp (up k))] at g
    have t : N.dissipation (u k) q ≤ deviation N q m (u k) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    change (A₀*_)^2/(4*η) ≤ _
    rw [mul_pow]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g (sq_nonneg _))
      (by positivity : 0 ≤ 4*η)).trans ?_
    rw [← mul_assoc,← mul_pow,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  have a := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at a
  unfold commonCost joint
  rw [sumAvg,sumAvg]
  exact a

end SpatialBarrier.Network.Selection

end


/-! ### ReactionChoice (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ)
    {U : Set (S → ℝ)} {X κ η : ℝ} {R : ℕ}


theorem reactionChoice (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (pick : ∀ k : F, N.Picks A k.val (D.pick k))
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (kp : 0 < κ) (tp : 0 ≤ τ) (dp : 0 < δ) (ep : 0 < η)
    (line : ∀ k l, D.PaidLine u τ δ G I X κ R k l)
    (q m : S → ℝ) (B : ℝ)
    (speed : ∀ i, ∑ j, |D.shareSpeed i (u i) j| ≤ B*√(N.dissipation (u i) q))
    (qp : ∀ i, 0 < q i)

    (Z : (∀ j, ↥(e j).val) → ℝ) :
    (∑ l, (fderiv ℝ (fun v => (D.raw l v).χ) u (N.field ∘ u)*D.testValue u G I τ δ l -
      (D.raw l u).χ*((∑ k, D.rawTerm u G I τ δ l k)+Z l))) ≤
    D.maskSpeed u*(independent (D.shares u d hu)).avg (D.testValue u G I τ δ) +
      D.mask u*(((R:ℝ)*√(2*(4*(∑ i, (D.T i).curveMax X)+400)/κ)*B)^2/(4*η)*joint N q m u -
        (1-η)*(independent (D.shares u d hu)).avg (D.commonCost u τ δ G I) -
        (independent (D.shares u d hu)).avg (fun l => (∑ k, D.bareTerm u G I τ δ l k)+Z l)) := by
  let p := independent (D.shares u d hu)
  let E₀ := fun (l : ∀ j, ↥(e j).val) k => D.slopeAt u G I τ δ k l * (N.exchangeDrift A (e k).val
    (D.pick (e k)) (u k) (l k)/D.prob k (u k) (l k))
  have eq : p.avg (fun l => ∑ k, E₀ l k) = p.avg (D.commonCost u τ δ G I) := by
    unfold commonCost
    rw [sumAvg,sumAvg]
    exact Finset.sum_congr rfl fun k _ => D.physicalExchange u G I τ δ d hu k (pick (e k))
      (fam.1 _ (e k).property) (fun j _ => up k j)
  have z := D.choicePayment u G I τ δ d hu up pick fam kp tp dp ep line q m B speed qp
  have sub (f g : (∀ j, ↥(e j).val) → ℝ) :
      p.avg (fun l => f l-g l) = p.avg f - p.avg g := by
    simp only [avg,mul_sub,Finset.sum_sub_distrib]
  have pos : 0 ≤ D.mask u := Finset.prod_nonneg fun j _ => (d.cut _ (hu j)).1
  simp_rw [D.reactionSplit u G I τ δ d hu]
  change p.avg (fun l => D.maskSpeed u*D.testValue u G I τ δ l +
    D.mask u*((∑ k, D.shareTerm u G I τ δ k l) - (∑ k, E₀ l k) -
      ((∑ k, D.bareTerm u G I τ δ l k)+Z l))) ≤ _
  rw [p.add,p.mul,p.mul,sub,sub,eq]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) pos)
  unfold p
  linarith only [z]

end SpatialBarrier.Network.Selection

end


/-! ### ReactionDerivative (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ)
    {U : Set (S → ℝ)} {X κ η : ℝ} {R : ℕ}


variable [∀ a, DecidableEq (ι a)] {L D₀ H M : ℝ}

noncomputable def extraRate (l : ∀ j, ↥(e j).val)
    (a : Active D.T G I (translate τ 1 (D.raw l u))) :=
  outerWeight δ ((translate τ 1 (D.raw l u)).mean D.T G I) *
    ∑ i, a.extra (Entry.flow D l 1 u (N.field ∘ u)) i

theorem reactionDerivative (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (pick : ∀ k : F, N.Picks A k.val (D.pick k))
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (kp : 0 < κ) (tp : 0 ≤ τ) (dp : 0 < δ) (ep : 0 < η)
    (line : ∀ k l, D.PaidLine u τ δ G I X κ R k l)
    (q m : S → ℝ) (B : ℝ)
    (speed : ∀ i, ∑ j, |D.shareSpeed i (u i) j| ≤ B*√(N.dissipation (u i) q))
    (qp : ∀ i, 0 < q i)

    (g : ValidPrice G L D₀ H M)
    (a : ∀ l, Active D.T G I (translate τ 1 (D.raw l u))) :
    (∑ l, fderiv ℝ (fun y => (translate τ 1 (D.raw l y)).kernel D.T G I δ) u (N.field ∘ u)) ≤
    D.maskSpeed u*(independent (D.shares u d hu)).avg (D.testValue u G I τ δ) +
      D.mask u*(((R:ℝ)*√(2*(4*(∑ i, (D.T i).curveMax X)+400)/κ)*B)^2/(4*η)*joint N q m u -
        (1-η)*(independent (D.shares u d hu)).avg (D.commonCost u τ δ G I) -
        (independent (D.shares u d hu)).avg (fun l => (∑ k, D.bareTerm u G I τ δ l k)+D.extraRate u G I τ δ l (a l))) := by
  refine le_trans (le_of_eq ?_) (D.reactionChoice u G I τ δ d hu up pick fam kp tp dp ep
    line q m B speed qp (fun l => D.extraRate u G I τ δ l (a l)))
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [selectionSlope D l d hu g dp (a l)]
  simp only [rawTerm,mul_add,Finset.sum_add_distrib,testValue,extraRate]

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighUncapped (Part13) -/


section

open Real MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {n : ℕ} {a t L D H M : ℝ} {G : (Fin n → ℝ) → ℝ}

omit [Fintype ι] in
theorem shortBelow (P : ScaleData n ι) (i : ι) (ap : 0 < a) (short : P.x (P.slot i) ≤ a) :
    P.K i*P.x (P.slot i)*a < P.B i*a^2 := by
  rw [sq,← mul_assoc]
  exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left short (P.kp i)).trans_lt
    (mul_lt_mul_of_pos_right (P.big i) ap)) ap

omit [Fintype ι] in
theorem noJump (P : ScaleData n ι) (i : ι) (ap : 0 < a) (short : P.x (P.slot i) ≤ a)
    (off : ¬ 0 < P.j a i) : P.b i ≤ P.K i*P.x (P.slot i)*a := by
  by_contra! bad
  apply off
  have m : P.K i*P.x (P.slot i)*a < fullCap (P.B i) (P.b i) a :=
    lt_min bad (shortBelow P i ap short)
  rw [ScaleData.j,jumpSize,shortCap,min_eq_right m.le]
  exact div_pos (sub_pos.mpr m) (mul_pos (P.pp i) ap)

noncomputable def unshiftedBase (P : ScaleData n ι) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (k : Fin n) (t : ℝ) :=
  (∫ r, P.meanPrice G (r*t) P.x P.b k ∂doubleLaw) +
    4*(-log t)*(if k ∈ I then 1 else 0)

theorem linearDonor [DecidableEq ι] (P : ScaleData n ι) (g : ValidPrice G L D H M)
    (I : Finset (Fin n)) (i : ι) (tp : 0 < t) (short : P.x (P.slot i) ≤ t)
    (le : P.b i ≤ P.K i*P.x (P.slot i)*t) :
    P.donorBase G I i t = P.w i * unshiftedBase P G I (P.slot i) t := by
  have e (r) (b : r ∈ scaleWindow) : P.b i ≤ P.B i*(r*t)^2 ∧
      P.sizeAt (r*t) P.x P.b i = 0 := by
    have y := (windowScale tp b (mem_of_mem_nhds (bandMem tp))).1
    have a := le.trans (mul_le_mul_of_nonneg_left y.le (mul_nonneg (P.kp _) (P.pos _).le))
    have c := a.trans (shortBelow P i (tp.trans y) (short.trans y.le)).le
    refine ⟨c,?_⟩
    simp [ScaleData.sizeAt,jumpSize,shortCap,fullCap,min_eq_left c,min_eq_left a]
  have gate : capGate (P.B i) (P.b i) t = 1 := by
    refine Eq.trans (b := ∫ _ : ℝ, (1:ℝ) ∂doubleLaw) (integral_congr_ae ?_) (by simp)
    filter_upwards [doubleSupport] with r hr
    exact ite_eq_left (e r hr).1
  have mean : P.donorMean G i t = P.w i * ∫ r, P.meanPrice G (r*t) P.x P.b (P.slot i) ∂doubleLaw := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [doubleSupport] with r hr
    have y := (windowScale tp hr (mem_of_mem_nhds (bandMem tp))).1
    rw [ScaleData.donorSlope,ite_eq_left (e r hr).1,
      (P.movedRange (tp.trans y) P.pos P.bp g.ray g.support i).2.2 (e r hr).2]
  rw [ScaleData.donorBase,gate,mean,unshiftedBase]
  split <;> ring

end SpatialBarrier.Network

end


/-! ### TraceHighResponse (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    (u : Fin n → S → ℝ) (k : Fin n) (l : ∀ j, ↥(e j).val)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))

omit [Fintype β] [∀ i, Fintype (ι i)] in
theorem rawTime (j : (e k).val) :
    (translate 0 1 (D.raw l u)).slotTime k (D.memberInput u 0 k j) =
      (D.raw (Function.update l k j) u).total := by
  rw [← Profile.resetTime,Profile.total,D.memberReset u 0 k l j,translateZero]
  rfl

theorem responseStep (j : (e k).val) (p : (D.raw (Function.update l k j) u).Positive) :
    (fun z => D.response u 0 k l G I (D.memberInput u 0 k j+z)) =
      patchMean (D.raw l u).p (fun i =>
        ((D.raw (Function.update l k j) u).atPoint D.T p i).selectedStep G I
          (D.raw (Function.update l k j) u).total k) := by
  let P := translate 0 1 (D.raw l u)
  let y := D.memberInput u 0 k j
  have a := D.memberReset u 0 k l j
  rw [translateZero (D.raw (Function.update l k j) u)] at a
  have eq (z : ℝ) : (P.reset k (y+z)).x =
      stepPoint (D.raw (Function.update l k j) u).x k z := by
    rw [← a]
    change (P.reset k (y+z)).x = stepPoint (P.reset k y).x k z
    rw [← Profile.resetStep,← Profile.resetStep P k y]
    unfold stepPoint
    rw [add_smul,add_assoc]
  funext z
  unfold response Profile.slice Profile.mean Profile.amount patchMean ScaleData.selectedStep
  rw [Profile.resetTime,Profile.slotTime,← add_assoc]
  rw [← Profile.slotTime,D.rawTime u k l j,eq z,translateZero]
  rfl

end SpatialBarrier.Network.Selection

end


/-! ### RouteExtra (Part13) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] {N : Network S E} {A D : Finset S}
    {i j : S}

theorem routeExtra (h : ReflTransGen (N.route A D) i j) :
    ReflTransGen (fun x y => projectedArrow N.src N.dst (projection A)
      (unitCount x) (unitCount y)) i j ∨
    ∃ k ∈ A, ReflTransGen (N.Production A) (unitCount i) (unitCount j + unitCount k) := by
  induction h with
  | refl => exact .inl .refl
  | @tail a b path edge ih =>
    rcases edge with rfl|⟨_,e,u,w⟩
    · exact ih
    rcases ih with t|⟨k,m,v⟩
    · by_cases y : projection A (N.dst e) = unitCount b
      · exact .inl (t.tail ⟨e,u,y⟩)
      obtain ⟨_,k,m,g⟩ := extraProduct u w y
      exact .inr ⟨k,m,(transferPath (routeTransfer path)).tail g⟩
    have step : ReflTransGen (N.Production A) (unitCount a) (unitCount b) :=
      .single (N.transferOfProjection u w)
    exact .inr ⟨k,m,v.trans (keepCounts step _)⟩

variable [Fintype S] [Fintype E] {q L M : S → ℝ} {F : Finset (Finset A)}

theorem Balanced.donorSmall (h : N.Balanced q)
    (lp : ∀ a, a ∉ A → 0 < L a) (mp : ∀ a, a ∉ A → 0 < M a)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (k : F) (d : i ∈ donors A F) (a : A) (b : a ∈ k.val)
    (path : ReflTransGen (N.route A (donors A F)) i a.val) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (u : S → ℝ) (σ : ℝ),
      (∀ l, 0 < u l) → (∀ l, l ∉ A → L l ≤ u l) → (∀ l, l ∉ A → u l ≤ M l) →
      (∀ l ∈ A, u l ≤ σ) → σ ≤ ε → u i ≤ C*(σ*u a.val + N.dissipation u q) := by
  have m := (Finset.mem_filter.mp d).1
  by_cases z : N.Marked A i
  · obtain ⟨ε,C,p,t,g⟩ := markedBound h.1 lp mp m z
    refine ⟨ε,C,p,t,?_⟩
    intro u σ up l r sm w
    have v := (up i).trans_le (sm i m)
    exact (g u up l r (fun j x => (sm j x).trans w)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_pos v (up _)).le) t)
  obtain ⟨j,x,y⟩ := (routeExtra path).resolve_left
    (h.noUnary fam k d b (routeTransfer path) z)
  obtain ⟨C,p,g⟩ := N.boxExpansion h.1 lp mp y
  refine ⟨1,C,one_pos,p,?_⟩
  intro u σ up l r sm w
  have v := g u up l r (fun j t => (sm j t).trans w)
  rw [monoAdd,missingUnit u m,missingUnit u a.property,missingUnit u x,mul_comm (u a.val)] at v
  exact v.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (sm j x) (up _).le) le_rfl) p)

end SpatialBarrier.Network

end


/-! ### DonorQuadratic (Part13) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)}

omit [Fintype S] in
theorem completionTerminal (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    {a : A} {y : F → ℕ} (c : Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a y) :
    ∃ k : F, ∃ j ∈ k.val, ReflTransGen (N.route A (donors A F)) a.val j.val := by
  induction c with
  | @leaf i k b => exact ⟨k,i,b,.refl⟩
  | @node i w _ e _ ih =>
    obtain ⟨j,p⟩ := N.departureNonzero A cut i w e.1
    obtain ⟨k,l,b,r⟩ := ih j p
    obtain ⟨⟨f,s,rfl⟩,d⟩ := e
    have u : i.val ∈ donors A F := Finset.mem_filter.mpr ⟨i.property,fun g t h x =>
      d g.val g.property ((show t = i from Subtype.ext x) ▸ h)⟩
    have w : 0 < projection A (N.dst f) j.val := by
      simpa [projection,j.property,restrictedCounts] using! p
    exact ⟨k,l,b,r.head (.inr ⟨u,f,projectedUnit s,w⟩)⟩

variable [Fintype E] {q L M : S → ℝ}

theorem Balanced.donorQuadratic (h : N.Balanced q)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (lp : ∀ a, a ∉ A → 0 < L a) (mp : ∀ a, a ∉ A → 0 < M a)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    {Y : A → F → ℕ} (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a)) {i : S} (d : i ∈ donors A F) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (u : S → ℝ) (σ : ℝ),
      (∀ l, 0 < u l) → (∀ l, l ∉ A → L l ≤ u l) → (∀ l, l ∉ A → u l ≤ M l) →
      (∀ l ∈ A, u l ≤ σ) → σ ≤ ε → u i ≤ C*(σ^2 + N.dissipation u q) := by
  have m := (Finset.mem_filter.mp d).1
  obtain ⟨k,j,b,r⟩ := completionTerminal cut (c ⟨i,m⟩)
  obtain ⟨ε,C,p,t,g⟩ := h.donorSmall lp mp fam k d j b r
  refine ⟨ε,C,p,t,?_⟩
  intro u σ up l x sm w
  have v := (up i).trans_le (sm i m)
  rw [sq]
  exact (g u σ up l x sm w).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sm j.val j.property) v.le) le_rfl) t)

end SpatialBarrier.Network

end


/-! ### PhysicalRoot (Part13) -/


section

open Real Set
namespace SpatialBarrier.Network

theorem smallGroupRoot {x X w C W D : ℝ} (xp : 0 ≤ x) (b : x ≤ X)
    (wp : 0 < w) (ww : 1 ≤ W*w) (cp : 0 ≤ C) (t : X ≤ C*D) :
    |√(x/w) - √X| ≤ (√(W*C)+√C)*√D := by
  have w0 : 0 ≤ W := nonneg_of_mul_nonneg_left (zero_le_one.trans ww) wp
  have z : x/w ≤ W*C*D := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.trans t) w0)
    rw [div_le_iff₀ wp]
    linarith only [mul_le_mul_of_nonneg_right ww xp]
  rw [add_mul,← sqrt_mul (mul_nonneg w0 cp),← sqrt_mul cp]
  exact (abs_sub _ _).trans (add_le_add
    (by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_sqrt z)
    (by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_sqrt t))

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {B : Finset A} {p : E → B} {q L M : S → ℝ}

theorem Balanced.physicalRoot (h : N.Balanced q) (pick : N.Picks A B p)
    (g : terminalGroup (departureSupport (N.departure A)) B)
    (lp : ∀ a, a ∉ A → 0 < L a) (mp : ∀ a, a ∉ A → 0 < M a)
    (U : Set (S → ℝ)) (c : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (r i : B) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ u ∈ U, (∀ j, 0 < u j) →
      (∀ j, j ∉ A → L j ≤ u j) → u ≤ M → (∀ j ∈ A, u j ≤ ε) →
      |√(u i.val.val / N.groupWeight A B p r u i) - √(groupTotal A B u)| ≤
        C * √(N.dissipation u q) := by
  by_cases a : ∃ j ∈ B, N.Marked A j.val
  · obtain ⟨ε,K,t,k,m⟩ := h.markedTotal g a lp mp
    obtain ⟨W,_,w⟩ := pick.uniformWeight g U c pos r
    refine ⟨ε,√(W*K)+√K,t,by positivity,?_⟩
    intro u b up l v sm
    have x : u i.val.val ≤ groupTotal A B u :=
      Finset.single_le_sum (f := fun j : B => u j.val.val) (fun j _ => (up j.val.val).le)
        (Finset.mem_univ i)
    exact smallGroupRoot (up _).le x (w u b i).1 (w u b i).2.2 k
      (m u up l (fun j _ => v j) sm)
  push Not at a
  obtain ⟨C,d,e⟩ := h.freeRoot pick g a M U c pos r i
  exact ⟨1,C,one_pos,d,fun u b up _ v _ => e u b up v⟩

end SpatialBarrier.Network

end


/-! ### MemberSmall (Part13) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {i : S}

theorem Balanced.memberSmall (h : N.Balanced q)
    (lp : ∀ a, a ∉ A → 0 < L a) (mp : ∀ a, a ∉ A → 0 < M a)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (k : F) (d : i ∈ donors A F) (j : k.val)
    (path : ∃ a ∈ k.val, ReflTransGen (N.route A (donors A F)) i a.val) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (u : S → ℝ) (σ w : ℝ),
      (∀ l, 0 < u l) → (∀ l, l ∉ A → L l ≤ u l) → (∀ l, l ∉ A → u l ≤ M l) →
      (∀ l ∈ A, u l ≤ σ) → σ ≤ ε → 0 < w → w ≤ 1 →
      u i ≤ C*(σ*(u j.val.val/w) + N.dissipation u q) := by
  obtain ⟨a,b,r⟩ := path
  obtain ⟨ε,C,p,t,g⟩ := h.donorSmall lp mp fam k d a b r
  obtain ⟨K,z,f⟩ := h.terminalCompare lp mp (fam.1 _ k.property) ⟨a,b⟩ j
  refine ⟨min ε 1,C*(K+1),lt_min p one_pos,by positivity,?_⟩
  intro u σ w up l m sm e wp wu
  have sp := (up a.val).trans_le (sm _ a.property)
  have su := e.trans (min_le_right _ _)
  have dp := N.entropyPositive h.1 up
  have x := (div_le_div_of_nonneg_left (up j.val.val).le wp wu)
  rw [div_one] at x
  have y : u a.val ≤ K*(u j.val.val/w + N.dissipation u q) :=
    (f u up l m (fun j t => (sm j t).trans su)).trans
      (mul_le_mul_of_nonneg_left (add_le_add x le_rfl) z)
  refine (g u σ up l m sm (e.trans (min_le_left _ _))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t
  linarith only [mul_le_mul_of_nonneg_left y sp.le,mul_le_of_le_one_left
    (mul_nonneg z dp) su,mul_nonneg sp.le ((up _).le.trans x)]

end SpatialBarrier.Network

end


/-! ### TraceHighActive (Part13) -/


section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {m : ℕ}

theorem jumpCap (P : ScaleData m ι) {a J C T : ℝ} (i : ι)
    (small : P.b i ≤ C*(T*P.x (P.slot i)+J))
    (kp : 2*C*T ≤ P.K i*a) (on : 0 < P.j a i) : P.b i ≤ 2*C*J := by
  have x : P.K i * P.x (P.slot i) * a < P.b i := by
    by_contra! z
    have e : shortCap (P.B i) (P.b i) (P.K i) (P.x (P.slot i)) a =
        fullCap (P.B i) (P.b i) a := min_eq_left ((min_le_left _ _).trans z)
    simp [ScaleData.j,jumpSize,e] at on
  have t := mul_le_mul_of_nonneg_right kp (P.pos (P.slot i)).le
  linarith only [x,t,small]

theorem Balanced.liveJump (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (P : ScaleData m ι) (a T J : ℝ),
      0 ≤ T → T ≤ ε → 0 ≤ J →
      ∀ i, 2*C*T ≤ P.K i*a →
      ∀ (u : S → ℝ) (b : S) (k : F) (j : k.val) (p : ℝ),
        (∀ l, 0 < u l) → (∀ l, l ∉ A → L l ≤ u l) → (∀ l, l ∉ A → u l ≤ M l) →
        (∀ l ∈ A, u l ≤ T) → N.dissipation u q ≤ J → 0 < p → p ≤ 1 →
        b ∈ donors A F → N.reachesGroup A F b k → P.b i = u b →
        u j.val.val / p ≤ P.x (P.slot i) → 0 < P.j a i → P.b i ≤ 2*C*J := by
  classical
  let X := Σ k : F, ↥k.val × {i : S // i ∈ donors A F ∧ N.reachesGroup A F i k}
  choose e B ep bp f using fun v : X => h.memberSmall lp mp fam v.1 v.2.2.property.1
    v.2.1 v.2.2.property.2
  obtain ⟨ε,t,w⟩ := Frame.commonSmall e ep
  let C := ∑ v, B v
  have cp : 0 ≤ C := Finset.sum_nonneg fun v _ => bp v
  refine ⟨ε,C,t,cp,?_⟩
  intro P a T J tp sm jp i kp u b k j p up l m tube paid pp pu mem path amount y on
  let v : X := ⟨k,j,⟨b,mem,path⟩⟩
  have d : B v ≤ C := Finset.single_le_sum (fun x _ => bp x) (Finset.mem_univ v)
  have q' : u b ≤ B v * (T*(u j.val.val/p) + N.dissipation u q) :=
    f v u T p up l m tube (sm.trans (w v).le) pp pu
  refine jumpCap P i ?_ kp on
  rw [amount]
  exact q'.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left y tp) paid) (bp v)).trans
      (mul_le_mul_of_nonneg_right d (add_nonneg (mul_nonneg tp (P.pos _).le) jp)))

end SpatialBarrier.Network

end


/-! ### TraceHighBudget (Part13) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {m : ℕ}

theorem liveBudget (P : ScaleData m ι) {a J C : ℝ} (ap : 0 < a) (jp : 0 ≤ J) (cp : 0 ≤ C)
    (on : ∀ i, 0 < P.j a i → P.b i ≤ 2*C*J) :
    (∀ i, 0 ≤ P.j a i) ∧
    (∑ i, (P.r a i : ℝ)) = (∑ i, P.w i * P.P i) * a ∧
    (∑ i, (P.r a i : ℝ) * P.j a i) ≤ (∑ i, P.w i) * (2*C) * J := by
  have p (i) : 0 ≤ P.j a i := div_nonneg
    (sub_nonneg.mpr (min_le_left _ _)) (mul_pos (P.pp _) ap).le
  refine ⟨p,?_,?_⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ =>
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (P.wp i) (P.pp i).le) ap.le)
  rw [mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (p i).eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact mul_nonneg (P.wp _) (by positivity)
  have cons : P.z a i + (P.r a i : ℝ)*P.j a i = P.w i*fullCap (P.B i) (P.b i) a :=
    capConservation ap (P.pp _) (P.wp _)
  have z : 0 ≤ P.z a i := mul_nonneg (P.wp _) (le_min
    (le_min (P.bp i) (mul_nonneg ((P.kp i).trans (P.big i).le) (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (P.kp _) (P.pos _).le) ap.le))
  exact (le_add_of_nonneg_left z).trans (cons.trans_le
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (on i e)) (P.wp _)))

end SpatialBarrier.Network

end


/-! ### TraceHighMoved (Part13) -/


section

open Real MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {a L D H M : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem dropMoved (P : ScaleData n ι) (g : ValidPrice G L D H M)
    (ap : 0 < a) (i : ι) :
    P.x (P.slot i)*(P.meanPrice G a P.x P.b (P.slot i)-P.movedPrice G a P.x P.b i) ≤
      D*P.j a i := by
  let k := P.slot i
  let f := P.priceAt G a P.x P.b k
  have j : 0 ≤ P.j a i := div_nonneg (sub_nonneg.mpr (min_le_left _ _))
    (mul_pos (P.pp _) ap).le
  have diff (m) : P.x k*(f m-f (m+Pi.single i 1)) ≤ D*P.j a i := by
    obtain ⟨h,p⟩ := P.cloudPos ap P.pos P.bp m
    have l := g.support.step p k j
    have e := stepBound p k j g.smooth (fun v b => (g.ray.2 v b).2)
    have eq : P.cloud a P.x P.b (m+Pi.single i 1) =
        stepPoint (P.cloud a P.x P.b m) k (P.j a i) := jumpShift _ _ _ _ _ _
    unfold f ScaleData.priceAt
    rw [eq]
    exact (mul_le_mul_of_nonneg_right (h k) (sub_nonneg.mpr l.2)).trans
      (by linarith only [l.1,e])
  have r := P.priceRange ap P.pos P.bp g.ray k
  have b (m) := (abs_of_nonneg (r m).1).trans_le (r m).2
  have h : Integrable f (countsLaw (P.r a)) := countBounded b
  have u : Integrable (fun m => f (m+Pi.single i 1)) (countsLaw (P.r a)) :=
    countBounded (fun m => b (m+Pi.single i 1))
  have z := integral_mono ((h.sub u).const_mul (P.x k)) (integrable_const _) diff
  simpa only [Pi.sub_apply,integral_const_mul,integral_sub h u,integral_const,probReal_univ,
    one_smul,f,k,ScaleData.meanPrice,ScaleData.movedPrice] using z

theorem dropOwn (P : ScaleData n ι) (g : ValidPrice G L D H M)
    (ap : 0 < a) {R : ℝ} (rp : 0 ≤ R) (amp : ∀ i, P.K i ≤ R*P.P i) (k : Fin n) :
    P.x k * |P.ownSlope G a P.x P.b k-P.meanPrice G a P.x P.b k| ≤
      D*R*(∑ i, (P.r a i : ℝ)*P.j a i) := by
  rw [ScaleData.ownSlope,add_sub_cancel_left,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (P.pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have dp := g.dp
  have j : 0 ≤ P.j a i := div_nonneg (sub_nonneg.mpr (min_le_left _ _))
    (mul_pos (P.pp _) ap).le
  by_cases b : P.slot i = k
  · subst k
    have p := P.kp i
    have w := P.wp i
    have z := sub_nonneg.mpr (P.movedRange ap P.pos P.bp g.ray g.support i).2.1
    have eq : (P.r a i : ℝ) = P.w i * P.P i * a :=
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg w (P.pp _).le) ap.le)
    rw [Pi.single_eq_same,one_mul,abs_of_nonneg (mul_nonneg (by positivity) z),eq,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (dropMoved P g ap i) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (amp i)
      (show 0 ≤ P.w i*a*D*P.j a i by positivity)]
  rw [Pi.single_eq_of_ne b,zero_mul,abs_zero,mul_zero]
  positivity

end SpatialBarrier.Network

end


/-! ### TraceHighDropBase (Part13) -/


section

open Real MeasureTheory Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {t L D H M R C J : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem dropBase (P : ScaleData n ι) (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (tp : 0 < t) (rp : 0 ≤ R) (amp : ∀ i, P.K i ≤ R*P.P i)
    (cp : 0 ≤ C) (jp : 0 ≤ J) (active : ∀ i, P.K i*P.x (P.slot i)*t ≤ P.b i → P.b i ≤ C*J)
    (k : Fin n) :
    P.x k * |P.selectedBase G I k t-unshiftedBase P G I k t| ≤
      D*R*((∑ i, P.w i)*C*J) := by
  have m : t ∈ scaleBand t := mem_of_mem_nhds (bandMem tp)
  have h := windowInt doubleSupport tp ((P.ownContinuous g.smooth g.ray k).mono
    (fun _ w => tp.trans_le w.1)) m
  have v : Integrable (fun r => P.meanPrice G (r*t) P.x P.b k) doubleLaw :=
    windowInt doubleSupport tp ((P.meanContinuous g.smooth g.ray k id).mono
      (fun _ w => tp.trans_le w.1)) m
  rw [ScaleData.selectedBase,unshiftedBase,add_sub_add_right_eq_sub,ScaleData.ownMean,
    ← integral_sub h v,← abs_of_pos (P.pos k),← abs_mul,← integral_const_mul,← norm_eq_abs]
  conv_rhs => rw [← mul_one (D*R*_),← show doubleLaw.real Set.univ = 1 from probReal_univ]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [doubleSupport] with r hr
  have l := (windowScale tp hr m).1
  have ap := tp.trans l
  have on (i) (b : 0 < P.j (r*t) i) : P.b i ≤ 2*(C/2)*J := by
    rw [show 2*(C/2) = C by ring]
    apply active
    by_contra! z
    have a := z.le.trans (mul_le_mul_of_nonneg_left l.le
      (mul_nonneg (P.kp i) (P.pos _).le))
    have e : shortCap (P.B i) (P.b i) (P.K i) (P.x (P.slot i)) (r*t) =
        fullCap (P.B i) (P.b i) (r*t) := min_eq_left ((min_le_left _ _).trans a)
    simp [ScaleData.j,jumpSize,e] at b
  have j := (liveBudget P ap jp (show 0 ≤ C/2 by positivity) on).2.2
  rw [show 2*(C/2) = C by ring] at j
  rw [norm_eq_abs,abs_mul,abs_of_pos (P.pos k)]
  exact (dropOwn P g ap rp amp k).trans (mul_le_mul_of_nonneg_left j (mul_nonneg g.dp rp))

end SpatialBarrier.Network

end


/-! ### TraceHighActiveCosts (Part13) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} {n : ℕ} {t R C J D : ℝ}

theorem activeCosts (P : ScaleData n ι) (tp : 0 < t) (short : ∀ i, P.x (P.slot i) ≤ t)
    (rp : 0 ≤ R) (amp : ∀ i, P.K i ≤ R*P.P i) (dp : 0 ≤ D)
    (cp : 0 ≤ C) (jp : 0 ≤ J) (active : ∀ i, P.K i*P.x (P.slot i)*t ≤ P.b i → P.b i ≤ C*J)
    (i : ι) :
    t*(P.factor i*(D*P.jumpBudget t i)) ≤ P.w i*(1+R)*D*(C*J) ∧
    0 ≤ P.upperBudget t (2*t) i ∧ t*P.upperBudget t (2*t) i ≤ 4*P.w i*(C*J) := by
  have w := P.wp i
  have p := P.pp i
  have k := P.kp i
  have b := k.trans (P.big i).le
  have y := P.bp i
  refine ⟨?_,?_⟩
  · unfold ScaleData.jumpBudget
    split
    next a =>
      have f : P.factor i ≤ P.w i*(1+R)*P.P i := by
        rw [ScaleData.factor,mul_assoc,add_mul,one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (amp i)) w
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f
        (show 0 ≤ D*(P.b i/(P.P i*t)) by positivity)) tp.le).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (active i a) (by positivity))
      exact le_of_eq (by field_simp)
    simp only [mul_zero]
    positivity
  unfold ScaleData.upperBudget
  split
  next a =>
    have e := a.trans (active i ((shortBelow P i tp (short i)).le.trans a))
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul_of_nonneg_left e w]
  rw [mul_zero]
  exact ⟨le_rfl,by positivity⟩

end SpatialBarrier.Network

end


/-! ### TraceHighActiveScale (Part13) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {n : ℕ} {t R C J D L E τ : ℝ}

theorem activeScale (P : ScaleData n ι) (tp : 0 < t) (short : ∀ i, P.x (P.slot i) ≤ t)
    (rp : 0 ≤ R) (amp : ∀ i, P.K i ≤ R*P.P i) (dp : 0 ≤ D)
    (cp : 0 ≤ C) (jp : 0 ≤ J) (active : ∀ i, P.K i*P.x (P.slot i)*t ≤ P.b i → P.b i ≤ C*J)
    (late : 1 ≤ -log t) (ep : 0 ≤ E) (budget : L+2-log τ ≤ E*(-log t)) (I : Finset (Fin n)) :
    t*(2*P.scaleBudget t (2*t) τ L D + 4*(-log t)*
      ∑ i ∈ Finset.univ.filter (fun i => P.slot i ∈ I), 2*P.upperBudget t (2*t) i) ≤
      (∑ i, P.w i)*(2*(1+R)*D+8*E+32)*(C*J)*(-log t) := by
  have lp := zero_le_one.trans late
  have e := activeCosts P tp short rp amp dp cp jp active
  have bd : t*P.scaleBudget t (2*t) τ L D ≤ (∑ i, P.w i)*((1+R)*D+4*E)*(C*J)*(-log t) := by
    unfold ScaleData.scaleBudget
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨a,b,c⟩ := e i
    have w := P.wp i
    have h := mul_le_mul_of_nonneg_left budget (mul_nonneg tp.le b)
    have v := mul_le_mul_of_nonneg_right c (mul_nonneg ep lp)
    have y := mul_le_mul_of_nonneg_left late (show 0 ≤ P.w i*(1+R)*D*(C*J) by positivity)
    linarith only [a,h,v,y]
  have u : t*(∑ i ∈ Finset.univ.filter (fun i => P.slot i ∈ I), 2*P.upperBudget t (2*t) i) ≤
      (∑ i, P.w i)*8*(C*J) := by
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (s := Finset.univ.filter (fun i => P.slot i ∈ I))
      (g := fun i => P.w i*8*(C*J)) ?_) ?_
    · intro i _
      linarith only [(e i).2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by have := P.wp i; positivity)
  linarith only [bd,mul_le_mul_of_nonneg_right u lp]

end SpatialBarrier.Network

end


/-! ### TraceHighSignedStep (Part13) -/


section

open Real MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {t L D H M R C J E τ B : ℝ} {G : (Fin n → ℝ) → ℝ}

noncomputable def signedLoss (D R E C B : ℝ) :=
  D*R*(B*C) + (B*(2*(1+R)*D+8*E+32)*C+4*C)

theorem signedStep (P : ScaleData n ι) (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (tp : 0 < t) (tu : t ≤ 1) (late : 1 ≤ -log t) (short : ∀ k, P.x k ≤ t)
    (kp : ∀ i, 0 < P.K i) (rp : 0 ≤ R) (amp : ∀ i, P.K i ≤ R*P.P i)
    (cp : 0 ≤ C) (jp : 0 ≤ J) (active : ∀ i, P.K i*P.x (P.slot i)*t ≤ P.b i → P.b i ≤ C*J)
    (credit : 0 ≤ P.controlled I doubleLaw t ∧ P.controlled I doubleLaw t ≤ C*J)
    (weights : ∑ i, P.w i ≤ B)
    (tau : 0 < τ) (one : τ ≤ 1) (floor : ∀ i, τ ≤ (P.B i-P.K i)*t/P.P i)
    (ep : 0 ≤ E) (budget : L+2-log τ ≤ E*(-log t)) (k : Fin n) :
    DifferentiableAt ℝ (P.selectedStep G I t k) 0 ∧
    P.x k * |deriv (P.selectedStep G I t k) 0-unshiftedBase P G I k t| ≤
      signedLoss D R E C B*J*(-log t) := by
  have y (i) := short (P.slot i)
  have b (v) := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  have a := ScaleData.scaleSeven doubleSupport tp y kp tau one floor g.support g.ray.1 b g.smooth
    (fun v hv => (g.ray.2 v hv).2) g.lp g.dp
  have z := ScaleData.numeratorDerivative I doubleSupport tp tu y kp tau one floor g.support
    g.ray.1 b g.smooth (fun v hv => (g.ray.2 v hv).2) g.lp g.dp
  have f := P.jointNumerator tp k I g.support g.smooth g.ray b g.dp a.1 z.1
  have d := activeScale P tp y rp amp g.dp cp jp active late ep budget I
  have p := dropBase P g I tp rp amp cp jp active k
  have l := zero_le_one.trans late
  have dp := g.dp
  have w : 0 ≤ ∑ i, P.w i := Finset.sum_nonneg fun i _ => P.wp i
  have bp := w.trans weights
  have main : t * |deriv (P.numerator G I doubleLaw) t| ≤
      (B*(2*(1+R)*D+8*E+32)*C+4*C)*J*(-log t) := by
    conv_lhs => lhs; rw [← abs_of_pos tp]
    rw [← abs_mul,abs_le]
    have eq := mul_div_cancel₀ (4*P.controlled I doubleLaw t) tp.ne'
    have c := mul_le_mul_of_nonneg_left late (mul_nonneg cp jp)
    have u := mul_le_mul_of_nonneg_right weights
      (show 0 ≤ (2*(1+R)*D+8*E+32)*(C*J)*(-log t) by positivity)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left z.2.1 tp.le,eq,c,credit.2,
        show 0 ≤ B*(2*(1+R)*D+8*E+32)*(C*J)*(-log t) by positivity]
    linarith only [mul_le_mul_of_nonneg_left z.2.2 tp.le,eq,d,u,credit.1,mul_nonneg cp jp,c]
  refine ⟨f.differentiableAt,?_⟩
  rw [f.deriv,add_assoc,add_sub_assoc]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (P.pos k).le).trans ?_
  rw [mul_add]
  have v := (mul_le_mul_of_nonneg_right (short k) (abs_nonneg _)).trans main
  have u := mul_le_mul_of_nonneg_right weights (show 0 ≤ D*R*C*J by positivity)
  have h := mul_le_mul_of_nonneg_left late (show 0 ≤ D*R*(B*C)*J by positivity)
  unfold ScaleData.selectedBase at p
  unfold signedLoss
  linarith only [v,p,u,h]

end SpatialBarrier.Network

end


/-! ### TraceHighPatchDrop (Part13) -/


section

open Real
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {δ C t y K J : ℝ} {f : ℝ → ℝ}

theorem patchDrop (law : FinLaw ι) (g : ι → ℝ → ℝ) (V : ι → ℝ)
    (dp : 0 < δ) (h : SliceAt f C t y)
    (eq : (fun z => f (y+z)) = patchMean law.w g)
    (d : ∀ i, DifferentiableAt ℝ (g i) 0)
    (b : ∀ i, y * |deriv (g i) 0 - V i| ≤ K*J*(-log t)) :
    t*y * |-deriv (outer δ ∘ f) y - outerWeight δ (f y)*law.avg V| ≤ 2*K*J := by
  have p := (sliceDiff h).1
  have w := outerBounds dp p
  have yd := h.1
  have tp := yd.trans_le h.2.1
  have v : t*(-log t)/2 ≤ f y := by simpa using! h.2.2.2.1.1.1
  have j : HasDerivAt (fun z => f (y+z)) (law.avg (fun i => deriv (g i) 0)) 0 := by
    rw [eq]
    exact HasDerivAt.fun_sum fun i _ => (d i).hasDerivAt.const_mul (law.w i)
  have a := unshift j.differentiableAt
  rw [j.deriv] at a
  have m : y * |law.avg (fun i => deriv (g i) 0)-law.avg V| ≤ K*J*(-log t) := by
    unfold FinLaw.avg
    rw [← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) yd.le).trans ?_
    rw [Finset.mul_sum]
    refine le_trans ?_ (law.const (K*J*(-log t))).le
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (law.pos i),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (b i) (law.pos i)
  rw [((outerDerivative dp p).comp y a).deriv,neg_mul,neg_neg,← mul_sub,abs_mul,
    abs_of_pos w.1]
  have z : outerWeight δ (f y)*(t*(-log t)) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_right w.2.1 (mul_nonneg tp.le (zero_le_one.trans h.2.2.1))).trans ?_
    rw [one_div,inv_mul_eq_div,div_le_iff₀ p]
    linarith only [v]
  have k : 0 ≤ K*J := nonneg_of_mul_nonneg_left
    ((mul_nonneg yd.le (abs_nonneg _)).trans m) (zero_lt_one.trans_le h.2.2.1)
  linarith only [mul_le_mul_of_nonneg_left m (mul_nonneg tp.le w.1.le),
    mul_le_mul_of_nonneg_right z k]

end SpatialBarrier.Network

end


/-! ### TraceHighRawDrop (Part13) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    (u : Fin n → S → ℝ) (k : Fin n) (l : ∀ j, ↥(e j).val)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))

structure StepBand {α : Type*} [Fintype α] (P : ScaleData n α) (I : Finset (Fin n))
    (t L R C J E B : ℝ) : Prop where
  tp : 0 < t
  tu : t ≤ 1
  late : 1 ≤ -log t
  short : ∀ k, P.x k ≤ t
  kp : ∀ i, 0 < P.K i
  rp : 0 ≤ R
  amp : ∀ i, P.K i ≤ R*P.P i
  cp : 0 ≤ C
  jp : 0 ≤ J
  active : ∀ i, P.K i*P.x (P.slot i)*t ≤ P.b i → P.b i ≤ C*J
  credit : 0 ≤ P.controlled I doubleLaw t ∧ P.controlled I doubleLaw t ≤ C*J
  weights : ∑ i, P.w i ≤ B
  ep : 0 ≤ E
  floor : ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ (∀ i, τ ≤ (P.B i-P.K i)*t/P.P i) ∧ L+2-log τ ≤ E*(-log t)

noncomputable def rawPrice (δ : ℝ) (p : (D.raw l u).Positive) :=
  outerWeight δ ((D.raw l u).mean D.T G I) *
    ∑ i, (D.raw l u).p i * unshiftedBase ((D.raw l u).atPoint D.T p i) G I k (D.raw l u).total

variable [∀ i, DecidableEq (ι i)] {D u k l G I}
    {L X H M δ R C J Y B c : ℝ}

theorem rawDrop (g : ValidPrice G L X H M) (dp : 0 < δ)
    (wp : ∀ i, 0 ≤ (D.raw l u).p i) (mass : ∑ i, (D.raw l u).p i = 1)
    (j : (e k).val) (p : (D.raw (Function.update l k j) u).Positive)
    (h : SliceAt (D.response u 0 k l G I) c
      ((translate 0 1 (D.raw l u)).slotTime k (D.memberInput u 0 k j)) (D.memberInput u 0 k j))
    (band : ∀ i, StepBand ((D.raw (Function.update l k j) u).atPoint D.T p i) I
      (D.raw (Function.update l k j) u).total L R C J Y B) :
    (translate 0 1 (D.raw l u)).slotTime k (D.memberInput u 0 k j) * D.memberInput u 0 k j *
      |-deriv (outer δ ∘ D.response u 0 k l G I) (D.memberInput u 0 k j) -
        D.rawPrice u k (Function.update l k j) G I δ p| ≤ 2*signedLoss X R Y C B*J := by
  let Q := D.raw (Function.update l k j) u
  let law : FinLaw (Fin n → β) := ⟨(D.raw l u).p,wp,mass⟩
  have d (i) : DifferentiableAt ℝ ((Q.atPoint D.T p i).selectedStep G I Q.total k) 0 ∧
      (Q.atPoint D.T p i).x k * |deriv ((Q.atPoint D.T p i).selectedStep G I Q.total k) 0 -
      unshiftedBase (Q.atPoint D.T p i) G I k Q.total| ≤ signedLoss X R Y C B*J*(-log Q.total) := by
    obtain ⟨τ,t,q,b,z⟩ := (band i).floor
    exact signedStep (Q.atPoint D.T p i) g I (band i).tp (band i).tu (band i).late (band i).short
      (band i).kp (band i).rp (band i).amp (band i).cp (band i).jp (band i).active
      (band i).credit (band i).weights t q b (band i).ep z k
  have z := patchDrop law _ (fun i => unshiftedBase (Q.atPoint D.T p i) G I k Q.total)
    dp h (D.responseStep u k l G I j p) (fun i => (d i).1)
    (K := signedLoss X R Y C B) (J := J) (fun i => by
      rw [D.rawTime u k l j]
      have eq : D.memberInput u 0 k j = (Q.atPoint D.T p i).x k := by
        change D.memberInput u 0 k j = Q.x k
        simp [Q,memberInput,raw]
      rw [eq]
      exact (d i).2)
  rw [D.responseValue u 0 k l G I j,translateZero (D.raw (Function.update l k j) u)] at z
  exact z

end SpatialBarrier.Network.Selection

end


/-! ### HighRateVariation (Part13) -/


section

open Real
namespace SpatialBarrier.Network

theorem highRateVariation {x y M T J K D c d : ℝ}
    (xp : 0 ≤ x) (yp : 0 ≤ y) (xm : x ≤ M) (ym : y ≤ M)
    (mt : M ≤ T) (dp : 0 ≤ D)
    (osc : |√x-√y| ≤ D*√J*√T) (cap : |c| ≤ K) (diff : |c-d| ≤ K*√J) :
    |c*x-d*y| ≤ K*(2*D+1)*√(T*M*J) := by
  have mp := xp.trans xm
  have tp := mp.trans mt
  have kp := (abs_nonneg _).trans cap
  have v : |x-y| ≤ D*√J*√T*(2*√M) := by
    have z := mul_le_mul osc (add_le_add (sqrt_le_sqrt xm) (sqrt_le_sqrt ym))
      (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by positivity)
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y)),← abs_mul,
      mul_comm (√x-√y),← sq_sub_sq, sq_sqrt xp,sq_sqrt yp,← two_mul] at z
    exact z
  have a := mul_le_mul cap v (abs_nonneg _) kp
  rw [← abs_mul,mul_sub] at a
  have h : |y| ≤ √T*√M := by
    rw [abs_of_nonneg yp]
    exact ym.trans ((mul_self_sqrt mp).symm.trans_le
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt mt) (sqrt_nonneg _)))
  have b := mul_le_mul diff h (abs_nonneg _) (by positivity)
  rw [← abs_mul,sub_mul] at b
  refine (abs_sub_le _ (c*y) _).trans ((add_le_add a b).trans_eq ?_)
  rw [sqrt_mul (mul_nonneg tp mp),sqrt_mul tp]
  ring

end SpatialBarrier.Network

end


/-! ### TraceHighOsc (Part13) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ}

theorem linkOscillation
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (r : S → ℕ) (n : ℕ) (k : F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ T m J : ℝ,
      (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      (∀ i ∈ A, x i ≤ T) → (∀ i ∈ A, y i ≤ T) → m ≤ T → T ≤ 1 →
      (∀ i, |√(x i)-√(y i)| ≤ √J) →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A x) a ≤ m) →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A y) a ≤ m) →
      |N.linkField A r F x M n k - N.linkField A r F y M n k| ≤ C * √(T*m*J) := by
  classical
  let b := N.linkMultiplier A F M n k
  choose K kp w using fun e => rootBoxLipschitz compact (b e)
    (fun v hv => linkMultiplierSmooth c (pos v hv) (ub v hv) n k e)
  let D := fun e => ((∑ i ∈ A, N.src e i : ℕ) : ℝ)
  have dp (e) : 0 ≤ D e := Nat.cast_nonneg _
  refine ⟨∑ e ∈ N.linkHigh A r, K e*(2*D e+1),Finset.sum_nonneg
    (fun e _ => mul_nonneg (kp e) (add_nonneg (mul_nonneg (by norm_num) (dp e)) zero_le_one)),?_⟩
  intro x hx y hy T m J xp yp xt yt mt tu dist xm ym
  let a := fun (v : S → ℝ) (e : E) => monomial (missingPart A v) (N.src e)
  have eq (v) : N.linkField A r F v M n k = ∑ e ∈ N.linkHigh A r, b e v*a v e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold b linkMultiplier a flux
    rw [mul_right_comm _ _ (monomial (missingPart A v) (N.src e)),
      mul_assoc (N.k e) (monomial (residentPart A v) (N.src e)),splitMass]
  have p (v : S → ℝ) (vp : ∀ i, 0 < v i) (e) : 0 ≤ a v e := by
    refine (monomialPos ?_ _).le
    intro i
    by_cases t : i ∈ A <;> simp [missingPart,t,vp i]
  rw [eq x,eq y,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨z,d⟩ := (Finset.mem_filter.mp he).2
  have h := d.trans_eq (projectedDegree A (N.src e)).symm
  have ex := xm _ z h
  have ey := ym _ z h
  rw [projectMass] at ex ey
  have t := slotOscillation A (N.src e) x y (fun i _ => (xp i).le) (fun i _ => (yp i).le)
    xt yt (fun i _ => dist i) d tu
  exact highRateVariation (p x xp e) (p y yp e) ex ey mt (dp e) t (w e x hx).1
    ((w e x hx).2 y hy J xp yp dist)

end SpatialBarrier.Network

end


/-! ### TraceHighSign (Part13) -/


section

open SpatialBarrier.Frame Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.linkSign (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    {V : ℝ} (vp : 1 ≤ V) :
    ∃ B ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ u ∈ U, ∀ (x : F → ℝ) (T J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ ε → (∀ k, 0 < x k) → (∀ k, x k ≤ T) →
      N.dissipation u q ≤ J → (∀ k : F, ∃ i ∈ k.val, TwoWay V J (u i.val) (x k)) →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T < monomial (missingPart A u) a) →
      ∀ D : (F → ℝ) →L[ℝ] ℝ, N.GapTest A F Y x D B → LinkTest (N.linkage A r) Y x D B →
      ∀ n, 0 ≤ N.linkPair A r u (N.heightPrice A F u M n D) := by
  obtain ⟨K,kp,comp⟩ := h.linkComparison fam c cut lp mp vp (N.linkage A r)
  obtain ⟨B,core⟩ := h.linkCore (M := M) fam c cut s high U compact pos kp
  obtain ⟨b,ε,C,ep,cp,price⟩ := h.highPrices fam c leaf lp mp vp
  refine ⟨max B b,min ε 1,max C (2*K),lt_min ep one_pos,cp.trans (le_max_left _ _),?_⟩
  intro u m x T J up l v tube tp t xp xt paid rep large D gap sel n
  have jp := (N.entropyPositive h.1 up).trans paid
  have tu := t.trans (min_le_right _ _)
  have g : N.GapTest A F Y x D b := fun j e =>
    ⟨fun z => (le_max_right _ _).trans_lt ((gap j e).1 z),
     fun z => (le_max_right _ _).trans_lt ((gap j e).2 z)⟩
  have d : LinkTest (N.linkage A r) Y x D B :=
    fun i a j y z => (le_max_left _ _).trans_lt (sel i a j y z)
  refine core u m v x D n _ (mul_nonneg tp jp) xp d ?_
  intro a ha q'
  have z := large a ha q'
  have y := (memLinkage.mp ha).support s
  have w : C*J*T < monomial (missingPart A u) a :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) jp) tp).trans_lt z
  have b' : 2*K*(T*J) ≤ monomial (missingPart A u) a := by
    rw [mul_comm T,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) jp) tp).trans z.le
  refine ⟨b',comp u x T J up l v tube tp tu xp xt paid rep a ha y q',?_⟩
  intro i hi p
  obtain ⟨free,e⟩ := price u x T J up l v tube (t.trans (min_le_left _ _)) xp
    (fun k => (xt k).trans tu) paid rep D g a q' w i hi p
  exact ⟨free,e n⟩

end SpatialBarrier.Network

end


/-! ### ValidSelector (Part13) -/


section

open Real Filter Topology
namespace SpatialBarrier.Frame

theorem validSelector {n : ℕ} {J : Type*} [Finite J] (v : J → Fin n → ℤ) (B : ℝ) :
    ∃ (G : (Fin n → ℝ) → ℝ) (L D H M : ℝ), ValidPrice G L D H M ∧
      0 ≤ H ∧ G 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) →
        (∑ i, x i) ≤ G x ∧ ∀ i,
          (0 < fderiv ℝ G x (castDirection (v i)) → B < logScore x (v i)) ∧
          |fderiv ℝ G x (castDirection (v i)) - logScore x (v i)| ≤ L := by
  obtain ⟨L,H,D,M,G,lp,c,z,s,b,q,e⟩ := supportedSelector v B
  refine ⟨G,L,max 0 D,max 0 H,M,⟨lp.le,le_max_left _ _,fun x p => (q x p).1,
    ⟨c,?_⟩,s,b,?_⟩,le_max_left _ _,z,?_⟩
  · intro x p
    exact ⟨(q x p).1.differentiableAt (by decide),(q x p).2.1,
      fun i j => ((q x p).2.2 i j).trans (le_max_right _ _)⟩
  · filter_upwards [e] with x h p
    obtain ⟨_,a,d,k,_⟩ := h p
    exact ⟨a,fun i j => (d i j).trans (le_max_right _ _),k⟩
  · filter_upwards [e] with x h p
    exact ⟨(h p).1,(h p).2.2.2.2⟩

end SpatialBarrier.Frame

end


/-! ### GroupSelector (Part13) -/


section

open Filter Topology
namespace SpatialBarrier.Frame

variable {F J : Type*} [Fintype F] {n : ℕ}

noncomputable def groupGradient (e : Fin n ≃ F) (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (F → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ G x).comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i))

omit [Fintype F] in
theorem groupSlope [DecidableEq F] (e : Fin n ≃ F) (G : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (k : F) :
    groupGradient e G x (Pi.single k 1) = ScaleData.slopeField G (e.symm k) x := by
  change fderiv ℝ G x (fun i => (Pi.single k (1:ℝ) : F → ℝ) (e i)) =
    fderiv ℝ G x (Pi.single (e.symm k) 1)
  congr 1
  funext i
  simp [Pi.single_apply,Equiv.eq_symm_apply]

theorem groupSelector [Finite J] (e : Fin n ≃ F) (v : J → F → ℤ) (B : ℝ) :
    ∃ (G : (Fin n → ℝ) → ℝ) (L D H M : ℝ), ValidPrice G L D H M ∧
      0 ≤ H ∧ G 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin n) →
        (∑ i, x i) ≤ G x ∧ ∀ j,
          (0 < groupGradient e G x (castDirection (v j)) →
            B < logScore (x ∘ e.symm) (v j)) ∧
          |groupGradient e G x (castDirection (v j)) - logScore (x ∘ e.symm) (v j)| ≤ L := by
  obtain ⟨G,L,D,H,M,a,b,c,h⟩ := validSelector (fun j => v j ∘ e) B
  refine ⟨G,L,D,H,M,a,b,c,?_⟩
  filter_upwards [h] with x z p
  refine ⟨(z p).1,?_⟩
  intro j
  have eq : logScore (x ∘ e.symm) (v j) = logScore x (v j ∘ e) := by
    unfold logScore
    rw [← e.sum_comp]
    simp
  rw [eq]
  exact (z p).2 j

end SpatialBarrier.Frame

end


/-! ### TraceHighSlope (Part13) -/


section

open SpatialBarrier.Frame Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

noncomputable def linkDirection (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (Y : A → F → ℕ) (P : Finset (S → ℕ)) : (S × E × Bool) ⊕ (↥P × ↥P) → F → ℤ :=
  Sum.elim (fun z =>
    let w := expandCounts (ambientCounts Y) (projection A (N.dst z.2.1))
    if z.2.2 then exponentGap w (ambientCounts Y z.1) else exponentGap (ambientCounts Y z.1) w)
    (fun z => linkGap Y z.1.val z.2.val)

theorem Balanced.exactSlope (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    {V : ℝ} (vp : 1 ≤ V) {m : ℕ} (e : Fin m ≃ ↥F) :
    ∃ B ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ u ∈ U, ∀ (z : Fin m → ℝ) (T J : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ ε → (∀ i, 0 < z i) → (∀ i, z i ≤ T) →
      N.dissipation u q ≤ J → (∀ k : F, ∃ i ∈ k.val, TwoWay V J (u i.val) (z (e.symm k))) →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T < monomial (missingPart A u) a) →
      ∀ (G : (Fin m → ℝ) → ℝ) (P : Finset (S → ℕ)), N.linkage A r ⊆ P →
      (∀ j, 0 < groupGradient e G z (castDirection (N.linkDirection A F Y P j)) →
        B < logScore (z ∘ e.symm) (N.linkDirection A F Y P j)) →
      ∀ (n : ℕ) (W : ℝ), 0 ≤ W →
        0 ≤ ∑ i, W * ScaleData.slopeField G i z * N.linkField A r F u M n (e i) := by
  obtain ⟨B,ε,C,ep,cp,t⟩ := h.linkSign fam c leaf cut s high lp mp U compact pos vp
  refine ⟨B,ε,C,ep,cp,?_⟩
  intro u b z T J up l v tube tp sm zp zt paid rep big G P sub sel n W wp
  let D := groupGradient e G z
  have gap : N.GapTest A F Y (z ∘ e.symm) D B :=
    fun i a => ⟨sel (.inl (i,a,true)),sel (.inl (i,a,false))⟩
  have test : LinkTest (N.linkage A r) Y (z ∘ e.symm) D B :=
    fun a ha y hy => sel (.inr (⟨a,sub ha⟩,⟨y,sub hy⟩))
  have w := t u b (z ∘ e.symm) T J up l v tube tp sm (fun _ => zp _) (fun _ => zt _)
    paid rep big D gap test n
  rw [linkPairField c (pos u b) v,← e.sum_comp] at w
  simp only [D,groupSlope,e.symm_apply_apply] at w
  simpa only [Finset.mul_sum,← mul_assoc] using! mul_nonneg wp w

end SpatialBarrier.Network

end


/-! ### CommonReference (Part13) -/


section

open Equiv
namespace SpatialBarrier.FinLaw

variable {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]

theorem commonReference (p : Perm A → A → ℝ) (r : A → A → ℝ) (D : A → ℝ)
    (sign : ∀ σ j, 0 ≤ ∑ k, p σ k*r j k)
    (osc : ∀ k σ τ, (p σ k-p τ k)*(r (τ k) k-r (σ k) k) ≤ D k+D k) :
    0 ≤ (uniform (Perm A)).avg (fun σ => ∑ k, p σ k*r (σ k) k) + ∑ k, D k := by
  let q := uniform (Perm A)
  let u := uniform A
  have h (σ) : 0 ≤ ∑ k, p σ k*u.avg (fun j => r j k) := by
    have z := u.mono (f := fun _ => 0) (g := fun j => ∑ k, p σ k*r j k) (sign σ)
    simp only [const,sumAvg,mul] at z
    exact z
  have v := q.mono (f := fun _ => 0)
    (g := fun σ => ∑ k, p σ k*u.avg (fun j => r j k)) h
  rw [const,sumAvg] at v
  rw [sumAvg,← Finset.sum_add_distrib]
  refine v.trans (Finset.sum_le_sum fun k _ => ?_)
  have z := q.covariance (fun σ => p σ k) (fun σ => r (σ k) k) (fun _ => D k) (osc k)
  rw [const,show q.avg (fun σ => r (σ k) k) = u.avg (fun j => r j k) from
    uniformSlot k (fun j => r j k)] at z
  rw [right]
  exact z

end SpatialBarrier.FinLaw

end


/-! ### AverageReference (Part13) -/


section

open Equiv MeasureTheory Filter
namespace SpatialBarrier.FinLaw

variable {A Ω : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [MeasurableSpace Ω]

theorem averageReference (μ : Perm A → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
    (p : Perm A → Ω → A → ℝ) (r : A → A → ℝ) (D : A → ℝ)
    (ip : ∀ σ k, Integrable (fun x => p σ x k) (μ σ))
    (sign : ∀ σ j, ∀ᵐ x ∂μ σ, 0 ≤ ∑ k, p σ x k*r j k)
    (osc : ∀ k σ τ, ∀ᵐ x ∂μ σ, ∀ᵐ y ∂μ τ,
      (p σ x k-p τ y k)*(r (τ k) k-r (σ k) k) ≤ D k+D k) :
    0 ≤ (uniform (Perm A)).avg (fun σ => ∫ x, ∑ k, p σ x k*r (σ k) k ∂μ σ) +
      ∑ k, D k := by
  let P := fun σ k => ∫ x, p σ x k ∂μ σ
  have eq (σ) (b : A → ℝ) : (∫ x, ∑ k, p σ x k*b k ∂μ σ) = ∑ k, P σ k*b k := by
    rw [integral_finsetSum _ (fun k _ => (ip σ k).mul_const (b k))]
    simp only [integral_mul_const,P]
  have pos (σ j) : 0 ≤ ∑ k, P σ k*r j k := by
    rw [← eq σ (r j)]
    exact integral_nonneg_of_ae (sign σ j)
  have h (σ) : (∫ x, ∑ k, p σ x k*r (σ k) k ∂μ σ) = ∑ k, P σ k*r (σ k) k :=
    eq σ (fun k => r (σ k) k)
  simp_rw [h]
  apply commonReference _ _ _ pos
  intro k σ τ
  let c := r (τ k) k-r (σ k) k
  have upper : ∀ᵐ x ∂μ σ, (p σ x k-P τ k)*c ≤ D k+D k := by
    filter_upwards [osc k σ τ] with x hx
    have i : Integrable (fun y => p σ x k-p τ y k) (μ τ) := (integrable_const _).sub (ip τ k)
    have t := integral_mono_ae (i.mul_const c) (integrable_const (D k+D k)) hx
    rw [integral_mul_const,integral_sub (integrable_const _) (ip τ k)] at t
    simpa [P] using! t
  have i : Integrable (fun x => p σ x k-P τ k) (μ σ) := (ip σ k).sub (integrable_const _)
  have t := integral_mono_ae (i.mul_const c) (integrable_const (D k+D k)) upper
  rw [integral_mul_const,integral_sub (ip σ k) (integrable_const _)] at t
  simpa [P,c] using! t

end SpatialBarrier.FinLaw

end


/-! ### TraceHighAverage (Part13) -/


section

open SpatialBarrier.Frame Set Equiv MeasureTheory Filter
namespace SpatialBarrier.Network

variable {S E Ω : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}
    {m : ℕ} [Nonempty (Fin m)] [MeasurableSpace Ω]

theorem Balanced.linkAverage (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    {V : ℝ} (vp : 1 ≤ V) (e : Fin m ≃ ↥F) (n : ℕ) :
    ∃ B ε C R : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ R ∧
    ∀ (u : Fin m → S → ℝ) (T J Z : ℝ) (G : (Fin m → ℝ) → ℝ) (P : Finset (S → ℕ))
      (μ : Perm (Fin m) → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
      (z : Perm (Fin m) → Ω → Fin m → ℝ) (W : Perm (Fin m) → Ω → ℝ) (D : Fin m → ℝ),
      (∀ j, u j ∈ U) → (∀ j i, 0 < u j i) → (∀ j i, i ∉ A → L i ≤ u j i) →
      (∀ j i, i ∈ A → u j i ≤ T) → 0 ≤ T → T ≤ ε → Z ≤ T → T ≤ 1 →
      (∀ j, N.dissipation (u j) q ≤ J) →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → ∀ j,
        C*J*T < monomial (missingPart A (u j)) a ∧ monomial (missingPart A (u j)) a ≤ Z) →
      (∀ j l i, |Real.sqrt (u j i)-Real.sqrt (u l i)| ≤ Real.sqrt J) →
      N.linkage A r ⊆ P →
      (∀ σ i, Integrable (fun x => W σ x * ScaleData.slopeField G i (z σ x)) (μ σ)) →
      (∀ σ, ∀ᵐ x ∂μ σ, 0 ≤ W σ x ∧ (∀ i, 0 < z σ x i) ∧ (∀ i, z σ x i ≤ T) ∧
        (∀ j (k : F), ∃ i ∈ k.val, TwoWay V J (u j i.val) (z σ x (e.symm k))) ∧
        ∀ l, 0 < groupGradient e G (z σ x) (castDirection (N.linkDirection A F Y P l)) →
          B < logScore (z σ x ∘ e.symm) (N.linkDirection A F Y P l)) →
      (∀ (i : Fin m) (σ τ : Perm (Fin m)), N.linkField A r F (u (τ i)) M n (e i) ≠
          N.linkField A r F (u (σ i)) M n (e i) →
        ∀ᵐ x ∂μ σ, ∀ᵐ y ∂μ τ, |W σ x * ScaleData.slopeField G i (z σ x) -
          W τ y * ScaleData.slopeField G i (z τ y)| * (R * Real.sqrt (T*Z*J)) ≤ D i+D i) →
      (∀ i, 0 ≤ D i) →
      0 ≤ (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x,
        ∑ i, W σ x * ScaleData.slopeField G i (z σ x) *
          N.linkField A r F (u (σ i)) M n (e i) ∂μ σ) + ∑ i, D i := by
  classical
  obtain ⟨B,ε,C,ep,cp,sign⟩ := h.exactSlope fam c leaf cut s high lp mp U compact pos vp e
  choose K kp osc using fun i => linkOscillation c U compact pos ub r n (e i)
  refine ⟨B,ε,C,∑ i, K i,ep,cp,Finset.sum_nonneg fun i _ => kp i,?_⟩
  intro u T J Z G P μ inst z W D loc up l tube tp sm zt tu paid big dist sub ip data cost dp
  refine FinLaw.averageReference μ (fun σ x i => W σ x * ScaleData.slopeField G i (z σ x))
    (fun j i => N.linkField A r F (u j) M n (e i)) D ip ?_ ?_
  · intro σ j
    filter_upwards [data σ] with x b
    obtain ⟨wp,xp,xt,rep,gap⟩ := b
    exact sign _ (loc j) _ T J (up j) (l j) (ub _ (loc j)) (tube j) tp sm xp xt
      (paid j) (rep j) (fun a v d => (big a v d j).1) G P sub gap n _ wp
  intro i σ τ
  by_cases b : N.linkField A r F (u (τ i)) M n (e i) = N.linkField A r F (u (σ i)) M n (e i)
  · exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
      simp only [b,sub_self,mul_zero]
      exact add_nonneg (dp i) (dp i)
  have t := osc i _ (loc (τ i)) _ (loc (σ i)) T Z J (up _) (up _) (tube _) (tube _) zt tu
    (dist _ _) (fun a v d => (big a v d _).2) (fun a v d => (big a v d _).2)
  have y := t.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => kp k) (Finset.mem_univ i)) (Real.sqrt_nonneg _))
  filter_upwards [cost i σ τ b] with x hx
  filter_upwards [hx] with v hv
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left y (abs_nonneg _)).trans hv

end SpatialBarrier.Network

end


/-! ### RootModulus (Part13) -/


section

open Real Set
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D s H : ℝ}

theorem RootBounds.smallPrice {x : Fin n → ℝ} (b : RootBounds G x L D)
    (i : Fin n) (p : 0 < x i) (l : 0 ≤ L) (sp : 0 < s) (late : 1 ≤ -log s)
    (low : x i ≤ 1) (cap : √(x i) ≤ H*√s) :
    √(x i)*|partialPrice (fderiv ℝ G x) i| ≤
      (H*(L+1)+2)*√s*(-log s) := by
  obtain ⟨pp,up,_⟩ := b.1 i
  rw [abs_of_nonneg pp]
  rw [abs_of_nonpos (log_nonpos p.le low)] at up
  have a := smallRootLog p (sqrt_pos_of_pos sp)
  rw [log_sqrt sp.le] at a
  have u := zero_le_one.trans late
  have q := (sqrt_nonneg _).trans cap
  linarith only [a,mul_le_mul_of_nonneg_left up (sqrt_nonneg (x i)),
    mul_le_mul_of_nonneg_right cap l,mul_le_mul_of_nonneg_right cap u,
    mul_le_mul_of_nonneg_left late (mul_nonneg q l),
    mul_le_mul_of_nonneg_left late (sqrt_nonneg s)]

theorem RayControl.rootModulus (g : RayControl G L D) (l : 0 ≤ L) (sp : 0 < s)
    (late : 1 ≤ -log s) (u v : Fin n → ℝ) (up : ∀ i, 0 < u i) (vp : ∀ i, 0 < v i)
    (cap : ∀ i, max (u i) (v i) ≤ min 1 (H*√s)) :
    |G (fun i => v i^2)-G (fun i => u i^2)| ≤
      2*((H*(L+1)+2)*√s*(-log s))*∑ i, |v i-u i| := by
  let z := fun (r : ℝ) i => u i+r*(v i-u i)
  let f := fun r i => (z r i)^2
  let d := fun r i => 2*z r i*(v i-u i)
  have pos (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (i) : 0 < z r i := by
    unfold z
    nlinarith [mul_pos (sub_pos.mpr hr.2) (up i),mul_pos hr.1 (vp i)]
  have mem (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : f r ∈ positiveCone (Fin n) :=
    fun i => pow_pos (pos r hr i) _
  have diff (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun a => G (f a))
        (∑ i, partialPrice (fderiv ℝ G (f r)) i*d r i) r := by
    rw [← sumPrice]
    apply (g.2 _ (mem r hr)).1.hasFDerivAt.comp_hasDerivAt r
    apply hasDerivAt_pi.mpr
    intro i
    simpa [f,z,d] using! ((((hasDerivAt_id' r).mul_const (v i-u i)).const_add (u i)).pow 2)
  have c : Continuous (fun r => G (f r)) := g.1.comp (by unfold f z; fun_prop)
  obtain ⟨r,hr,h⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one c.continuousOn diff
  have e : (∑ i, partialPrice (fderiv ℝ G (f r)) i*d r i) =
      G (fun i => v i^2)-G (fun i => u i^2) := by
    simpa [f,z] using! h
  rw [← e,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have a := pos r hr i
  have hi : z r i ≤ min 1 (H*√s) := by
    obtain ⟨b,t⟩ := max_le_iff.mp (cap i)
    unfold z
    nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hr.2.le),
      mul_le_mul_of_nonneg_left t hr.1.le]
  obtain ⟨m,o⟩ := le_min_iff.mp hi
  have b := (g.2 _ (mem r hr)).2.smallPrice i (mem r hr i) l sp late
    (by change (z r i)^2 ≤ 1; nlinarith) (by simpa [f,sqrt_sq a.le] using! o)
  rw [show f r i = z r i^2 from rfl,sqrt_sq a.le] at b
  unfold d
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos a,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_right b (abs_nonneg (v i-u i))]

end SpatialBarrier.Frame

end


/-! ### RootSlopeDistance (Part13) -/


section

open Real Set
open scoped ContDiff
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem ValidPrice.rootSlopeDistance (g : ValidPrice G L D H M) (k : Fin n)
    (u v : Fin n → ℝ) (up : ∀ i, 0 < u i) (vp : ∀ i, 0 < v i) :
    min (u k) (v k) * |ScaleData.slopeField G k (fun i => v i^2) -
      ScaleData.slopeField G k (fun i => u i^2)| ≤ 2*D*∑ i, |v i-u i| := by
  let z := fun (r : ℝ) i => u i+r*(v i-u i)
  let f := fun r i => (z r i)^2
  let d := fun r i => 2*z r i*(v i-u i)
  have low (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (i) : min (u i) (v i) ≤ z r i := by
    unfold z
    rcases le_total (u i) (v i) with e|e
    · rw [min_eq_left e]
      exact le_add_of_nonneg_right (mul_nonneg hr.1 (sub_nonneg.mpr e))
    rw [min_eq_right e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr e)]
  have pos (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (i) := (lt_min (up i) (vp i)).trans_le (low r hr i)
  have mem (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : f r ∈ positiveCone (Fin n) :=
    fun i => pow_pos (pos r hr i) _
  let T := ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : Fin n → ℝ)
  let A := fun r => T.comp (fderiv ℝ (fderiv ℝ G) (f r))
  let F := fun r => ScaleData.slopeField G k (f r)
  have diff (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt F (A r (d r)) r := by
    have c : ContDiffAt ℝ 1 (fderiv ℝ G) (f r) := (g.smooth _ (mem r hr)).fderiv_right (by decide)
    have b : HasDerivAt f (d r) r := by
      apply hasDerivAt_pi.mpr
      intro i
      simpa [f,z,d] using! ((((hasDerivAt_id' r).mul_const (v i-u i)).const_add (u i)).pow 2)
    exact T.hasFDerivAt.comp_hasDerivAt r
      ((c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r b)
  obtain ⟨r,h,e⟩ := exists_hasDerivAt_eq_slope F (fun r => A r (d r)) zero_lt_one
    (fun r hr => (diff r hr).continuousAt.continuousWithinAt)
    (fun r hr => diff r (Ioo_subset_Icc_self hr))
  have hr := Ioo_subset_Icc_self h
  have E : A r (d r) = ScaleData.slopeField G k (fun i => v i^2) -
      ScaleData.slopeField G k (fun i => u i^2) := by simpa [F,f,z] using! e
  rw [← E,sumPrice]
  refine (mul_le_mul (low r hr k) (Finset.abs_sum_le_sum_abs _ _)
    (abs_nonneg _) (pos r hr k).le).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have b := (g.ray.2 _ (mem r hr)).2.2 j k
  change √(f r j)*√(f r k)*|partialPrice (A r) j| ≤ D at b
  rw [show f r j = z r j^2 by rfl,show f r k = z r k^2 by rfl,
    sqrt_sq (pos r hr j).le,sqrt_sq (pos r hr k).le] at b
  unfold d
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (pos r hr j),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_right b (abs_nonneg (v j-u j))]

end SpatialBarrier.Frame

end


/-! ### HighLogCost (Part13) -/


section

open Real
namespace SpatialBarrier

theorem highLogCost {s M C H : ℝ} (sp : 0 < s) (mp : 0 < M) (cp : 0 < C)
    (late : 1 ≤ -log s) (high : √M ≤ H*s) :
    √M*log (C*s/M) ≤ (H*(1+|log C|)+2)*(s*(-log s)) := by
  have rp := sqrt_pos_of_pos mp
  have e := log_le_sub_one_of_pos (div_pos sp rp)
  rw [log_div sp.ne' rp.ne',log_sqrt mp.le] at e
  have j := mul_le_mul_of_nonneg_left e rp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ rp.ne'] at j
  have hp : 0 ≤ H := nonneg_of_mul_nonneg_left (rp.le.trans high) sp
  have t := mul_le_mul_of_nonneg_left late (mul_nonneg (mul_nonneg hp sp.le) (abs_nonneg (log C)))
  have z := mul_le_mul_of_nonneg_left late sp.le
  rw [log_div (mul_pos cp sp).ne' mp.ne',log_mul cp.ne' sp.ne']
  linarith only [rp,j,t,z,mul_le_mul_of_nonneg_left (le_abs_self (log C)) rp.le,
    mul_le_mul_of_nonneg_right high (abs_nonneg (log C)),
    mul_le_mul_of_nonneg_right high (zero_le_one.trans late)]

theorem permCost {s M J A B W Y H : ℝ} (sp : 0 < s) (mp : 0 ≤ M) (jp : 0 ≤ J)
    (wp : 0 ≤ W) (ap : 0 ≤ A) (bp : 0 ≤ B)
    (price : √M*Y ≤ H*(s*(-log s))) (late : W*(s*(-log s)) ≤ 1) (hp : 0 ≤ H) :
    A*W*√(J/s)*(B*Y*√(s*M*J)) ≤ A*B*H*J := by
  have e : √(J/s)*√(s*M*J) = √M*J := by
    rw [← sqrt_mul (div_nonneg jp sp.le),show J/s*(s*M*J) = M*J^2 by field_simp,
      sqrt_mul mp,sqrt_sq jp]
  have c : W*(√M*Y) ≤ H := by
    linarith only [mul_le_mul_of_nonneg_left price wp,mul_le_mul_of_nonneg_left late hp]
  calc
    _ = A*B*J*(W*(√M*Y)) := by
      rw [show A*W*√(J/s)*(B*Y*√(s*M*J)) = A*B*W*Y*(√(J/s)*√(s*M*J)) by ring,e]
      ring
    _ ≤ A*B*J*H := mul_le_mul_of_nonneg_left c (by positivity)
    _ = _ := by ring

end SpatialBarrier

end


/-! ### ExactPriceCost (Part13) -/


section

open Real
namespace SpatialBarrier

theorem exactPriceCost {s M C J H A B W p q f g x y : ℝ}
    (sp : 0 < s) (mp : 0 < M) (cp : 0 < C) (late : 1 ≤ -log s)
    (high : √M ≤ H*s) (hp : 0 ≤ H) (jp : 0 ≤ J) (wp : 0 ≤ W)
    (small : W*(s*(-log s)) ≤ 1) (ap : 0 ≤ A) (bp : 0 ≤ B)
    (weight : |p-q| ≤ A*W*√(J/s)) (size : |q| ≤ A*W)
    (price : |f| ≤ B*log (C*s/M)) (slope : |f-g| ≤ B*√(s*J/M))
    (rate : |x-y| ≤ B*√(s*M*J)) :
    (p*f-q*g)*(x-y) ≤ A*B*B*(H*(1+|log C|)+3)*J := by
  have h := highLogCost sp mp cp late high
  have m := sqrt_pos_of_pos mp
  have z : √M*(log (C*s/M)+s/√M) ≤ (H*(1+|log C|)+3)*(s*(-log s)) := by
    rw [mul_add,mul_div_cancel₀ _ m.ne']
    linarith only [h,mul_le_mul_of_nonneg_left late sp.le]
  have e : √(s*J/M) = √(J/s)*(s/√M) := by
    rw [sqrt_div (mul_nonneg sp.le jp),sqrt_mul sp.le,sqrt_div jp]
    have sp' := sqrt_pos_of_pos sp
    field_simp
    rw [sq_sqrt sp.le,mul_comm]
  have t := mul_le_mul weight price (abs_nonneg _) (by positivity)
  have u := mul_le_mul size slope (abs_nonneg _) (by positivity)
  rw [← abs_mul,sub_mul] at t
  rw [← abs_mul,mul_sub,e] at u
  have b : |p*f-q*g| ≤ A*W*√(J/s)*(B*(log (C*s/M)+s/√M)) :=
    (abs_sub_le _ (q*f) _).trans ((add_le_add t u).trans_eq (by ring))
  apply (le_abs_self _).trans
  rw [abs_mul]
  refine (mul_le_mul b rate (abs_nonneg _) ((abs_nonneg _).trans b)).trans ?_
  refine le_trans ?_ (permCost sp mp.le jp wp (mul_nonneg ap bp) bp z small (by positivity))
  exact le_of_eq (by ring)

end SpatialBarrier

end


/-! ### TraceHighPrice (Part13) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {m : ℕ} {G : (Fin m → ℝ) → ℝ} {L D H M T J Z C R : ℝ}

theorem linkSlopeVariation (g : ValidPrice G L D H M) (i : Fin m)
    (x y : Fin m → ℝ) (xp : ∀ j, 0 < x j) (yp : ∀ j, 0 < y j)
    (tp : 0 < T) (jp : 0 ≤ J) (zp : 0 < Z) (cp : 0 < C)
    (floorX : Z ≤ C*T*x i) (floorY : Z ≤ C*T*y i)
    (diff : ∀ j, |√(x j)-√(y j)| ≤ R * √J) :
    |ScaleData.slopeField G i x - ScaleData.slopeField G i y| ≤
      (2*D*m*R*√C)*√(T*J/Z) := by
  have t := g.rootSlopeDistance i (fun j => √(y j)) (fun j => √(x j))
    (fun j => sqrt_pos_of_pos (yp j)) (fun j => sqrt_pos_of_pos (xp j))
  simp only [sq_sqrt (xp _).le,sq_sqrt (yp _).le] at t
  have a : (∑ j, |√(x j)-√(y j)|) ≤ m*(R*√J) := by
    simpa using! Finset.sum_le_sum (s := Finset.univ) (fun j _ => diff j)
  have d := g.dp
  have w := t.trans (mul_le_mul_of_nonneg_left a (by positivity))
  have lev (x : ℝ) (h : Z ≤ C*T*x) : √Z ≤ √C*√T*√x := by
    simpa only [sqrt_mul (mul_pos cp tp).le,sqrt_mul cp.le] using! sqrt_le_sqrt h
  have p : √Z ≤ √C*√T*min (√(y i)) (√(x i)) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (lev _ floorY) (lev _ floorX)
  rw [sqrt_div (mul_nonneg tp.le jp),sqrt_mul tp.le,← mul_div_assoc,le_div_iff₀ (sqrt_pos_of_pos zp)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ √C*√T)).trans_eq (by ring))
  rw [← mul_assoc]
  exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right p (abs_nonneg _))

theorem linkSlopePrice (g : ValidPrice G L D H M) (i : Fin m)
    (x : Fin m → ℝ) (xp : ∀ j, 0 < x j) (small : x i ≤ 1)
    (zp : 0 < Z) (floorX : Z ≤ C*T*x i) (lg : 1 ≤ log (C*T/Z)) :
    |ScaleData.slopeField G i x| ≤ (L+1)*log (C*T/Z) := by
  have a := (g.ray.2 x xp).2.1 i
  have b : (x i)⁻¹ ≤ C*T/Z := by
    rw [inv_eq_one_div,div_le_div_iff₀ (xp i) zp,one_mul]
    exact floorX
  have d := log_le_log (inv_pos.mpr (xp i)) b
  rw [log_inv] at d
  have cap : ScaleData.slopeField G i x ≤ L + |log (x i)| := a.2.1
  rw [abs_of_nonpos (log_nonpos (xp i).le small)] at cap
  rw [abs_of_nonneg (show 0 ≤ ScaleData.slopeField G i x from a.1)]
  linarith only [cap,d,mul_le_mul_of_nonneg_left lg g.lp]

end SpatialBarrier.Network

end


/-! ### TraceHighCovariance (Part13) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {m : ℕ} {G : (Fin m → ℝ) → ℝ}
    {L D H M T J Z C R A B W p q K : ℝ}

theorem linkCovarianceBound (g : ValidPrice G L D H M) (i : Fin m)
    (x y : Fin m → ℝ) (xp : ∀ j, 0 < x j) (yp : ∀ j, 0 < y j) (small : x i ≤ 1)
    (tp : 0 < T) (jp : 0 ≤ J) (zp : 0 < Z) (cp : 0 < C)
    (floorX : Z ≤ C*T*x i) (floorY : Z ≤ C*T*y i)
    (diff : ∀ j, |√(x j)-√(y j)| ≤ R * √J)
    (lg : 1 ≤ log (C*T/Z)) (late : 1 ≤ -log T)
    (high : √Z ≤ K*T) (kp : 0 ≤ K)
    (wp : 0 ≤ W) (cover : W*(T*(-log T)) ≤ 1) (ap : 0 ≤ A)
    (weight : |p-q| ≤ A*W*√(J/T)) (size : |q| ≤ A*W)
    (bp : 0 ≤ B) (price : L+1 ≤ B) (variation : 2*D*m*R*√C ≤ B)
    {U : ℝ} (up : 0 ≤ U) (osc : U ≤ B) :
    |p*ScaleData.slopeField G i x - q*ScaleData.slopeField G i y| * (U * √(T*Z*J)) ≤
      A*B*B*(K*(1+|log C|)+3)*J := by
  let h := p*ScaleData.slopeField G i x - q*ScaleData.slopeField G i y
  let v := U * √(T*Z*J)
  have pos : 0 ≤ v := by unfold v; positivity
  have cap := (linkSlopePrice g i x xp small zp floorX lg).trans
    (mul_le_mul_of_nonneg_right price (zero_le_one.trans lg))
  have b := (linkSlopeVariation g i x y xp yp tp jp zp cp floorX floorY diff).trans
    (mul_le_mul_of_nonneg_right variation (sqrt_nonneg _))
  have f (a : ℝ) (e : |a| = v) : h*a ≤ A*B*B*(K*(1+|log C|)+3)*J := by
    have z : |a-0| ≤ B*√(T*Z*J) := by
      rw [sub_zero,e]
      exact mul_le_mul_of_nonneg_right osc (sqrt_nonneg _)
    simpa only [sub_zero] using! exactPriceCost tp zp cp late high kp jp wp cover ap bp
      weight size cap b z
  change |h| * v ≤ _
  rcases le_total 0 h with e|e
  · rw [abs_of_nonneg e]
    exact f v (abs_of_nonneg pos)
  rw [abs_of_nonpos e,neg_mul,← mul_neg]
  exact f (-v) ((abs_neg _).trans (abs_of_nonneg pos))

end SpatialBarrier.Network

end


/-! ### TraceHighAssigned (Part13) -/


section

open Real SpatialBarrier.Frame Set Equiv MeasureTheory Filter
namespace SpatialBarrier.Network

variable {S E Ω : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}
    {m : ℕ} [Nonempty (Fin m)] [MeasurableSpace Ω]

theorem Balanced.assignedLink (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    {V : ℝ} (vp : 1 ≤ V) (e : Fin m ≃ ↥F) (n : ℕ) :
    ∃ B ε C R : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ R ∧
    ∀ (u : Fin m → S → ℝ) (T J Z : ℝ) (G : (Fin m → ℝ) → ℝ) (P : Finset (S → ℕ))
      (μ : Perm (Fin m) → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
      (z : Perm (Fin m) → Ω → Fin m → ℝ) (W : Perm (Fin m) → Ω → ℝ)
      (D X Y' U' H K Q W₀ Aw Bw : ℝ),
      ValidPrice G X D Y' U' →
      (∀ j, u j ∈ U) → (∀ j i, 0 < u j i) → (∀ j i, i ∉ A → L i ≤ u j i) →
      (∀ j i, i ∈ A → u j i ≤ T) → 0 < T → T ≤ ε → Z ≤ T → T ≤ 1 →
      (∀ j, N.dissipation (u j) q ≤ J) →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → ∀ j,
        C*J*T < monomial (missingPart A (u j)) a ∧ monomial (missingPart A (u j)) a ≤ Z ∧
        Z ≤ H * monomial (missingPart A (u j)) a) →
      (∀ j l i, |√(u j i)-√(u l i)| ≤ √J) →
      N.linkage A r ⊆ P →
      (∀ σ i, Integrable (fun x => W σ x * ScaleData.slopeField G i (z σ x)) (μ σ)) →
      (∀ σ, ∀ᵐ x ∂μ σ, 0 ≤ W σ x ∧ (∀ i, 0 < z σ x i) ∧ (∀ i, z σ x i ≤ T) ∧
        (∀ j (k : F), ∃ i ∈ k.val, TwoWay V J (u j i.val) (z σ x (e.symm k))) ∧
        N.GapTest A F Y (z σ x ∘ e.symm) (groupGradient e G (z σ x)) B ∧
        LinkTest P Y (z σ x ∘ e.symm) (groupGradient e G (z σ x)) B) →
      0 < Z → 0 < H → 1 ≤ log (H*C*T/Z) → 1 ≤ -log T →
      √Z ≤ K*T → 0 ≤ K → 0 ≤ W₀ → W₀*(T*(-log T)) ≤ 1 →
      0 ≤ Aw → R ≤ Bw → X+1 ≤ Bw → 2*D*m*Q*√(H*C) ≤ Bw →
      (∀ σ τ, ∀ᵐ x ∂μ σ, ∀ᵐ y ∂μ τ, |W σ x-W τ y| ≤ Aw*W₀*√(J/T) ∧
        |W τ y| ≤ Aw*W₀ ∧ ∀ i, |√(z σ x i)-√(z τ y i)| ≤ Q*√J) →
      0 ≤ (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x,
        ∑ i, W σ x * ScaleData.slopeField G i (z σ x) *
          N.linkField A r F (u (σ i)) M n (e i) ∂μ σ) +
        m*(Aw*Bw*Bw*(K*(1+|log (H*C)|)+3)*J) := by
  classical
  obtain ⟨B,ε,d,R,ep,dp,rp,avg⟩ := h.linkAverage (Ω := Ω) fam c leaf cut s high lp mp
    U compact pos ub vp e n
  obtain ⟨δ,b,δp,bp,floor⟩ := h.linkFloor fam c cut s high lp mp vp
  let C := max d b
  have cp : 1 ≤ C := dp.trans (le_max_left _ _)
  refine ⟨B,min ε δ,C,R,lt_min ep δp,cp,rp,?_⟩
  intro u T J Z G P μ inst z W D X Y' U' H K Q W₀ Aw Bw g loc up l tube tp sm zt tu
    paid big dist sub ip data zp hp lg late hz kp wp cover ap osc price variation diff
  have jp := (N.entropyPositive h.1 (up (Classical.arbitrary (Fin m)))).trans (paid _)
  have lp' := rp.trans osc
  let cost := Aw*Bw*Bw*(K*(1+|log (H*C)|)+3)*J
  have nn : 0 ≤ cost := by unfold cost; positivity
  have shrink (a) (le : a ≤ C) (y) (m' : y ∈ N.linkage A r) (q' : 2 ≤ ∑ i ∈ A, y i) (j) :
      a*J*T < monomial (missingPart A (u j)) y :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le jp) tp.le).trans_lt
      (big y m' q' j).1
  have lift (σ : Perm (Fin m)) : ∀ᵐ x ∂μ σ, 0 ≤ W σ x ∧ (∀ i, 0 < z σ x i) ∧
      (∀ i, z σ x i ≤ T) ∧
      (∀ j (k : F), ∃ i ∈ k.val, TwoWay V J (u j i.val) (z σ x (e.symm k))) ∧
      ∀ l, 0 < groupGradient e G (z σ x) (castDirection (N.linkDirection A F Y P l)) →
        B < logScore (z σ x ∘ e.symm) (N.linkDirection A F Y P l) := by
    filter_upwards [data σ] with x hx
    obtain ⟨w,p,t,l,gap,test⟩ := hx
    refine ⟨w,p,t,l,?_⟩
    rintro (⟨i,j,a⟩|⟨i,j⟩)
    · cases a
      · exact (gap i j).2
      exact (gap i j).1
    exact test _ i.property _ j.property
  have bd := avg u T J Z G P μ z W (fun _ => cost) loc up l tube tp.le
    (sm.trans (min_le_left _ _)) zt tu paid
    (fun y a q' j => ⟨shrink d (le_max_left _ _) y a q' j,(big y a q' j).2.1⟩)
    dist sub ip lift
  suffices a : ∀ (i : Fin m) (σ τ : Perm (Fin m)), N.linkField A r F (u (τ i)) M n (e i) ≠
      N.linkField A r F (u (σ i)) M n (e i) →
      ∀ᵐ x ∂μ σ, ∀ᵐ y ∂μ τ, |W σ x * ScaleData.slopeField G i (z σ x) -
        W τ y * ScaleData.slopeField G i (z τ y)| * (R * √(T*Z*J)) ≤ cost+cost by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,cost]
      using bd a (fun _ => nn)
  intro i σ τ ne
  obtain ⟨j,nz⟩ : ∃ j, N.linkField A r F (u j) M n (e i) ≠ 0 := by
    by_contra! a
    exact ne ((a _).trans (a _).symm)
  have low (v : Fin m → ℝ) (p : ∀ k, 0 < v k)
      (rep : ∀ j (k : F), ∃ l ∈ k.val, TwoWay V J (u j l.val) (v (e.symm k))) :
      Z ≤ H*C*T*v i := by
    have w := floor _ T J Z H (up i) (l i) (ub _ (loc i)) (tube i) tp.le
      (sm.trans (min_le_right _ _)) (paid i) hp.le
      (fun y a q' => ⟨shrink b (le_max_right _ _) y a q' i,(big y a q' i).2.2⟩)
      (e i) _ (p i) (by simpa only [e.symm_apply_apply] using! rep i (e i))
      _ (pos _ (loc j)) (ub _ (loc j)) n nz
    refine w.trans ?_
    rw [← mul_assoc H,← mul_assoc H]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right d b) hp.le) tp.le) (p i).le
  filter_upwards [data σ,diff σ τ] with x tx du
  filter_upwards [data τ,du] with y ty dd
  have cx := tx.2.1
  have cy := ty.2.1
  have hc := mul_pos hp (zero_lt_one.trans_le cp)
  exact (linkCovarianceBound g i _ _ cx cy ((tx.2.2.1 i).trans tu) tp jp zp hc
    (low _ cx tx.2.2.2.1) (low _ cy ty.2.2.2.1) dd.2.2 lg late hz kp wp cover ap
    dd.1 dd.2.1 lp' price variation rp osc).trans (le_add_of_nonneg_right nn)

end SpatialBarrier.Network

end


/-! ### TraceHighDraw (Part13) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

structure LinkDraw (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (o : ι → S) (p : ∀ i, E → ↥(e i).val) (r : ∀ i, ↥(e i).val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (u : Fin m → S → ℝ)
    (P : ScaleData m ι) (a T J : ℝ) : Prop where
  loc : ∀ i, u i ∈ U
  pos : ∀ i j, 0 < u i j
  lower : ∀ i j, j ∉ A → L j ≤ u i j
  upper : ∀ i, u i ≤ M
  tube : ∀ i j, j ∈ A → u i j ≤ T
  paid : ∀ i, N.dissipation (u i) q ≤ J
  member : ∀ i, ∃ j : (e i).val,
    P.x i = u i j.val.val / N.groupWeight A (e i).val (p i) (r i) (u i) j
  donor : ∀ i, o i ∈ N.capableRow A F (e (P.slot i))
  amount : ∀ i, P.b i = u (P.slot i) (o i)
  rate : ∀ i, P.w i = N.faceYield A F (u (P.slot i)) M n (o i) (e (P.slot i))
  scale : 0 < a
  short : ∀ i, P.x i ≤ a

theorem LinkDraw.row (d : N.LinkDraw e o p r U q L M n u P a T J) (i : ι) :
    o i ∈ donors A F ∧ N.reachesGroup A F (o i) (e (P.slot i)) := by
  classical
  exact Finset.mem_filter.mp (d.donor i)

theorem LinkDraw.base (d : N.LinkDraw e o p r U q L M n u P a T J)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i)) (i : Fin m) :
    ∃ j ∈ (e i).val, u i j.val ≤ P.x i := by
  obtain ⟨j,h⟩ := d.member i
  obtain ⟨x,y,_⟩ := (pick i).weight (fam.1 _ (e i).property)
    (fun l _ => d.pos i l) (r i)
  have t := (Finset.single_le_sum (fun l _ => (x l).le) (Finset.mem_univ j)).trans_eq y
  refine ⟨j.val,j.property,?_⟩
  rw [h,le_div_iff₀ (x j)]
  exact mul_le_of_le_one_right (d.pos _ _).le t

theorem Balanced.liveDraw (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J : ℝ),
    N.LinkDraw e o p r U q L M n u P a T J → 0 ≤ T → T ≤ ε → 0 ≤ J →
    (∀ i, C*T ≤ P.K i*a) → ∀ i, 0 < P.j a i → P.b i ≤ C*J := by
  obtain ⟨ε,C,ep,cp,z⟩ := h.liveJump (m := m) (ι := ι) fam lp mp
  refine ⟨ε,2*C,ep,by positivity,?_⟩
  intro u P a T J d tp sm jp cap i
  obtain ⟨j,m',l⟩ := d.base fam pick (P.slot i)
  exact z P a T J tp sm jp i (cap i) _ _ _ ⟨j,m'⟩ 1 (d.pos _) (d.lower _)
    (fun t _ => d.upper _ t) (d.tube _) (d.paid _) one_pos le_rfl
    (d.row i).1 (d.row i).2 (d.amount i) (by simpa using! l)

end SpatialBarrier.Network

end


/-! ### RepresentativeControl (Part13) -/


section

open Real
namespace SpatialBarrier.Network

theorem representativeControl {u v x J W : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v)
    (wp : 1 ≤ W) (jp : 0 ≤ J) (dist : (√u-√v)^2 ≤ J)
    (low : v ≤ x) (high : x ≤ W*v) : TwoWay (2*W) J u x := by
  have a : u ≤ 2*(v+J) := by
    nlinarith only [dist,sq_sqrt up,sq_sqrt vp,sq_nonneg (√u-2*√v)]
  have b : v ≤ 2*(u+J) := by
    nlinarith only [dist,sq_sqrt up,sq_sqrt vp,sq_nonneg (√v-2*√u)]
  exact ⟨a.trans (mul_le_mul (by linarith : 2 ≤ 2*W) (add_le_add low le_rfl)
    (add_nonneg vp jp) (by linarith)), high.trans
      ((mul_le_mul_of_nonneg_left b (zero_le_one.trans wp)).trans_eq (by ring))⟩

theorem representativeSlot {u v x J W p : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v)
    (wp : 1 ≤ W) (jp : 0 ≤ J) (dist : (√u-√v)^2 ≤ J)
    (pp : 0 < p) (pu : p ≤ 1) (pl : 1 ≤ W*p)
    (low : v/p ≤ x) (high : x ≤ 2*(v/p)) : TwoWay (2*(2*W)) J u x := by
  apply representativeControl up vp (by linarith) jp dist
  · exact (le_div_iff₀ pp).mpr (mul_le_of_le_one_right vp pu) |>.trans low
  have b : v/p ≤ W*v := (div_le_iff₀ pp).mpr
    (by linarith only [mul_le_mul_of_nonneg_left pl vp])
  exact high.trans ((mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (mul_assoc _ _ _).symm)

end SpatialBarrier.Network

end


/-! ### TraceHighRepresentative (Part13) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

variable [Fintype ι]

theorem drawRepresentative
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ (q L M : S → ℝ) (u : Fin m → S → ℝ) (P : ScaleData m ι)
      (a T J : ℝ), N.LinkDraw e o p r U q L M n u P a T J → 0 ≤ J →
      (∑ i, P.w i*(P.K i*a)) ≤ 1 → (∀ i, 2*P.x i ≤ T) →
      (∀ i, 0 < P.anchorInput a i) ∧ (∀ i, P.anchorInput a i ≤ T) ∧
      ∀ (x : S → ℝ), (∀ i, 0 < x i) → (∀ i j, |√(x j)-√(u i j)| ≤ √J) →
      ∀ k : F, ∃ j ∈ k.val, TwoWay V J (x j.val) (P.anchorInput a (e.symm k)) := by
  choose C cp w using fun i => (pick i).uniformWeight (fam.1 _ (e i).property) U compact pos (r i)
  let W := 1+∑ i, C i
  have wp : 1 ≤ W := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => zero_le_one.trans (cp i))
  refine ⟨2*(2*W),by linarith,?_⟩
  intro q L M u P a T J d jp budget xt
  have z := P.anchorUpper d.scale budget
  refine ⟨fun i => (P.pos i).trans_le (P.anchorLower d.scale i),fun i => (z i).trans (xt i),?_⟩
  intro x xp dist k
  obtain ⟨i,rfl⟩ := e.surjective k
  rw [e.symm_apply_apply]
  obtain ⟨j,t⟩ := d.member i
  obtain ⟨b,b',f⟩ := w i _ (d.loc i) j
  have l : C i ≤ W := (Finset.single_le_sum (fun i _ => zero_le_one.trans (cp i))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨j.val,j.property,representativeSlot (xp _).le (d.pos i j.val.val).le wp jp ?_ b b'
    (f.trans (mul_le_mul_of_nonneg_right l b.le)) ?_ ?_⟩
  · have b'' := pow_le_pow_left₀ (abs_nonneg _) (dist i j.val.val) 2
    rwa [sq_abs,sq_sqrt jp] at b''
  · rw [← t]
    exact P.anchorLower d.scale i
  rw [← t]
  exact z i

end SpatialBarrier.Network

end


/-! ### TraceHighScale (Part13) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {m : ℕ}

theorem scaleCost (P : ScaleData m ι) {a J T C W A K : ℝ} (ap : 0 < a)
    (jp : 0 ≤ J) (tp : 0 ≤ T) (cp : 0 ≤ C) (aa : 0 ≤ A)
    (on : ∀ i, 0 < P.j a i → P.b i ≤ C*J) (weights : ∀ i, √(P.w i) ≤ W)
    (amp : ∀ i, P.P i ≤ A) (scale : a ≤ A*T)
    (large : Fintype.card ι * W^2 * max (A^2) C ≤ K^2) :
    (∀ i, 0 ≤ P.j a i) ∧ (∑ i, (P.r a i : ℝ)) ≤ K^2*T ∧
    (∑ i, (P.r a i : ℝ) * P.j a i) ≤ K^2*J := by
  obtain ⟨j,h,b⟩ := liveBudget (C := C/2) P ap jp (by positivity)
    (fun i x => by rw [show 2*(C/2) = C by ring]; exact on i x)
  have w : ∑ i, P.w i ≤ Fintype.card ι * W^2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        (sq_sqrt (P.wp i)).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) (weights i) 2))
  have g (x : ℝ) (xp : 0 ≤ x) (xe : x ≤ max (A^2) C) :
      (∑ i, P.w i)*x ≤ K^2 :=
    (mul_le_mul w xe xp (by positivity)).trans large
  refine ⟨j,?_,?_⟩
  · rw [h]
    have c : ∑ i, P.w i*P.P i ≤ (∑ i, P.w i)*A := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (amp i) (P.wp i)
    have s : 0 ≤ ∑ i, P.w i := Finset.sum_nonneg fun i _ => P.wp i
    refine (mul_le_mul c scale ap.le (by positivity)).trans ?_
    rw [← mul_assoc,mul_assoc _ A A,← sq]
    exact mul_le_mul_of_nonneg_right (g _ (sq_nonneg _) (le_max_left _ _)) tp
  rw [show 2*(C/2) = C by ring] at b
  exact b.trans (mul_le_mul_of_nonneg_right (g _ cp (le_max_right _ _)) jp)

end SpatialBarrier.Network

end


/-! ### RootAddition (Part13) -/


section

open Real
namespace SpatialBarrier

theorem rootAddFixed {x y z : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (zp : 0 ≤ z) :
    |√(x+z)-√(y+z)| ≤ |√x-√y| := by
  have one (a b : ℝ) (ap : 0 ≤ a) (bp : 0 ≤ b) (le : b ≤ a) :
      |√(a+z)-√(b+z)| ≤ |√a-√b| := by
    have w := sqrt_le_sqrt le
    have v := sqrt_le_sqrt (add_le_add_left le z)
    rw [abs_of_nonneg (sub_nonneg.mpr v), abs_of_nonneg (sub_nonneg.mpr w),sub_le_iff_le_add]
    rw [sqrt_le_iff]
    have h := sqrt_le_sqrt (le_add_of_nonneg_right zp : b ≤ b+z)
    exact ⟨add_nonneg (sub_nonneg.mpr w) (sqrt_nonneg _),by
      nlinarith only [sq_sqrt ap,sq_sqrt bp,sq_sqrt (add_nonneg bp zp),
        mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr h)]⟩
  rcases le_total y x with e|e
  · exact one x y xp yp e
  rw [abs_sub_comm,abs_sub_comm (√x)]
  exact one y x yp xp e

theorem rootAddition {x y z w : ℝ} (xp : 0 ≤ x) (yp : 0 ≤ y) (zp : 0 ≤ z) (wp : 0 ≤ w) :
    |√(x+z)-√(y+w)| ≤ |√x-√y|+|√z-√w| := by
  refine (abs_sub_le _ (√(y+z)) _).trans (add_le_add (rootAddFixed xp yp zp) ?_)
  rw [add_comm y z,add_comm y w]
  exact rootAddFixed zp wp yp

theorem rootSum {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (xp : ∀ i, 0 ≤ x i) (yp : ∀ i, 0 ≤ y i) :
    |√(∑ i ∈ s, x i)-√(∑ i ∈ s, y i)| ≤ ∑ i ∈ s, |√(x i)-√(y i)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (rootAddition (xp i) (yp i) (Finset.sum_nonneg fun j _ => xp j)
      (Finset.sum_nonneg fun j _ => yp j)).trans (add_le_add le_rfl ih)

end SpatialBarrier

end


/-! ### JumpRootCost (Part13) -/


section

open Real MeasureTheory
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem jumpRootCost (x : Fin n → ℝ) (slot : ι → Fin n) (j : ι → ℝ)
    (xp : x ∈ positiveCone (Fin n)) (jp : ∀ i, 0 ≤ j i) (m : ι → ℕ) (k : Fin n) :
    |√(jumpPoint x slot 0 j m k)-√(x k)| ≤ ∑ i, (m i : ℝ)*√(j i) := by
  let z := fun i => (m i : ℝ)*j i*((Pi.single (slot i) 1 : Fin n → ℝ) k)
  have pos (i) : 0 ≤ z i := by
    unfold z
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (jp i)) ?_
    rw [Pi.single_apply]
    split <;> norm_num
  have e : jumpPoint x slot 0 j m k = (∑ i, z i)+x k := by
    simp only [jumpPoint,Pi.add_apply,Pi.zero_apply,add_zero,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,z,add_comm]
  have a := rootAddFixed (Finset.sum_nonneg (s := Finset.univ) fun i _ => pos i)
    (le_refl 0) (xp k).le
  rw [zero_add] at a
  rw [e]
  have h := rootSum Finset.univ z (fun _ => 0) pos (fun _ => le_rfl)
  rw [Finset.sum_const_zero] at h
  refine (a.trans h).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [sqrt_zero,sub_zero,abs_of_nonneg (sqrt_nonneg _)]
  have d : √(m i : ℝ) ≤ (m i : ℝ) := by
    rcases Nat.eq_zero_or_pos (m i) with e|e
    · simp [e]
    have b : (1:ℝ) ≤ m i := by exact_mod_cast e
    exact (sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩)
  unfold z
  rw [Pi.single_apply]
  split
  · rw [mul_one,sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right d (sqrt_nonneg _)
  rw [mul_zero,sqrt_zero]
  positivity

theorem jumpRootMean (r : ι → ℝ≥0) (j : ι → ℝ) (jp : ∀ i, 0 ≤ j i) :
    (∫ m : ι → ℕ, ∑ i, (m i : ℝ)*√(j i) ∂countsLaw r) ≤
      √(∑ i, (r i : ℝ))*√(∑ i, (r i : ℝ)*j i) := by
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun m : ι → ℕ => (m i : ℝ)*√(j i))
      (countsLaw r) := (countInt r i).mul_const _
  rw [integral_finsetSum _ hi]
  simp only [integral_mul_const,countsLaw,countMean]
  refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le Finset.univ (fun i => (r i).property)
    (fun i => mul_nonneg (r i).property (jp i)))
  refine Finset.sum_le_sum fun i _ => ?_
  have rp : 0 ≤ (r i : ℝ) := by positivity
  change (r i : ℝ)*√(j i) ≤ √(r i : ℝ)*√((r i : ℝ)*j i)
  rw [sqrt_mul rp,← mul_assoc,mul_self_sqrt rp]

end SpatialBarrier.Frame

end


/-! ### JumpSlopeCost (Part13) -/


section

open Real MeasureTheory Filter
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι]

theorem ValidPrice.jumpSlopeCost (g : ValidPrice G L D H M)
    (x : Fin n → ℝ) (slot : ι → Fin n) (r : ι → ℝ≥0) (j : ι → ℝ)
    (xp : x ∈ positiveCone (Fin n)) (jp : ∀ i, 0 ≤ j i) (k : Fin n) :
    √(x k)*|(∫ m, ScaleData.slopeField G k (jumpPoint x slot 0 j m) ∂countsLaw r) -
      ScaleData.slopeField G k x| ≤ 2*D*n*(√(∑ i, (r i : ℝ))*√(∑ i, (r i : ℝ)*j i)) := by
  let Y := jumpPoint x slot 0 j
  let Z := fun m : ι → ℕ => ∑ i, (m i : ℝ)*√(j i)
  have h (m) : x ≤ Y m := jumpLower _ _ (fun _ => le_rfl) jp m
  have yp (m) : Y m ∈ positiveCone (Fin n) := fun i => (xp i).trans_le (h m i)
  have zi : Integrable Z (countsLaw r) := integrable_finsetSum _ fun i _ =>
    (countInt r i).mul_const _
  let f := fun m => ScaleData.slopeField G k (Y m)
  have fi : Integrable f (countsLaw r) := by
    refine (integrable_const (L+2-log (min (x k) 1))).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun m => ?_)
    have q := (g.ray.2 _ (yp m)).2
    rw [Real.norm_eq_abs,show f m = partialPrice (fderiv ℝ G (Y m)) k from rfl,
      abs_of_nonneg (q.1 k).1]
    exact q.above (lt_min (xp k) one_pos) (min_le_right _ _) k
      ((min_le_left _ _).trans (h m k))
  let c := ScaleData.slopeField G k x
  have dp := g.dp
  have bound (m) : √(x k)*|f m-c| ≤ 2*D*n*Z m := by
    have a := g.rootSlopeDistance k (fun i => √(x i)) (fun i => √(Y m i))
      (fun i => sqrt_pos_of_pos (xp i)) (fun i => sqrt_pos_of_pos (yp m i))
    simp only [min_eq_left (sqrt_le_sqrt (h m k)),sq_sqrt (xp _).le,sq_sqrt (yp m _).le] at a
    refine a.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => jumpRootCost x slot j xp jp m i)) (by positivity : 0 ≤ 2*D)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  have di : Integrable (fun m => f m-c) (countsLaw r) := fi.sub (integrable_const c)
  have a := integral_mono (di.abs.const_mul (√(x k))) (zi.const_mul (2*D*n)) bound
  rw [integral_const_mul,integral_const_mul] at a
  have b := norm_integral_le_integral_norm (μ := countsLaw r) (fun m => f m-c)
  simp only [integral_sub fi (integrable_const c),integral_const,probReal_univ,one_smul,
    Real.norm_eq_abs] at b
  exact (mul_le_mul_of_nonneg_left b (sqrt_nonneg _)).trans (a.trans
    (mul_le_mul_of_nonneg_left (jumpRootMean r j jp) (by positivity)))

end SpatialBarrier.Frame

end


/-! ### ExactJumpLoss (Part13) -/


section

open Real MeasureTheory
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H U : ℝ} {ι : Type*} [Fintype ι]

theorem ValidPrice.exactJumpLoss (g : ValidPrice G L D H U)
    (x : Fin n → ℝ) (slot : ι → Fin n) (r : ι → ℝ≥0) (j : ι → ℝ)
    (xp : x ∈ positiveCone (Fin n)) (jp : ∀ i, 0 ≤ j i) (k : Fin n)
    {s J K W M R : ℝ} (sp : 0 ≤ s) (dp : 0 ≤ J) (kp : 0 ≤ K)
    (wp : 0 ≤ W) (small : W*s ≤ K)
    (events : (∑ i, (r i : ℝ)) ≤ K^2*s) (cost : (∑ i, (r i : ℝ)*j i) ≤ K^2*J)
    (floor : √M ≤ K*√s*√(x k)) (rate : |R| ≤ K*√M*√J) :
    |W*R*((∫ m, ScaleData.slopeField G k (jumpPoint x slot 0 j m) ∂countsLaw r) -
      ScaleData.slopeField G k x)| ≤ 2*D*n*K^5*J := by
  let E := |(∫ m, ScaleData.slopeField G k (jumpPoint x slot 0 j m) ∂countsLaw r) -
      ScaleData.slopeField G k x|
  have dn := g.dp
  have h := g.jumpSlopeCost x slot r j xp jp k
  have u := sqrt_le_sqrt events
  have v := sqrt_le_sqrt cost
  rw [sqrt_mul (sq_nonneg _),sqrt_sq kp] at u v
  have b : √(x k)*E ≤ 2*D*n*(K*√s*(K*√J)) := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul u v (sqrt_nonneg _) (by positivity)) (by positivity))
  have t := rate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left floor kp) (sqrt_nonneg J))
  rw [abs_mul,abs_mul,abs_of_nonneg wp]
  calc
    _ ≤ W*(K*(K*√s*√(x k))*√J)*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t wp) (abs_nonneg _)
    _ = W*K^2*√s*√J*(√(x k)*E) := by ring
    _ ≤ W*K^2*√s*√J*(2*D*n*(K*√s*(K*√J))) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = 2*D*n*K^4*J*(W*s) := by
      rw [show W*K^2*√s*√J*(2*D*n*(K*√s*(K*√J))) =
        2*D*n*K^4*(√J)^2*(W*(√s)^2) by ring,sq_sqrt sp,sq_sqrt dp]
    _ ≤ 2*D*n*K^4*J*K := mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by ring

end SpatialBarrier.Frame

end


/-! ### TraceHighMember (Part13) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.linkMember (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ (u : S → ℝ) (T J Z H : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ ε → N.dissipation u q ≤ J → 0 ≤ H →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T < monomial (missingPart A u) a ∧
        Z ≤ H * monomial (missingPart A u) a) →
      ∀ (w : S → ℝ), (∀ i, i ∉ A → 0 < w i) → (∀ i, i ∉ A → w i ≤ M i) →
      ∀ n (k : F), N.linkField A r F w M n k ≠ 0 →
      ∀ j ∈ k.val, ∀ p z : ℝ, 0 < p → p ≤ 1 → u j.val/p ≤ z →
        Z ≤ H*C*T*(u j.val/p) ∧ Z ≤ H*C*T*z ∧ √Z ≤ √(H*C)*√T*√z := by
  obtain ⟨ε,C,ep,cp,t⟩ := h.linkFloor fam c cut s high lp mp (V := 1) le_rfl
  refine ⟨ε,C,ep,cp,?_⟩
  intro u T J Z H up l m tube tp sm paid hp large w wp wb n k nz j b p z pp pu y
  have jp := (N.entropyPositive h.1 up).trans paid
  have self : TwoWay 1 J (u j.val) (u j.val) := by
    simp [TwoWay,jp]
  have d := t u T J Z H up l m tube tp sm paid hp large k _ (up j.val)
    ⟨j,b,self⟩ w wp wb n nz
  have g : u j.val ≤ u j.val/p :=
    (le_div_iff₀ pp).mpr (mul_le_of_le_one_right (up _).le pu)
  have pos := zero_le_one.trans cp
  have a : Z ≤ H*C*T*(u j.val/p) := by
    rw [mul_assoc (H*C),mul_assoc H,← mul_assoc C]
    exact d.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left g (by positivity)) hp)
  have v := a.trans (mul_le_mul_of_nonneg_left y (by positivity))
  refine ⟨a,v,?_⟩
  simpa only [sqrt_mul (by positivity : 0 ≤ H*C*T),sqrt_mul (by positivity : 0 ≤ H*C)]
    using sqrt_le_sqrt v

end SpatialBarrier.Network

end


/-! ### TraceHighCost (Part13) -/


section

open Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

noncomputable def linkMajor (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M : S → ℝ) (n : ℕ) (k : F) :=
  ∑ e ∈ N.linkHigh A r, |N.flux (residentPart A u) e *
    (charge (projection A (N.dst e)) (N.linkCoeff A F u M n k) -
      charge (projection A (N.src e)) (N.linkCoeff A F u M n k))|

noncomputable def linkCost (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M q : S → ℝ) (n : ℕ) (k : F) :=
  ∑ e, N.flux q e * (N.linkExtend A r (N.linkCoeff A F u M n k) (N.dst e))^2

theorem linkMajorBound (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M : S → ℝ) (n : ℕ) (k : F) (up : ∀ i, 0 < u i)
    {m : ℝ} (b : ∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A u) a ≤ m) :
    |N.linkField A r F u M n k| ≤ N.linkMajor A r F u M n k * m := by
  classical
  have t (j) : 0 < missingPart A u j := by
    by_cases e : j ∈ A <;> simp [missingPart,e,up j]
  have eq (e : E) : N.flux u e =
      N.flux (residentPart A u) e * monomial (missingPart A u) (N.src e) := by
    unfold flux
    rw [mul_assoc,splitMass]
  unfold linkMajor
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨a,d⟩ := (Finset.mem_filter.mp he).2
  have w := b _ a (d.trans_eq (projectedDegree A (N.src e)).symm)
  rw [projectMass] at w
  rw [eq,mul_right_comm,abs_mul,abs_of_pos (monomialPos t _)]
  exact mul_le_mul_of_nonneg_left w (abs_nonneg _)

theorem linkCompact
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (q : S → ℝ) (r : S → ℕ) (n : ℕ) (k : F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ U,
      N.linkMajor A r F v M n k ≤ B ∧ N.linkCost A r F v M q n k ≤ B := by
  classical
  have d (v) (b : v ∈ U) (a : S → ℕ) :
      ContinuousAt (fun x => charge a (N.linkCoeff A F x M n k)) v := by
    have t (i) : ContinuousAt (fun x => N.linkCoeff A F x M n k i) v := by
      by_cases m : i ∈ donors A F
      · simp only [linkCoeff,ite_eq_left m]
        exact (contDiffAt_pi.mp (contDiffAt_pi.mp (faceSmooth c (pos v b) (ub v b) n) i) k).continuousAt
      simp only [linkCoeff,ite_eq_right m]
      exact continuousAt_const
    unfold charge
    fun_prop
  have a : ContinuousOn (fun x => N.linkMajor A r F x M n k) U := by
    have g : Continuous (residentPart A) := by
      apply continuous_pi
      intro i
      by_cases m : i ∈ A
      · simp only [residentPart,ite_eq_left m]
        exact continuous_const
      simp only [residentPart,ite_eq_right m]
      exact continuous_apply i
    intro v b
    apply ContinuousAt.continuousWithinAt
    have t := d v b
    simp only [linkMajor,flux,monomial]
    fun_prop
  have w : ContinuousOn (fun x => N.linkCost A r F x M q n k) U := by
    intro v b
    apply ContinuousAt.continuousWithinAt
    have t (e) : ContinuousAt (fun x => N.linkExtend A r (N.linkCoeff A F x M n k) (N.dst e)) v := by
      by_cases m : projection A (N.dst e) ∈ N.linkage A r
      · simp only [linkExtend,ite_eq_left m]
        exact d v b _
      simp only [linkExtend,ite_eq_right m]
      exact continuousAt_const
    unfold linkCost
    fun_prop
  obtain ⟨C,ca⟩ := compact.exists_bound_of_continuousOn a
  obtain ⟨D,da⟩ := compact.exists_bound_of_continuousOn w
  refine ⟨|C|+|D|,by positivity,fun v b => ?_⟩
  constructor
  · exact (le_abs_self _).trans (((ca v b).trans (le_abs_self C)).trans
      (le_add_of_nonneg_right (abs_nonneg D)))
  exact (le_abs_self _).trans (((da v b).trans (le_abs_self D)).trans
    (le_add_of_nonneg_left (abs_nonneg C)))

end SpatialBarrier.Network

end

/-! ### TraceHighCap (Part14) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ} {r : S → ℕ}

theorem Balanced.linkCap (h : N.Balanced q) (a : E → S → ℕ)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) (r : S → ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (u : S → ℝ) (m : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → N.dissipation u q ≤ m → monomial (missingPart A u) r ≤ m →
      ∀ e, N.linked A r (projection A (a e)) → monomial (u/q) (a e) ≤ R*m := by
  obtain ⟨C,cp,b⟩ := h.linkBox lp mp r
  let Z := fun e => monomial (residentPart A M/q) (a e)
  have zp (e) : 0 ≤ Z e := (monomialPos (u := residentPart A M/q)
    (fun i => div_pos (residentPos A mp i) (h.1 i)) (a e)).le
  have cn := zero_le_one.trans cp
  have sp : 0 ≤ ∑ e, Z e := Finset.sum_nonneg fun e _ => zp e
  refine ⟨(∑ e, Z e)*(2*C),by positivity,?_⟩
  intro u m up l v sm paid rmax e t
  have mn := (N.entropyPositive h.1 up).trans paid
  have z := (b u m up l v sm paid _ t).2
  rw [projectMass] at z
  have y : monomial (missingPart A u) (a e) ≤ 2*C*m := by
    linarith only [z,mul_le_mul_of_nonneg_left rmax cn]
  rw [mul_assoc]
  refine (targetUpper h.1 up v (a e)).trans ?_
  exact (mul_le_mul_of_nonneg_left y (zp e)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => zp j)
      (Finset.mem_univ e)) (by positivity))

end SpatialBarrier.Network

end

