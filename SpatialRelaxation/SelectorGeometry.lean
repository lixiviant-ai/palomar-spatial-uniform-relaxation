module

/- Chart geometry adapted from Spatial.Parts 12–17 of spatial-global-attractor
   (Apache-2.0). Only the sections for uniform regularity are included.
   Namespace and imports have been localized. -/

public import SpatialRelaxation.TensorReady
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-! ### EntryTranslate (Part12) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (D : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

noncomputable def translate (t α : ℝ) (P : Profile n ι) : Profile n ι where
  x i := P.x i + t
  b j i := P.b j i + t
  w := P.w
  p := P.p
  χ := P.χ / α

omit [Fintype J] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
theorem translateZero (P : Profile n ι) : translate 0 1 P = P := by
  simp [translate]

omit [∀ i, DecidableEq (ι i)] in
theorem scaleKernel (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ t α : ℝ)
    (P : Profile n ι) (p : 0 < α) :
    α * (translate t α P).kernel D G I δ = (translate t 1 P).kernel D G I δ := by
  unfold kernel
  change α * (P.χ / α * outer δ _) = P.χ / 1 * outer δ _
  rw [← mul_assoc,mul_div_cancel₀ _ p.ne',div_one]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → Profile n ι} {x : X}

omit [Fintype J] [∀ i, DecidableEq (ι i)] in
theorem translateFields (sm : SmoothFields P x) (t α : ℝ) :
    SmoothFields (fun y => translate t α (P y)) x := by
  exact ⟨contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp sm.sel i).add contDiffAt_const,
    fun i => contDiffAt_pi.mpr fun j => (contDiffAt_pi.mp (sm.donor i) j).add contDiffAt_const,
    sm.weight,sm.prob,sm.cut.div_const α⟩

omit [Fintype J] [∀ i, DecidableEq (ι i)] in
theorem translateJoint (sm : SmoothFields P x) :
    SmoothFields (fun z : ℝ × X => translate z.1 1 (P z.2)) (0,x) := by
  have e : ContDiffAt ℝ 1 (@Prod.snd ℝ X) (0,x) := by fun_prop
  have lift {f : X → ℝ}
      (h : ContDiffAt ℝ 1 f x) : ContDiffAt ℝ 1 (fun z : ℝ × X => f z.2) (0,x) := by
    exact ContDiffAt.comp (g := f) (0,x) h e
  refine ⟨?_,?_,fun i => contDiffAt_pi.mpr fun j => lift (contDiffAt_pi.mp (sm.weight i) j),fun i => lift (sm.prob i),?_⟩
  · exact contDiffAt_pi.mpr fun i => (lift (contDiffAt_pi.mp sm.sel i)).add
      (by fun_prop : ContDiffAt ℝ 1 (@Prod.fst ℝ X) (0,x))
  · intro i
    exact contDiffAt_pi.mpr fun j => (lift (contDiffAt_pi.mp (sm.donor i) j)).add
      (by fun_prop : ContDiffAt ℝ 1 (@Prod.fst ℝ X) (0,x))
  exact (lift sm.cut).div_const 1

end SpatialBarrier.Entry

end

/-! ### EntryFlow (Part12) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

noncomputable def invMember (y : Fin n → S → ℝ) :=
  (D.prob k (y k) (l k))⁻¹

noncomputable def flow (α : ℝ) (x v : Fin n → S → ℝ) : Profile n ι where
  x j := v j (l j).val.val * invMember D l j x +
    x j (l j).val.val * fderiv ℝ (invMember D l j) x v
  b a i := v ((D.T a).slot i) (D.donor a i)
  w a i := fderiv ℝ (fun y => (D.raw l y).w a i) x v
  p a := fderiv ℝ (fun y => (D.raw l y).p a) x v
  χ := fderiv ℝ (fun y => (D.raw l y).χ) x v / α

structure Jets (V : ℝ) (x v w : Fin n → S → ℝ) : Prop where
  inv : JetBound (invMember D l k) x v w 1 V
  yield : ∀ a i, JetBound (fun y => (D.raw l y).w a i) x v w 1 V
  patch : ∀ a, JetBound (fun y => (D.raw l y).p a) x v w 1 V
  cut : SmoothNear (fun y => (D.raw l y).χ) x

theorem memberDeriv (h : JetBound (invMember D l k) x v w 1 V) (t α : ℝ) :
    HasDerivAt (fun r : ℝ => (translate t α (D.raw l (x+r • v))).x k)
      ((flow D l α x v).x k) 0 := by
  let i := (l k).val.val
  have c : HasDerivAt (fun r : ℝ => x k i + r*v k i) (v k i) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (v k i)).const_add (x k i))
  have a := (c.mul (along x v h.smooth.diff)).add_const t
  simp only [zero_smul,zero_mul,add_zero] at a
  simpa only [i,translate,Selection.raw,flow,invMember,div_eq_mul_inv,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Pi.mul_def] using a

theorem weightArc [∀ a, Fintype (ι a)] (h : Jets D l k V x v w)
    (vp : 1 ≤ V) (p : ∀ a i, 0 < (D.raw l x).w a i)
    (off : ∀ j, j ≠ k → v j = 0) (other : ∀ j, j ≠ k → w j = 0) (a : Fin n → β) :
    (D.T a).SmoothArc k ((V+1)*V) (fun r : ℝ => (D.raw l (x+r • v)).w a)
      (fun r i => deriv (fun s : ℝ => (D.raw l (x+s • v)).w a i) r)
      (fun r => (flow D l α (x+r • v) w).w a) := by
  apply eventually_all.mpr
  intro i
  let f := fun y => (D.raw l y).w a i
  have ev := slotLine (h.yield a i) (p a i) vp
  have d : deriv (fun s : ℝ => f (x+s • v)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ f (x+s • v) v := ev.mono fun _ e => e.2.1.deriv
  filter_upwards [ev,d.eventuallyEq_nhds] with r u m
  obtain ⟨pos,b,c,e,j,ub⟩ := u
  have un := j.first
  have bw := j.second
  have bm := j.mixed
  simp only [one_mul] at un bw bm
  refine ⟨pos,b.differentiableAt.hasDerivAt,c.congr m.symm,e.differentiableAt,
    b.deriv.symm ▸ un,bw,?_,?_,ub⟩
  · exact e.deriv.symm ▸ bm
  intro ne
  have zero (z y : Fin n → S → ℝ) (dy : DifferentiableAt ℝ f y)
      (o : ∀ j, j ≠ k → z j = 0) : fderiv ℝ f y z = 0 := by
    have eq : (fun s : ℝ => f (y+s • z)) = fun _ => f y := by
      ext s
      simp [f,Selection.raw,o _ ne]
    have r₀ := along y z dy
    rw [eq] at r₀
    exact r₀.unique (hasDerivAt_const _ _)
  exact ⟨b.deriv.trans (zero v _ j.smooth.diff off),zero w _ j.smooth.diff other⟩

end SpatialBarrier.Entry

end

/-! ### EntryFamily (Part12) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

variable [Fintype β]

def region (n : ℕ) (U : Set (S → ℝ)) := {x : Fin n → S → ℝ | ∀ j, x j ∈ U}

omit [Fintype E] [DecidableEq S] [Fintype S] in
theorem compactRegion (n : ℕ) (k : IsCompact U) : IsCompact (region n U) := by
  simpa [region,Set.pi,Set.mem_ofPred_eq] using! isCompact_univ_pi (fun _ : Fin n => k)

theorem shareDiff (r : D.Regular U) (h : x ∈ region n U) :
    ContDiffAt ℝ ∞ (fun y : Fin n → S → ℝ => D.prob k (y k) (l k)) x :=
  contDiffAt_pi.mp ((r.speed k _ (h k)).comp x
    (show ContDiffAt ℝ ∞ (fun y : Fin n → S → ℝ => y k) x by fun_prop)) (l k)

theorem cutDiff (r : D.Regular U) (h : x ∈ region n U) :
    ContDiffAt ℝ ∞ (fun y => (D.raw l y).χ) x :=
  contDiffAt_prod (t := Finset.univ) (f := fun j (y : Fin n → S → ℝ) =>
    D.cut (y j)*D.prob j (y j) (l j)) fun j _ =>
    (((r.cut _ (h j)).2.2).comp x (show ContDiffAt ℝ ∞ (fun y : Fin n → S → ℝ => y j) x
      by fun_prop)).mul (shareDiff D l j r h)

theorem uniformJets [∀ a, Fintype (ι a)] (r : D.Regular U) (c : IsCompact U) (R : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ V ≥ B, ∀ χ : (S → ℝ) → ℝ,
      let P : Selection N A F e ι := { D with cut := χ }
      P.Regular U → ∀ l k, ∀ x ∈ interior (region n U), ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R →
        Jets P l k V x v w := by
  have b := compactRegion n c
  let I := fun j : (∀ b, (e b).val) × Fin n => invMember D j.1 j.2
  have ci (j) (y) (h : y ∈ region n U) : ContDiffAt ℝ ∞ (I j) y :=
    (shareDiff D j.1 j.2 r h).inv (r.share j.2 _ (h j.2) _).1.ne'
  let W := fun i : (∀ b, (e b).val) × (Σ a, ι a) => fun y => (D.raw i.1 y).w i.2.1 i.2.2
  have cw (i) (y) (h : y ∈ region n U) : ContDiffAt ℝ ∞ (W i) y := by
    let j := (D.T i.2.1).slot i.2.2
    have m := (r.motion _ (h j)).comp y (show ContDiffAt ℝ ∞
      (fun u : Fin n → S → ℝ => u j) y by fun_prop)
    exact contDiffAt_pi.mp (contDiffAt_pi.mp m (D.donor i.2.1 i.2.2)) (e j)
  let P := fun i : (∀ b, (e b).val) × (Fin n → β) => fun y => (D.raw i.1 y).p i.2
  have cp (i) (y) (h : y ∈ region n U) : ContDiffAt ℝ ∞ (P i) y :=
    contDiffAt_prod (t := Finset.univ) (f := fun j (u : Fin n → S → ℝ) => D.patch (i.2 j) (u j))
      fun j _ => ((r.patch _ (h j)).2.2 (i.2 j)).comp y
        (show ContDiffAt ℝ ∞ (fun u : Fin n → S → ℝ => u j) y by fun_prop)
  obtain ⟨A₁,ap,ai⟩ := interiorFamily b I ci R
  obtain ⟨A₂,_,aw⟩ := interiorFamily b W cw R
  obtain ⟨A₃,_,ac⟩ := interiorFamily b P cp R
  refine ⟨max A₁ (max A₂ A₃),ap.trans (le_max_left _ _),?_⟩
  intro V vb χ Q q l k x hx v w hv hw
  obtain ⟨v₁,v₂,v₃⟩ := max_le_iff.mp vb |>.imp_right max_le_iff.mp
  refine ⟨(ai x hx v w hv hw (l,k)).enlarge v₁,
    fun i j => (aw x hx v w hv hw (l,⟨i,j⟩)).enlarge v₂,
    fun i => (ac x hx v w hv hw (l,i)).enlarge v₃,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact cutDiff Q l q hy

end SpatialBarrier.Entry

end

/-! ### EntryTube (Part12) -/


section

open MeasureTheory Set Filter Topology
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    {N : Network S E} {q : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {R : Set ℝ} {A : Finset S} {x : ℝ → ℝ}
    {κ s : ℝ}

def Tube (A : Finset S) (κ s : ℝ) (y : S → ℝ) :=
  missing A y < s ∧ ∀ i ∉ A, κ ≤ y i

theorem lateProxy (cl : N.Clusters μ u q 0 R)
    (hi : ∀ t ∈ R, ∀ i, Integrable (fun y => u t y i) μ)
    (tr : N.Tracks μ u q R A x) (ε : ℝ) (ep : 0 < ε) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ R, D ≤ t → |missing A (mean μ u t) - x t| < ε := by
  by_contra! no
  choose τ r hn bad using fun n : ℕ => no (n:ℝ) (by positivity)
  have ht : Tendsto τ atTop atTop := tendsto_atTop_mono hn tendsto_natCast_atTop_atTop
  obtain ⟨z,c,p,e,φ,hφ,l⟩ := cl τ (fun n => (Nat.cast_nonneg _).trans (hn n)) r ht
  have hz : N.TailProfile μ u q R z :=
    ⟨c,p,e,τ ∘ φ,fun _ => r _,ht.comp hφ.tendsto_atTop,l⟩
  have lim (i : S) : Tendsto (fun n => mean μ u (τ (φ n)) i) atTop (𝓝 (z i)) :=
    meanLimit (μ := μ) (fun n y => u (τ (φ n)) y i) (z i) (fun _ => hi _ (r _) i) (l i)
  have m := tendsto_finsetSum A (fun i _ => lim i)
  obtain ⟨ψ,hψ,pt⟩ := vectorAlmostEverywhere (μ := μ) (u ∘ τ ∘ φ) z (fun _ => hi _ (r _)) l
  have k := tr z hz (τ ∘ φ ∘ ψ) (fun _ => r _) pt
  have a := ((m.comp hψ.tendsto_atTop).sub k).abs
  have y := ge_of_tendsto a (Eventually.of_forall fun n => bad (φ (ψ n)))
  exact ep.not_ge (by simpa only [missing,sub_self,abs_zero] using! y)

theorem residentFloor (cl : N.Clusters μ u q 0 R)
    (hi : ∀ t ∈ R, ∀ i, Integrable (fun y => u t y i) μ)
    (face : N.CriticalFace μ u q R A) :
    ∃ κ > (0:ℝ), ∃ D : ℝ, ∀ t ∈ R, D ≤ t → missing A (mean μ u t) < κ →
      ∀ i ∉ A, κ ≤ mean μ u t i := by
  classical
  obtain ⟨a,ha⟩ := face.1
  have ne : (Finset.univ : Finset S).Nonempty := ⟨a,Finset.mem_univ _⟩
  have each (i : S) : ∃ D κ : ℝ, 0 < κ ∧ ∀ t ∈ R, D ≤ t →
      missing A (mean μ u t) < κ → i ∉ A → κ ≤ mean μ u t i := by
    by_cases g : i ∈ A
    · exact ⟨0,1,one_pos,fun _ _ _ _ b => False.elim (b g)⟩
    obtain ⟨D,k,p,h⟩ := N.residentGap u q 0 R hi cl A face i g
    exact ⟨D,k,p,fun t r d l _ => h t r d l⟩
  choose D k p h using each
  obtain ⟨i,_,m⟩ := Finset.exists_min_image Finset.univ k ne
  obtain ⟨j,_,l⟩ := Finset.exists_max_image Finset.univ D ne
  refine ⟨k i,p i,D j,?_⟩
  intro t r d v u₁ b
  have w := m u₁ (Finset.mem_univ _)
  exact w.trans (h u₁ t r ((l u₁ (Finset.mem_univ _)).trans d) (v.trans_le w) b)

end SpatialBarrier.Entry

end

/-! ### EntryBox (Part12) -/


section

open Real Set Filter Topology SpatialBarrier.Correction SpatialBarrier.Network
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S]

theorem boxCut (A : Finset S) (M : S → ℝ) {κ ε : ℝ} (kp : 0 < κ) (ep : 0 < ε) :
    ∃ χ : (S → ℝ) → ℝ, HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, SmoothNear χ x) ∧
      (∀ x : S → ℝ, (∀ i, 0 ≤ x i) → missing A x ≤ ε →
        (∀ i ∉ A, κ ≤ x i) → (∀ i, x i ≤ M i) → χ x = 1) ∧
      (∀ x ∈ tsupport χ, (∀ i ∉ A, κ/2 ≤ x i) ∧ missing A x ≤ 2*ε ∧
        (∀ i, x i ≤ M i+1)) ∧
      ∃ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ x, χ x = (ψ x)^2 := by
  classical
  let a := fun (x : S → ℝ) i => if i ∈ A then x i + 1 else (2*x i - κ)/κ
  let b := fun (x : S → ℝ) i => M i + 1 - x i
  let t := fun x => (2*ε-missing A x)/ε
  let f := fun x i => smoothTransition (a x i)*smoothTransition (b x i)
  let ψ := fun x => smoothTransition (t x) * ∏ i, f x i
  let χ := fun x => (ψ x)^2
  have c (j) : ContDiff ℝ ∞ (fun x => a x j) := by
    by_cases h : j ∈ A <;> simp [a,h] <;> fun_prop
  have d (j) : ContDiff ℝ ∞ (fun x => b x j) := by unfold b; fun_prop
  have e : ContDiff ℝ ∞ t := by unfold t missing; fun_prop
  have cp : ContDiff ℝ ∞ ψ := (smoothTransition.contDiff.comp e).mul
    (contDiff_prod (f := fun i x => f x i) fun j _ =>
      (smoothTransition.contDiff.comp (c j)).mul (smoothTransition.contDiff.comp (d j)))
  have sm : ContDiff ℝ ∞ χ := cp.pow 2
  let L := fun i => if i ∈ A then (-1:ℝ) else κ/2
  let V := Icc L (fun i => M i+1) ∩ {x | missing A x ≤ 2*ε}
  have k : IsCompact V := isCompact_Icc.inter_right
    (isClosed_le (by unfold missing; fun_prop) continuous_const)
  have sub : tsupport χ ⊆ V := by
    refine closure_minimal ?_ k.isClosed
    intro x hx
    have hz (i) : f x i ≠ 0 := by
      intro u
      have z : ∏ j, f x j = 0 := Finset.prod_eq_zero (Finset.mem_univ _) u
      exact hx (by simp [χ,ψ,z])
    have low (i) : 0 < a x i := by
      by_contra! h
      exact hz i (by simp [f,smoothTransition.zero_of_nonpos h])
    have high (i) : 0 < b x i := by
      by_contra! h
      exact hz i (by simp [f,smoothTransition.zero_of_nonpos h])
    have h : 0 < t x := by
      by_contra! g
      exact hx (by simp [χ,ψ,smoothTransition.zero_of_nonpos g])
    refine ⟨⟨?_,fun i => (sub_pos.mp (high i)).le⟩,(sub_pos.mp
      ((div_pos_iff_of_pos_right ep).mp h)).le⟩
    intro i
    have j := low i
    by_cases y : i ∈ A
    · simp only [a,L,y,ite_true] at j ⊢
      linarith
    simp only [a,L,y,ite_false] at j ⊢
    linarith [(div_pos_iff_of_pos_right kp).mp j]
  refine ⟨χ,IsCompact.of_isClosed_subset k (isClosed_tsupport χ) sub,?_,
    fun _ => Eventually.of_forall fun _ => sm.contDiffAt,?_,?_,ψ,cp,fun _ => rfl⟩
  · intro x
    have p (i) : 0 ≤ f x i := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
    have q (i) : f x i ≤ 1 := (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)
    have r := Finset.prod_nonneg (s := Finset.univ) fun i _ => p i
    have u := Finset.prod_le_one₀ (s := Finset.univ) (fun i _ => p i) (fun i _ => q i)
    exact ⟨sq_nonneg _,pow_le_one₀ (mul_nonneg (smoothTransition.nonneg _) r)
      ((mul_le_of_le_one_left r (smoothTransition.le_one _)).trans u)⟩
  · intro x p m l u
    have j : 1 ≤ t x := (le_div_iff₀ ep).mpr (by linarith)
    have g (i) : 1 ≤ a x i := by
      unfold a
      split
      · linarith [p i]
      next h => exact (le_div_iff₀ kp).mpr (by linarith [l i h])
    have w (i) : 1 ≤ b x i := by unfold b; linarith [u i]
    have z : ∏ i, f x i = 1 := Finset.prod_eq_one fun i _ => by
      simp [f,smoothTransition.one_of_one_le (g i),smoothTransition.one_of_one_le (w i)]
    simp [χ,ψ,z,smoothTransition.one_of_one_le j]
  intro x a
  obtain ⟨⟨l,u⟩,w⟩ := sub a
  exact ⟨fun i h => by simpa only [L,h,ite_false] using! l i,w,u⟩

end SpatialBarrier.Entry

end
/-! ### ChartBridgeClass (Part13) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] {N : Network S E} {q : S → ℝ}

theorem Conservative.strictCeiling (cons : N.Conservative) (hq : ∀ i, 0 < q i) :
    ∃ M : S → ℝ, (∀ i, 0 < M i) ∧
      ∀ z : S → ℝ, N.SameClass z q → (∀ i, 0 ≤ z i) → ∀ i, z i < M i := by
  obtain ⟨w,p,inv⟩ := cons
  let b := ∑ i, w i * q i
  have a : 0 ≤ b := Finset.sum_nonneg fun i _ => (mul_pos (p i) (hq i)).le
  refine ⟨fun i => b / w i + 1,fun i => add_pos_of_nonneg_of_pos
    (div_nonneg a (p i).le) one_pos,?_⟩
  intro z same zp i
  have h := same w inv
  simp_rw [mul_sub, Finset.sum_sub_distrib] at h
  refine lt_of_le_of_lt ?_ (lt_add_one _)
  apply (le_div_iff₀ (p i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (fun j _ => mul_nonneg (p j).le (zp j))
    (Finset.mem_univ i)).trans_eq (sub_eq_zero.mp h)

end SpatialBarrier.Network

end

/-! ### ChartBridgeSite (Part13) -/


section

open Real Filter Topology Set
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] [DecidableEq S] {A : Finset S}
    {M z : S → ℝ} {κ : ℝ}

def residentBox (A : Finset S) (M : S → ℝ) (κ : ℝ) : Set (S → ℝ) :=
  Icc (fun i => if i ∈ A then -1 else κ/4) (fun i => M i + 2)

theorem residentInterior (kp : 0 < κ) (p : ∀ i, -(1:ℝ)/2 < z i) (ub : ∀ i, z i ≤ M i+1)
    (r : ∀ i ∉ A, κ/2 ≤ z i) :
    ∀ᶠ x in 𝓝 z, x ∈ residentBox A M κ := by
  let a := fun i => if i ∈ A then (-1:ℝ) else κ/4
  have t : ∀ᶠ x in 𝓝 z, ∀ i, a i < x i ∧ x i < M i + 2 := by
    apply eventually_all.mpr
    intro i
    have lower : a i < z i := by
      by_cases h : i ∈ A
      · simpa [a,h] using! (show -1 < z i by linarith [p i])
      simpa [a,h] using! (show κ/4 < z i by linarith [r i h])
    have u := (continuous_apply i : Continuous (fun x : S → ℝ => x i)).tendsto z
    exact (u.eventually (lt_mem_nhds lower)).and
      (u.eventually (gt_mem_nhds (show z i < M i + 2 by linarith [ub i])))
  exact t.mono fun _ h => ⟨fun i => (h i).1.le,fun i => (h i).2.le⟩

theorem residentNear (kp : 0 < κ) (p : ∀ i, 0 ≤ z i) (ub : ∀ i, z i < M i)
    (r : ∀ i ∉ A, κ ≤ z i) :
    ∀ᶠ x in 𝓝 z, x ∈ residentBox A M κ :=
  residentInterior kp (fun i => by linarith [p i]) (fun i => by linarith [ub i])
    (fun i h => (half_lt_self kp).le.trans (r i h))

omit [Fintype S] in
theorem residentBoxPos (kp : 0 < κ) (h : z ∈ residentBox A M κ) (i : S) (o : i ∉ A) :
    0 < z i := (show 0 < κ/4 by positivity).trans_le (by simpa only [ite_eq_right o] using! h.1 i)

omit [Fintype S] in
theorem residentBoxSupport (p : 0 ≤ z) (lo : ∀ i ∉ A, κ/2 ≤ z i) (ub : ∀ i, z i ≤ M i+1) :
    z ∈ residentBox A M κ := by
  refine ⟨?_,fun i => (ub i).trans (by linarith)⟩
  intro i
  by_cases a : i ∈ A
  · simpa only [ite_eq_left a] using! (show -1 ≤ z i from (by norm_num : (-1:ℝ) ≤ 0).trans (p i))
  simpa only [ite_eq_right a] using! (show κ/4 ≤ z i by linarith [lo i a,show 0 ≤ z i from p i])

end SpatialBarrier.Network

open Filter Topology Real Set
open scoped ContDiff
namespace SpatialBarrier.Network
open Correction

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {κ : ℝ}

structure PhysicalCut (A : Finset S) (M : S → ℝ) (κ s : ℝ) (χ : (S → ℝ) → ℝ) : Prop where
  compact : HasCompactSupport χ
  smooth : ∀ x, SmoothNear χ x
  bound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  one : ∀ x, (∀ i, 0 ≤ x i) → missing A x ≤ s/2 →
    (∀ i ∉ A, κ ≤ x i) → (∀ i, x i ≤ M i) → χ x = 1
  cover : ∀ x ∈ tsupport χ, 0 ≤ x → x ∈ residentBox A M κ ∧ missing A x ≤ s
  resident : ∀ x ∈ tsupport χ, ∀ i, i ∉ A → 0 < x i ∧ x i < M i+2
  interior : ∀ x ∈ tsupport χ, (∀ i, -(1:ℝ)/2 < x i) → x ∈ _root_.interior (residentBox A M κ)
  total : ∀ x ∈ tsupport χ, missing A x ≤ s
  square : ∃ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ x, χ x = (ψ x)^2

theorem physicalCut (A : Finset S) (M : S → ℝ) (kp : 0 < κ) {s : ℝ} (sp : 0 < s) :
    ∃ χ, PhysicalCut A M κ s χ := by
  obtain ⟨χ,h,b,v,l,u,w⟩ := Entry.boxCut A M kp (half_pos sp)
  refine ⟨χ,h,v,b,l,?_,?_,?_,?_,w⟩
  · intro x hx p
    obtain ⟨a,d,c⟩ := u x hx
    exact ⟨residentBoxSupport p a c,by linarith only [d]⟩
  · intro x hx i t
    obtain ⟨a,_,c⟩ := u x hx
    exact ⟨(half_pos kp).trans_le (a i t),(c i).trans_lt (by linarith)⟩
  · intro x hx p
    obtain ⟨a,_,c⟩ := u x hx
    exact mem_interior_iff_mem_nhds.mpr (residentInterior kp p c a)
  intro x hx
  linarith only [(u x hx).2.1]

end SpatialBarrier.Network

end

/-! ### TraceHighLip (Part13) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ}

noncomputable def linkMultiplier (N : Network S E) (A : Finset S)
    (F : Finset (Finset A)) (M : S → ℝ) (n : ℕ) (k : F) (e : E) (u : S → ℝ) :=
  N.flux (residentPart A u) e *
    (charge (projection A (N.dst e)) (N.linkCoeff A F u M n k) -
      charge (projection A (N.src e)) (N.linkCoeff A F u M n k))

omit [DecidableEq S] in
theorem rootBoxLipschitz {U : Set (S → ℝ)} (compact : IsCompact U) (f : (S → ℝ) → ℝ)
    (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ U, |f x| ≤ K ∧ ∀ y ∈ U, ∀ J : ℝ,
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, |√(x i)-√(y i)| ≤ √J) →
      |f x - f y| ≤ K*√J := by
  have a : LocallyLipschitzOn U f := by
    intro x hx
    obtain ⟨C,t,b,c⟩ := (smooth x hx).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds b,c⟩
  obtain ⟨C,d⟩ := a.exists_lipschitzOnWith_of_compact compact
  obtain ⟨B,b⟩ := compact.exists_bound_of_continuousOn a.continuousOn
  obtain ⟨H,h⟩ := compact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let L := 2*√H
  have l : 0 ≤ L := by unfold L; positivity
  refine ⟨|B|+C*L,by positivity,?_⟩
  intro x u
  refine ⟨((b x u).trans (le_abs_self B)).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro y v J xp yp p
  have a' (z) (m : z ∈ U) (i) : √(z i) ≤ √H :=
    sqrt_le_sqrt ((le_abs_self _).trans
      ((show ‖z i‖ ≤ ‖z‖ from norm_le_pi_norm z i).trans (h z m)))
  have q : ‖x-y‖ ≤ L*√J := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have w := mul_le_mul (add_le_add (a' x u i) (a' y v i)) (p i)
      (abs_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    rwa [← abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),← abs_mul,
      ← sq_sub_sq,sq_sqrt (xp i).le,sq_sqrt (yp i).le,← two_mul] at w
  have t := d.dist_le_mul x u y v
  rw [Real.dist_eq,dist_eq_norm] at t
  refine t.trans ((mul_le_mul_of_nonneg_left q C.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sqrt_nonneg _)

theorem linkMultiplierSmooth
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    {u : S → ℝ} (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (e : E) : ContDiffAt ℝ 1 (N.linkMultiplier A F M n k e) u := by
  classical
  have g : ContDiff ℝ 1 (residentPart A) := by
    apply contDiff_pi.mpr
    intro i
    by_cases m : i ∈ A
    · simp only [residentPart,ite_eq_left m]
      exact contDiff_const
    simp only [residentPart,ite_eq_right m]
    fun_prop
  have d (i) : ContDiffAt ℝ 1 (fun x => N.linkCoeff A F x M n k i) u := by
    by_cases m : i ∈ donors A F
    · simp only [linkCoeff,ite_eq_left m]
      exact (contDiffAt_pi.mp (contDiffAt_pi.mp (faceSmooth c p ub n) i) k).of_le (by simp)
    simp only [linkCoeff,ite_eq_right m]
    exact contDiffAt_const
  unfold linkMultiplier flux monomial charge
  fun_prop

end SpatialBarrier.Network

end

/-! ### TraceHighYield (Part13) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ}

theorem yieldRootBox
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    {U : Set (S → ℝ)} (compact : IsCompact U) (p : ∀ u ∈ U, ∀ j, j ∉ A → 0 < u j)
    (ub : ∀ u ∈ U, ∀ j, j ∉ A → u j ≤ M j)
    (mp : ∀ j, j ∉ A → 0 < M j) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : F, ∀ i ∈ N.capableRow A F k, ∀ x ∈ U,
      √(N.faceYield A F x M n i k) ≤ K ∧
      ∀ y ∈ U, ∀ J : ℝ, (∀ j, 0 < x j) → (∀ j, 0 < y j) →
      (∀ j, |√(x j)-√(y j)| ≤ √J) →
      |√(N.faceYield A F x M n i k)-√(N.faceYield A F y M n i k)| ≤ K*√J := by
  classical
  let X := Σ k : F, ↥(N.capableRow A F k)
  let f (a : X) (x) := √(N.faceYield A F x M n a.2.val a.1)
  have smooth (a : X) (x) (m : x ∈ U) : ContDiffAt ℝ 1 (f a) x := by
    obtain ⟨d,t⟩ : a.2.val ∈ donors A F ∧ N.reachesGroup A F a.2.val a.1 :=
      Finset.mem_filter.mp a.2.property
    obtain ⟨δ,b,g⟩ := yieldFloor c compact p ub mp d t
    have aux : ContDiffAt ℝ 1 (fun z => N.faceYield A F z M n a.2.val a.1) x :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp (faceSmooth c (p x m) (ub x m) n)
        a.2.val) a.1).of_le (by simp)
    exact aux.sqrt (b.trans_le (g x m n)).ne'
  choose K kp b using fun a => rootBoxLipschitz compact (f a) (smooth a)
  refine ⟨∑ a, K a, Finset.sum_nonneg fun a _ => kp a, ?_⟩
  intro k i m x hx
  let a : X := ⟨k,⟨i,m⟩⟩
  have le : K a ≤ ∑ t, K t := Finset.single_le_sum (fun t _ => kp t) (Finset.mem_univ a)
  refine ⟨((le_abs_self _).trans (b a x hx).1).trans le,?_⟩
  intro y hy J xp yp dist
  exact ((b a x hx).2 y hy J xp yp dist).trans (mul_le_mul_of_nonneg_right le (sqrt_nonneg _))

end SpatialBarrier.Network

end

/-! ### ChartBridgeShares (Part14) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {U : Set (S → ℝ)}

theorem selectionCeiling {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (compact : IsCompact U) (p : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i)
    (mp : ∀ i, i ∉ A → 0 < M i) (m : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ k : F, ∀ i ∈ N.capableRow A F k, ∀ x ∈ U,
      0 < N.faceYield A F x M m i k ∧ N.faceYield A F x M m i k ≤ H := by
  classical
  obtain ⟨K,_,w⟩ := yieldRootBox c compact p ub mp m
  refine ⟨K^2,sq_nonneg _,?_⟩
  intro k i h x b
  obtain ⟨d,t⟩ : i ∈ donors A F ∧ N.reachesGroup A F i k := Finset.mem_filter.mp h
  obtain ⟨δ,y,z⟩ := yieldFloor c compact p ub mp d t
  have a := y.trans_le (z x b m)
  exact ⟨a,(sqrt_le_iff.mp (w k i h x b).1).2⟩

theorem uniformShare (fam : terminalFamily (departureSupport (N.departure A)) F)
    (p : ∀ k : F, E → k.val) (pk : ∀ k : F, N.Picks A k.val (p k))
    (r : ∀ k : F, k.val)
    (compact : IsCompact U) (u : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ k : F, ∀ x ∈ U, ∀ i : k.val,
      0 < N.groupWeight A k.val (p k) (r k) x i ∧
      N.groupWeight A k.val (p k) (r k) x i ≤ 1 ∧
      1 ≤ H * N.groupWeight A k.val (p k) (r k) x i := by
  choose K kp b using fun k : F => (pk k).uniformWeight (fam.1 _ k.property) U compact u (r k)
  have z (k) := zero_le_one.trans (kp k)
  refine ⟨1+∑ k, K k,le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => z k),?_⟩
  intro k x hx i
  obtain ⟨a,d,y⟩ := b k x hx i
  have t := Finset.single_le_sum (fun l _ => z l) (Finset.mem_univ k)
  exact ⟨a,d,y.trans (mul_le_mul_of_nonneg_right (t.trans (le_add_of_nonneg_left zero_le_one)) a.le)⟩

end SpatialBarrier.Network

end

/-! ### ChartBridgeDomain (Part15) -/


section

open Filter Topology Set
namespace SpatialBarrier.Network

variable {S : Type*} {n : ℕ} {A : Finset S} {U : Set (S → ℝ)}
    {s : ℝ}

def selectionDomain (A : Finset S) (U : Set (S → ℝ)) (s : ℝ) : Set (Fin n → S → ℝ) :=
  {u | ∀ j, u j ∈ U ∧ 0 ≤ u j ∧ missing A (u j) ≤ s}

theorem selectionDomainClosed (A : Finset S) (s : ℝ) (h : IsClosed U) :
    IsClosed (selectionDomain (n := n) A U s) := by
  have m : Continuous (missing A) := by unfold missing; fun_prop
  unfold selectionDomain
  rw [ofPred_forall]
  exact isClosed_iInter fun j => (h.preimage (continuous_apply j)).inter
    ((isClosed_Ici.preimage (continuous_apply j)).inter
      (isClosed_Iic.preimage (m.comp (continuous_apply j))))

theorem selectionDomainNear {z : S → ℝ} (sm : missing A z < s)
    (hu : ∀ᶠ y in 𝓝[Ici 0] z, y ∈ U) :
    ∀ᶠ v in 𝓝[Ici 0] (fun _ : Fin n => z), v ∈ selectionDomain A U s := by
  have m : Continuous (missing A) := by unfold missing; fun_prop
  change ∀ᶠ v in 𝓝[Ici 0] (fun _ : Fin n => z), ∀ j,
    v j ∈ U ∧ 0 ≤ v j ∧ missing A (v j) ≤ s
  apply eventually_all.mpr
  intro j
  have t : Tendsto (fun v : Fin n → S → ℝ => v j) (𝓝[Ici 0] (fun _ => z)) (𝓝[Ici 0] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_apply j).continuousWithinAt.tendsto,
      by filter_upwards [self_mem_nhdsWithin] with y hy; exact hy j⟩
  have mt : Tendsto (fun v : Fin n → S → ℝ => missing A (v j)) (𝓝[Ici 0] (fun _ => z))
      (𝓝 (missing A z)) := m.continuousAt.tendsto.comp (t.mono_right nhdsWithin_le_nhds)
  filter_upwards [t.eventually hu,self_mem_nhdsWithin,mt.eventually (gt_mem_nhds sm)] with v a b c
  exact ⟨a,b j,le_of_lt c⟩

end SpatialBarrier.Network

end

/-! ### ChartBridgeSmall (Part15) -/


section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable {U : Set (S → ℝ)} {η : ℝ}

theorem smallTotal (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k)) (compact : IsCompact U)
    (p : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i) (ep : 0 < η) :
    ∃ ε > (0:ℝ), ∀ l, ∀ u ∈ selectionDomain A U ε, (D.raw l u).total < η := by
  obtain ⟨W,w,b⟩ := uniformShare fam D.pick pk D.root compact p
  have wp := zero_lt_one.trans_le w
  let d := (n : ℝ)*W + 1
  have dp : 0 < d := by unfold d; positivity
  let ε := η/d
  have hp : 0 < ε := div_pos ep dp
  refine ⟨ε,hp,?_⟩
  intro l u hu
  have a (j) : (D.raw l u).x j ≤ W * ε := by
    have v := b (e j) (u j) (hu j).1 (l j)
    have z : u j (l j).val.val ≤ ε :=
      (Finset.single_le_sum (fun i _ => (hu j).2.1 i) (l j).val.property).trans (hu j).2.2
    apply (div_le_iff₀ v.1).mpr
    exact z.trans (by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left hp.le v.2.2)
  have q := Finset.sum_le_sum (s := Finset.univ) fun j _ => a j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at q
  exact q.trans_lt ((mul_lt_mul_of_pos_right (show (n:ℝ)*W < d from lt_add_one _) hp).trans_eq
    (mul_div_cancel₀ η dp.ne'))

end SpatialBarrier.Network.Selection

end

/-! ### EntryTangent (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

theorem flowTangent [∀ a, Fintype (ι a)] (h : Jets D l k V x v w)
    (vp : 1 ≤ V) (p : ∀ a i, 0 < (D.raw l x).w a i)
    (off : ∀ j, j ≠ k → v j = 0) (other : ∀ j, j ≠ k → w j = 0) (t α : ℝ) :
    Tangent k ((V+1)*V) (fun r : ℝ => translate t α (D.raw l (x+r • v)))
      (flow D l α x v) := by
  refine ⟨?_,memberDeriv D l k h.inv t α,?_,?_,?_,?_,?_⟩
  · filter_upwards with r
    ext j
    by_cases e₀ : j = k
    · subst j
      simp [stepPoint]
    simp [stepPoint,Pi.single_eq_of_ne e₀,translate,Selection.raw,off j e₀]
  · intro a
    filter_upwards with r
    ext i
    simp only [translate,Selection.raw,flow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      zero_mul,add_zero]
    ring
  · intro a
    filter_upwards [weightArc (α := α) D l k h vp p off other a] with r m
    exact fun i => ⟨(m i).1.le,(m i).2.1.differentiableAt,(m i).2.2.1,(m i).2.2.2.2.1⟩
  · exact fun a i => (along x v (h.yield a i).smooth.diff).deriv
  · exact fun a => along x v (h.patch a).smooth.diff
  · exact (along x v h.cut.diff).div_const α

end SpatialBarrier.Entry

end

/-! ### EntryMember (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

noncomputable def ray (d : S → ℝ) (z x v w : Fin n → S → ℝ) (t : ℝ) : MemberLine where
  center := z k (l k).val.val
  u := x k (l k).val.val
  speed := v k (l k).val.val
  diff := d (l k).val.val
  shift := t
  invProb r := invMember D l k (x+r • v)
  cross r := fderiv ℝ (invMember D l k) (x+r • v) w

structure Speeds (d : S → ℝ) (k : Fin n) (z x v w : Fin n → S → ℝ) (V t : ℝ) : Prop where
  vp : 1 ≤ V
  tp : 0 < t
  rates : ∀ i, 0 < d i ∧ 1 ≤ V*d i ∧ d i ≤ V
  nn : ∀ j i, 0 ≤ z j i
  dev : ∀ j i, |x j i-z j i| ≤ t/(4*V)
  root : ∀ j i, (v j i)^2 ≤ 4*z j i
  matchW : ∀ j i, w j i = d i * v j i
  off : ∀ j, j ≠ k → v j = 0
  other : ∀ j, j ≠ k → w j = 0

theorem rayDeriv {d : S → ℝ} (h : JetBound (invMember D l k) x v w 1 V)
    (p : 1 ≤ invMember D l k x) (u : Speeds d k z x v w V t) (α : ℝ) :
    let A := ray D l k d z x v w t
    A.Admissible V ∧
    (translate t α (D.raw l x)).x k = A.input 0 ∧
    (flow D l α x v).x k = A.x+A.r ∧
    (flow D l α x w).x k = A.diff*A.x+A.z ∧
    HasDerivAt (fun r : ℝ => (flow D l α (x+r • v) w).x k) A.acceleration 0 := by
  intro a
  let i := (l k).val.val
  have ev := along x v h.smooth.diff
  have ds := alongSlope h.smooth.self_of_nhds v w
  have m : a.Admissible V := by
    refine ⟨u.nn k i,u.tp,u.dev k i,u.root k i,?_,?_,?_,ev.differentiableAt,
      ds.differentiableAt,?_,?_,?_⟩
    · exact (abs_of_pos (u.rates i).1).trans_le (u.rates i).2.2
    · simpa only [a,ray,zero_smul,add_zero] using! p
    · simpa only [a,ray,zero_smul,add_zero] using!
        ((le_abs_self (invMember D l k x)).trans (by simpa only [one_mul] using! h.val : |invMember D l k x| ≤ V))
    · simpa only [a,ray,ev.deriv,one_mul] using! h.first
    · simpa only [a,ray,zero_smul,add_zero,one_mul] using! h.second
    · simpa only [a,ray,ds.deriv,one_mul] using! h.mixed
  have eq : (fun r : ℝ => (flow D l α (x+r • v) w).x k) = a.velocity := by
    ext r
    simp only [a,ray,flow,MemberLine.velocity,u.matchW,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have e₀ := congrFun eq 0
  simp only [zero_smul,add_zero] at e₀
  refine ⟨m,?_,?_,e₀.trans (a.derivatives m).2.2,eq.symm ▸ (a.derivatives m).2.1⟩
  · simp [a,ray,MemberLine.input,translate,Selection.raw,div_eq_mul_inv,invMember]
  simp [a,ray,flow,MemberLine.x,MemberLine.r,ev.deriv]

end SpatialBarrier.Entry

end

/-! ### EntryGeometry (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

def CutBudget {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (x v w : X) (α : ℝ) :=
  (0 ≤ f x / α ∧ f x / α ≤ 1) ∧
  |fderiv ℝ f x v / α| ≤ √(f x / α) ∧ |fderiv ℝ f x w / α| ≤ √(f x / α) ∧
  |fderiv ℝ (fderiv ℝ f) x v w / α| ≤ 1

structure Inside [Fintype β] (x : Fin n → S → ℝ) (t α ε : ℝ) : Prop where
  pos : (translate t α (D.raw l x)).Positive
  cover : ∀ a i, (D.raw l x).w a i ≤ (D.T a).w i
  prob : ∀ a, 0 ≤ (D.raw l x).p a
  mass : ∑ a, (D.raw l x).p a = 1
  lower : ∀ j, 1 ≤ invMember D l j x
  small : (translate t α (D.raw l x)).total < ε

variable [Fintype β] [∀ a, Fintype (ι a)] {d : S → ℝ} {ε : ℝ}

theorem rawGeometry (h : Jets D l k V x v w) (u : Speeds d k z x v w V t)
    (a : Inside D l x t α ε) (c : CutBudget (fun y => (D.raw l y).χ) x v w α) :
    Nonempty (Geometry D.T k V 1 (fun r : ℝ => translate t α (D.raw l (x+r • v)))
      (fun r => flow D l α (x+r • v) w) (flow D l α x v)) := by
  obtain ⟨m,b,f,g,j⟩ := rayDeriv D l k h.inv (a.lower k) u α
  refine ⟨⟨ray D l k d z x v w t,fun i j => d (D.donor i j),
    fun i j => z ((D.T i).slot j) (D.donor i j),
    fun i => fderiv ℝ (fderiv ℝ (fun y => (D.raw l y).p i)) x v w,
    fderiv ℝ (fderiv ℝ (fun y => (D.raw l y).χ)) x v w / α,
    m,⟨(u.rates _).1,(u.rates _).2.1⟩,?_,?_,
    flowTangent D l k h u.vp a.pos.wp u.off u.other t α,f,?_,j,
    fun _ _ => u.rates _,fun _ _ => u.nn _ _,fun _ _ => u.root _ _,?_,?_,?_,?_,
    weightArc (α := α) D l k h u.vp a.pos.wp u.off u.other,?_,?_,
    fun i => alongSlope (h.patch i).smooth.self_of_nhds v w,?_,
    (alongSlope h.cut.self_of_nhds v w).div_const α,?_,?_,?_⟩⟩
  · simpa only [zero_smul,add_zero] using! a.pos
  · simpa only [zero_smul,add_zero] using! b
  · simpa only [zero_smul,add_zero] using! g
  · intro i s
    simpa only [zero_smul,add_zero,translate,Selection.raw,ray,add_sub_cancel_right] using!
      u.dev ((D.T i).slot s) (D.donor i s)
  · intro i s ne
    simp [flow,u.off _ ne]
  · intro i
    filter_upwards with r
    exact fun s => u.matchW _ _
  · simpa only [zero_smul,add_zero] using! a.cover
  · simpa only [zero_smul,add_zero] using! a.prob
  · simpa only [zero_smul,add_zero] using! a.mass
  · intro i
    have large : V ≤ (V+1)*V := by nlinarith [u.vp]
    have q := (h.patch i).enlarge large
    simpa only [zero_smul,add_zero,flow,one_mul] using! And.intro q.first (And.intro q.second q.mixed)
  · simpa only [zero_smul,add_zero] using! c.1
  · simpa only [zero_smul,add_zero,one_mul] using! And.intro c.2.1 c.2.2.1
  have r : √((D.raw l x).χ/α) ≤ 1 := sqrt_le_one.mpr c.1.2
  simpa only [zero_smul,add_zero] using!
    And.intro (c.2.1.trans r) (And.intro (c.2.2.1.trans r) c.2.2.2)

end SpatialBarrier.Entry

end

/-! ### ChartBridgeSupportSize (Part16) -/


section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

theorem rawSupport (l : ∀ j, (e j).val) {u : Fin n → S → ℝ}
    (h : u ∈ tsupport (fun v => (D.raw l v).χ)) (j : Fin n) :
    u j ∈ tsupport D.cut := by
  have sub : Function.support (fun v => (D.raw l v).χ) ⊆
      (fun v : Fin n → S → ℝ => v j) ⁻¹' tsupport D.cut := by
    intro v a
    refine subset_tsupport D.cut ?_
    intro m
    exact a (Finset.prod_eq_zero (f := fun i => D.cut (v i)*D.prob i (v i) (l i))
      (Finset.mem_univ j) (mul_eq_zero_of_left m _))
  exact closure_minimal sub ((isClosed_tsupport D.cut).preimage (continuous_apply j)) h

theorem supportSize (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k))
    (M : S → ℝ) {κ η : ℝ} (kp : 0 < κ) (p : 0 < η) :
    ∃ ε > (0:ℝ), ∀ (s : ℝ) (χ : (S → ℝ) → ℝ), s ≤ ε → PhysicalCut A M κ s χ →
      ∀ l, ∀ u : Fin n → S → ℝ, 0 ≤ u → (∀ j, u j ∈ tsupport χ) →
        (D.raw l u).total < η := by
  obtain ⟨ε,ep,t⟩ := D.smallTotal (U := residentBox A M κ) fam pk isCompact_Icc
    (fun _ h => residentBoxPos kp h) p
  refine ⟨ε,ep,?_⟩
  intro s χ small cut l u h v
  apply t
  intro j
  obtain ⟨a,b⟩ := cut.cover _ (v j) (h j)
  exact ⟨a,h j,b.trans small⟩

end SpatialBarrier.Network.Selection

end

/-! ### EntryInside (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

variable [Fintype β] [∀ a, Fintype (ι a)] {ε : ℝ}

def safe (U : Set (S → ℝ)) (α t ε : ℝ) :=
  interior {y | y ∈ interior (region n U) ∧ Inside D l y t α ε}

theorem safeCenter (r : D.Regular U) (su : ∀ y ∈ tsupport D.cut, 0 ≤ y → y ∈ interior U)
    (m : x ∈ region n (tsupport D.cut)) (p : 0 ≤ x) (tp : 0 < t)
    (b : (D.raw l x).total + n*t < ε) (α : ℝ) :
    x ∈ safe D l U α t ε := by
  let R := fun u => translate t α (D.raw l u)
  have hx : x ∈ interior (region n U) := by
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 x, ∀ j, y j ∈ U
    exact eventually_all.mpr fun j => ((continuous_apply j).tendsto x).eventually
      (mem_interior_iff_mem_nhds.mp (su _ (m j) (p j)))
  have h := (show x ∈ region n U from interior_subset hx)
  have sm : SmoothFields R x := translateFields (r.smooth l h) t α
  have xt : ∀ᶠ y in 𝓝 x, ∀ j, 0 < (R y).x j := by
    apply eventually_all.mpr
    intro j
    have a : 0 < (R x).x j := add_pos_of_nonneg_of_pos ((r.closed l h p).xp j) tp
    exact (contDiffAt_pi.mp sm.sel j).continuousAt.eventually (lt_mem_nhds a)
  have bt : ∀ᶠ y in 𝓝 x, ∀ a i, 0 < (R y).b a i := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro i
    have z : 0 < (R x).b a i := add_pos_of_nonneg_of_pos ((r.closed l h p).bp a i) tp
    exact (contDiffAt_pi.mp (sm.donor a) i).continuousAt.eventually (lt_mem_nhds z)
  have c : ContinuousAt (fun y => (R y).total) x :=
    (show Continuous (fun z : Fin n → ℝ => ∑ i, z i) by fun_prop).continuousAt.comp sm.sel.continuousAt
  have a : (R x).total < ε := by
    simpa [R,Profile.total,translate,Finset.sum_add_distrib] using! b
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [xt,bt,c.eventually (gt_mem_nhds a),isOpen_interior.mem_nhds hx] with y v w t₀ m₀
  have u := (show y ∈ region n U from interior_subset m₀)
  exact ⟨m₀,⟨v,w,fun i j => (r.yield i j _ (u _)).1⟩,
    fun i j => (r.yield i j _ (u _)).2,fun i => Finset.prod_nonneg (s := Finset.univ)
      fun j _ => (r.patch _ (u j)).1 (i j),D.patchMass l y (fun j => (r.patch _ (u j)).2.1),
    fun j => (one_le_inv₀ (r.share j _ (u j) (l j)).1).mpr (r.share j _ (u j) _).2,t₀⟩

omit [∀ a, Fintype (ι a)] [Fintype β] in
theorem rawCompact (c : HasCompactSupport D.cut) (t α : ℝ) :
    HasCompactSupport (fun y => (translate t α (D.raw l y)).χ) ∧
    tsupport (fun y => (translate t α (D.raw l y)).χ) ⊆ region n (tsupport D.cut) := by
  have s : tsupport (fun y => (translate t α (D.raw l y)).χ) ⊆ region n (tsupport D.cut) := by
    intro x h
    apply D.rawSupport l
    apply closure_mono _ h
    intro y e₀ eq
    apply e₀
    change (D.raw l y).χ/α = 0
    change (D.raw l y).χ = 0 at eq
    rw [eq,zero_div]
  exact ⟨(compactRegion n c).of_isClosed_subset (isClosed_tsupport _) s,s⟩

end SpatialBarrier.Entry

end

/-! ### EntryThicken (Part17) -/


section

open Set Metric Filter Topology Real
open SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {Y S : Type*} [Fintype Y] [Fintype S]
    {K U : Set (Y → S → ℝ)}

theorem stripSafe (k : IsCompact K) (u : IsOpen U) (h : ∀ x ∈ K, 0 ≤ x → x ∈ U) :
    ∃ t > (0:ℝ), ∀ x ∈ K, strip t x → x ∈ U := by
  let V := (Ici (0 : Y → S → ℝ))ᶜ
  have s : K ∩ Uᶜ ⊆ V := fun _ a b => a.2 (h _ a.1 b)
  obtain ⟨δ,p,b⟩ := (k.inter_right u.isClosed_compl).exists_thickening_subset_open
    isClosed_Ici.isOpen_compl s
  refine ⟨δ/2,half_pos p,?_⟩
  intro x e l
  by_contra no
  let y := fun i j => max (x i j) 0
  have n : 0 ≤ y := fun _ _ => le_max_right _ _
  have w : ‖y-x‖ ≤ δ/2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos p).le).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (half_pos p).le).mpr fun j => ?_
    rw [Real.norm_eq_abs,abs_le]
    change -(δ/2) ≤ max (x i j) 0 - x i j ∧ max (x i j) 0 - x i j ≤ δ/2
    exact ⟨(neg_nonpos.mpr (half_pos p).le).trans (sub_nonneg.mpr (le_max_left _ _)),
      sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left (half_pos p).le) (by linarith [l i j]))⟩
  exact b (mem_thickening_iff.mpr ⟨x,⟨e,no⟩,by rw [dist_eq_norm];exact w.trans_lt (half_lt_self p)⟩) n

theorem stripBuffer (k : IsCompact K) (u : IsOpen U) (h : ∀ x ∈ K, 0 ≤ x → x ∈ U) :
    ∃ t b : ℝ, 0 < t ∧ 0 < b ∧ ∀ x ∈ K, strip t x → ∀ y, ‖y-x‖ < b → y ∈ U := by
  obtain ⟨a,p,s⟩ := stripSafe k u h
  let d : Y → S → ℝ := fun _ _ => -(a/2)
  have j : K ∩ Ici d ⊆ U := fun x m => s x m.1 fun i l =>
    (neg_lt_neg (half_lt_self p)).trans_le (m.2 i l)
  obtain ⟨b,q,r⟩ := (k.inter_right isClosed_Ici).exists_thickening_subset_open u j
  refine ⟨a/2,b,half_pos p,q,?_⟩
  intro x e z y w
  exact r (mem_thickening_iff.mpr ⟨x,⟨e,fun i l => (z i l).le⟩,by rwa [dist_eq_norm]⟩)

end SpatialBarrier.Entry

end

/-! ### EntryNear (Part17) -/


section

open Real Filter Topology Set Metric SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {S Y : Type*} [Fintype S] [Fintype Y]
    {U K : Set (Y → S → ℝ)} {z v w : Y → S → ℝ} {a t b : ℝ}

theorem coordDiff (h : ‖v-w‖ ≤ a) (i : Y) (j : S) : |v i j-w i j| ≤ a :=
  (Real.norm_eq_abs _).symm.trans_le
    (((norm_le_pi_norm ((v-w) i) j).trans (norm_le_pi_norm (v-w) i)).trans h)

theorem nearRectangle (k : IsCompact K) (u : IsOpen U) (h : ∀ x ∈ K, 0 ≤ x → x ∈ U)
    (ap : 0 < a) :
    ∃ r t : ℝ, 0 < r ∧ 0 < t ∧ r ≤ t/8 ∧
    (∀ x ∈ K, strip t x → x ∈ U) ∧
    ∀ z : Y → S → ℝ, (∀ i j, 0 < z i j) → ∀ v w : Y → S → ℝ,
    ∃ ρ > (0:ℝ), ∀ y : Y → S → ℝ, ‖y‖ ≤ r →
      let L := fun i j : ℝ => z-y+i • v+j • w
      (∃ i ∈ Icc 0 ρ, ∃ j ∈ Icc 0 ρ, L i j ∈ K) →
      ∀ i ∈ Icc 0 ρ, ∀ j ∈ Icc 0 ρ, L i j ∈ U ∧ ‖L i j-z‖ ≤ a := by
  obtain ⟨t,b,tp,bp,g⟩ := stripBuffer k u h
  let r := min (t/8) (min (a/2) (b/8))
  have rp : 0 < r := by unfold r; positivity
  have rt : r ≤ t/8 := min_le_left _ _
  have ra : r ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have rb : r ≤ b/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,t,rp,tp,rt,fun x m s => g x m s x (by simpa using! bp),?_⟩
  intro z zp v w
  let Δ := fun p : ℝ × ℝ => p.1 • v + p.2 • w
  have c : Continuous Δ := by unfold Δ; fun_prop
  obtain ⟨δ,dp,m⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := (0,0))) r rp
  refine ⟨δ/2,half_pos dp,?_⟩
  intro y hy L hits
  have bound (i) (hi : i ∈ Icc 0 (δ/2)) (j) (hj : j ∈ Icc 0 (δ/2)) :
      ‖L i j-z‖ ≤ 2*r := by
    have q : dist (i,j) ((0,0) : ℝ × ℝ) < δ := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,abs_of_nonneg hi.1,
        abs_of_nonneg hj.1,max_lt_iff]
      exact ⟨hi.2.trans_lt (half_lt_self dp),hj.2.trans_lt (half_lt_self dp)⟩
    have sub : ‖Δ (i,j)‖ ≤ r := by simpa [Δ] using! (m q).le
    have e : L i j-z = Δ (i,j) - y := by simp only [L,Δ]; abel
    rw [e,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add sub hy)
  obtain ⟨i,hi,j,hj,k₀⟩ := hits
  have t₀ : strip t (L i j) := by
    intro l s
    have v₀ := (abs_le.mp (coordDiff (bound i hi j hj) l s)).1
    linarith only [v₀,rt,tp,zp l s]
  intro p hp q hq
  refine ⟨g _ k₀ t₀ _ ?_,(bound p hp q hq).trans (by linarith only [ra])⟩
  have d := norm_sub_le (L p q-z) (L i j-z)
  rw [sub_sub_sub_cancel_right] at d
  linarith only [d,bound p hp q hq,bound i hi j hj,rb,bp]

end SpatialBarrier.Entry

end

/-! ### EntrySlot (Part17) -/


section

open Real Set
namespace SpatialBarrier.Entry

variable {S : Type*} [Fintype S] {n : ℕ} {d : S → ℝ} {V t : ℝ}
  {z x v w : Fin n → S → ℝ}

theorem slotSpeeds (k : Fin n) (u : S → ℝ) (zp : ∀ i j, 0 < z i j)
    (root : ∀ j, |u j| ≤ √(z k j)) (vp : 1 ≤ V) (tp : 0 < t)
    (rates : ∀ i, 0 < d i ∧ 1 ≤ V*d i ∧ d i ≤ V) (near : ‖x-z‖ ≤ t/(4*V)) :
    Speeds d k z x (Pi.single k u) (Pi.single k fun i => d i*u i) V t := by
  refine ⟨vp,tp,rates,fun i j => (zp i j).le,coordDiff near,?_,?_,?_,?_⟩
  · intro i j
    by_cases e : i = k
    · subst i
      have y := pow_le_pow_left₀ (abs_nonneg _) (root j) 2
      rw [sq_abs,sq_sqrt (zp k j).le] at y
      simp only [Pi.single_eq_same]
      linarith [zp k j]
    simp only [Pi.single_eq_of_ne e,Pi.zero_apply]
    nlinarith [zp i j]
  · intro i j
    by_cases e : i = k
    · subst i
      simp
    simp [Pi.single_eq_of_ne e]
  · exact fun _ e => Pi.single_eq_of_ne e _
  · exact fun _ e => Pi.single_eq_of_ne e _

omit [Fintype S] in
theorem slotPoint (z y : Fin n → S → ℝ) (k : Fin n) (v w : S → ℝ) (i j : ℝ) :
    Function.update z k (z k+i • v+j • w)-y =
      z-y+i • (Pi.single k v : Fin n → S → ℝ)+j • (Pi.single k w : Fin n → S → ℝ) := by
  ext l s
  by_cases e : l = k
  · subst l
    simp
    ring
  simp [Function.update_of_ne e,Pi.single_eq_of_ne e]

def Radius (K : Set (Fin n → S → ℝ)) (d : S → ℝ) (R : ℝ) :=
  ∀ k : Fin n, ∀ z x v w, ∀ V t, Speeds d k z x v w V t → x ∈ K →
    ‖x-z‖ ≤ 1 → ‖v‖ ≤ R ∧ ‖w‖ ≤ R

theorem speedRadius (K : Set (Fin n → S → ℝ)) (d : S → ℝ) (c : IsCompact K) :
    ∃ R : ℝ, Radius K d R := by
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn (f := id) continuousOn_id
  let H := √(4*(|B|+1))
  have hp : 0 ≤ H := by unfold H; positivity
  refine ⟨max H (‖d‖*H),?_⟩
  intro k z x v w V t u hx m
  have a : ‖z‖ ≤ |B|+1 := by
    have q := norm_sub_le x (x-z)
    rw [sub_sub_cancel] at q
    exact q.trans (add_le_add ((b x hx).trans (le_abs_self _)) m)
  have g (i j) : |v i j| ≤ H := by
    have r : z i j ≤ |B|+1 := by
      have s := (norm_le_pi_norm (z i) j).trans ((norm_le_pi_norm z i).trans a)
      rw [norm_eq_abs] at s
      exact (le_abs_self _).trans s
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt ((u.root i j).trans (mul_le_mul_of_nonneg_left r (by norm_num)))
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    exact (pi_norm_le_iff_of_nonneg hp).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hp).mpr fun j => by rw [norm_eq_abs]; exact g i j
  refine le_trans ?_ (le_max_right _ _)
  have r := mul_nonneg (norm_nonneg d) hp
  refine (pi_norm_le_iff_of_nonneg r).mpr fun i => (pi_norm_le_iff_of_nonneg r).mpr fun j => ?_
  rw [norm_eq_abs,u.matchW,abs_mul]
  exact mul_le_mul (by simpa only [norm_eq_abs] using! norm_le_pi_norm d j)
    (g i j) (abs_nonneg _) (norm_nonneg _)

end SpatialBarrier.Entry

end

/-! ### EntryRectangle (Part17) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

variable [Fintype β] [∀ a, Fintype (ι a)] {d : S → ℝ} {ε : ℝ}

theorem rawRectangle (x v w z : Fin n → S → ℝ) (r q : ℝ)
    (h : Jets D l k V (x+r • v+q • w) v w)
    (b : Jets D l k V (x+r • v+q • w) w v)
    (u : Speeds d k z (x+r • v+q • w) v w V t)
    (a : Inside D l (x+r • v+q • w) t α ε)
    (c : CutBudget (fun y => (D.raw l y).χ) (x+r • v+q • w) v w α) :
    AtRectangle D.T k V 1 ε
      (fun i j : ℝ => translate t α (D.raw l (x+i • v+j • w)))
      (fun i j => flow D l α (x+i • v+j • w) w) r q := by
  have e₁ (s : ℝ) : x+(r+s) • v+q • w = x+r • v+q • w+s • v := by rw [add_smul]; abel
  have e₂ (s : ℝ) : x+r • v+(q+s) • w = x+r • v+q • w+s • w := by rw [add_smul]; abel
  refine ⟨a.small,?_,flow D l α (x+r • v+q • w) v,?_⟩
  · simp only [e₂]
    exact flowTangent D l k b u.vp a.pos.wp u.other u.off t α
  simp only [e₁]
  exact rawGeometry D l k h u a c

end SpatialBarrier.Entry

end

/-! ### EntryChartAt (Part17) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

variable [Fintype β] [∀ a, Fintype (ι a)] {d : S → ℝ} {R : ℝ}

theorem chartAtShift (reg : D.Regular U) (c : HasCompactSupport D.cut)
    (su : ∀ y ∈ tsupport D.cut, 0 ≤ y → y ∈ interior U)
    (vp : 1 ≤ V) (tp : 0 < t) (ap : 1 ≤ α)
    (rates : ∀ i, 0 < d i ∧ 1 ≤ V*d i ∧ d i ≤ V)
    (rad : Radius (region n U) d R)
    (jets : ∀ k, ∀ x ∈ interior (region n U), ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R →
      Jets D l k V x v w)
    (cut : ∀ x ∈ interior (region n U), ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R →
      CutBudget (fun y => (D.raw l y).χ) x v w α)
    (e₀ : Fin n → ℝ) (η ε : ℝ) (sub : ε ≤ η) (le : ∀ j, ε ≤ e₀ j)
    (b : ∀ x ∈ region n (tsupport D.cut), 0 ≤ x → (D.raw l x).total + n*t < ε) :
    ChartReady D.T d id V 1 e₀ η (fun x => translate t α (D.raw l x)) := by
  have a : 0 < V := zero_lt_one.trans_le vp
  have y : 0 < min (1:ℝ) (t/(4*V)) := by positivity
  have p : ∀ x ∈ region n (tsupport D.cut), 0 ≤ x → x ∈ safe D l U α t ε :=
    fun _ h z => safeCenter D l reg su h z tp (b _ h z) α
  obtain ⟨r,u,rp,up,ub,st,rect⟩ := nearRectangle (compactRegion n c) isOpen_interior p y
  obtain ⟨compact,supp⟩ := rawCompact D l c t α
  refine ⟨r,u,rp,up,ub,compact,?_,?_,?_⟩
  · intro x hx h
    have m : x ∈ {y | y ∈ interior (region n U) ∧ Inside D l y t α ε} :=
      interior_subset (st x (supp hx) h)
    exact ⟨translateFields (reg.smooth l (interior_subset m.1)) t α,m.2.pos,m.2.cover,
      m.2.prob,m.2.mass,m.2.small.trans_le sub⟩
  · intro x hx
    by_cases h : x ∈ tsupport (fun y => (D.raw l y).χ)
    · have r₀ := fun j => interior_subset (su _ (D.rawSupport l h j) (fun i => (hx j i).le))
      change |(D.raw l x).χ/α| ≤ 1
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le ap),div_le_one (zero_lt_one.trans_le ap)]
      exact (reg.bound l r₀).trans ap
    have q : (D.raw l x).χ = 0 := Classical.byContradiction fun t₀ => h (subset_tsupport _ t₀)
    simp [translate,q]
  intro z zp i v root
  let v₀ : Fin n → S → ℝ := Pi.single i v
  let w₀ : Fin n → S → ℝ := Pi.single i (fun j => d j * v j)
  obtain ⟨ρ,hρ,box⟩ := rect z zp v₀ w₀
  refine ⟨ρ,hρ,?_⟩
  intro y hy
  simp only [slotPoint,id_eq]
  let L := fun a b : ℝ => z-y+a • v₀+b • w₀
  by_cases hit : ∃ a ∈ Icc 0 ρ, ∃ b ∈ Icc 0 ρ, L a b ∈ region n (tsupport D.cut)
  · right
    refine ⟨fun a b => flow D l α (L a b) w₀,?_⟩
    intro s hs q hq
    obtain ⟨ins,small⟩ := box y hy hit s hs q hq
    have core : L s q ∈ {y | y ∈ interior (region n U) ∧ Inside D l y t α ε} := interior_subset ins
    have speed : Speeds d i z (L s q) v₀ w₀ V t :=
      slotSpeeds i v zp root vp tp rates (small.trans (min_le_right _ _))
    obtain ⟨v₁,w₁⟩ := rad _ _ _ _ _ _ _ speed (interior_subset core.1) (small.trans (min_le_left _ _))
    exact rawRectangle D l i (z-y) v₀ w₀ z s q (jets _ _ core.1 _ _ v₁ w₁)
      (jets _ _ core.1 _ _ w₁ v₁) speed
      {core.2 with small := core.2.small.trans_le (le i)} (cut _ core.1 _ _ v₁ w₁)
  left
  intro a ha b hb
  by_contra ne
  exact hit ⟨a,ha,b,hb,supp (subset_tsupport _ ne)⟩

end SpatialBarrier.Entry

end

/-! ### EntryInteriorScale (Part17) -/


section

open Real Filter Topology Set SpatialBarrier.Correction
open scoped ContDiff
namespace SpatialBarrier.Entry

variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [Fintype J] {U : Set X} {f ψ : J → X → ℝ}

theorem interiorScale (k : IsCompact U) (a : ∀ j x, x ∈ U → ContDiffAt ℝ ∞ (f j) x)
    (b : ∀ j x, x ∈ U → ContDiffAt ℝ ∞ (ψ j) x) (eq : ∀ j x, x ∈ U → f j x = (ψ j x)^2)
    (R : ℝ) :
    ∃ α ≥ (1:ℝ), ∀ j, ∀ x ∈ interior U, ∀ v w : X, ‖v‖ ≤ R → ‖w‖ ≤ R →
      CutBudget (f j) x v w α := by
  obtain ⟨M,_,m⟩ := interiorFamily k f a R
  obtain ⟨B,_,d⟩ := interiorFamily k ψ b R
  let α : ℝ := max 1 (max M (4*B^2))
  have u : 1 ≤ α := le_max_left _ _
  have p := zero_lt_one.trans_le u
  have z : M ≤ α := le_trans (le_max_left _ (4*B^2)) (le_max_right _ _)
  have t : 4*B^2 ≤ α := le_trans (le_max_right M _) (le_max_right _ _)
  refine ⟨α,u,?_⟩
  intro j x hx v w hv hw
  have e : f j =ᶠ[𝓝 x] fun y => ψ j y*ψ j y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact (eq j y hy).trans (sq _)
  have g := (m x hx v w hv hw j).enlarge z
  have c := b j x (interior_subset hx)
  have nn : 0 ≤ f j x := by rw [eq j x (interior_subset hx)]; exact sq_nonneg _
  have dir (l : X) (hl : ‖l‖ ≤ R) : |fderiv ℝ (f j) x l / α| ≤ √(f j x / α) := by
    have h : |fderiv ℝ (ψ j) x l| ≤ B := by simpa only [one_mul] using! (d x hx l l hl hl j).first
    have r := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at r
    have y : (fderiv ℝ (f j) x l)^2 = f j x * (4*(fderiv ℝ (ψ j) x l)^2) := by
      rw [e.fderiv_eq,e.eq_of_nhds,productSlope c c]
      ring
    rw [← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    rw [div_pow,y,sq α,← div_div,div_le_div_iff_of_pos_right p,div_le_iff₀ p]
    exact mul_le_mul_of_nonneg_left (by linarith only [r,t]) nn
  refine ⟨⟨div_nonneg nn p.le,(div_le_one p).mpr ?_⟩,dir v hv,dir w hw,?_⟩
  · exact (le_abs_self _).trans (by simpa only [one_mul] using! g.val)
  rw [abs_div,abs_of_pos p,div_le_one p]
  simpa only [one_mul] using! g.mixed

end SpatialBarrier.Entry

end

/-! ### EntryScaleRaw (Part17) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

open SpatialBarrier.Correction

variable (l : ∀ j, (e j).val) (k : Fin n) {t α : ℝ}
    {x v w z : Fin n → S → ℝ}

variable [Fintype β]

theorem scaleRaw (r : D.Regular U) (c : IsCompact U)
    (sq : ∃ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ x, D.cut x = (ψ x)^2) (R : ℝ) :
    ∃ α ≥ (1:ℝ), ∀ j, ∀ x ∈ interior (region n U), ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R →
      CutBudget (fun y => (D.raw j y).χ) x v w α := by
  obtain ⟨ψ,sm,eq⟩ := sq
  let F := fun (l : ∀ i, (e i).val) (x : Fin n → S → ℝ) =>
    ∏ j, ψ (x j)*√(D.prob j (x j) (l j))
  refine interiorScale (ψ := F) (compactRegion n c) (fun j _ h => cutDiff D j r h) ?_ ?_ R
  · intro j x hx
    refine contDiffAt_prod (t := Finset.univ) (f := fun i (y : Fin n → S → ℝ) =>
      ψ (y i)*√(D.prob i (y i) (j i))) fun i _ => ?_
    have cj : ContDiffAt ℝ ∞ (fun y : Fin n → S → ℝ => y i) x := by fun_prop
    exact (sm.contDiffAt.comp x cj).mul ((shareDiff D j i r hx).sqrt (r.share i _ (hx i) _).1.ne')
  intro j x hx
  change (∏ i, D.cut (x i)*D.prob i (x i) (j i)) = (F j x)^2
  unfold F
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow,Real.sq_sqrt (r.share i _ (hx i) _).1.le,eq]

end SpatialBarrier.Entry

end

