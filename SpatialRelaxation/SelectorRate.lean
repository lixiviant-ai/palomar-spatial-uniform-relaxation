module

public import SpatialRelaxation.SelectorOrbit

/- Adapted from Spatial.Parts 12–16 of spatial-global-attractor (Apache-2.0).
The upper face of the resident box only has to clear the actual mean
ceiling in the tube. No compactness of the stoichiometric class is used. -/
@[expose] public section

/-! ### EntryComponents (Part12) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tripleLinear (A : ChartTriple n ι →L[ℝ] ℝ) (x : Fin n → ℝ) (b w : ι → ℝ) :
    A (x,b,w) = (∑ k, A (Pi.single k 1,0,0) * x k) +
      ((∑ i, A (0,Pi.single i 1,0) * b i) + A (0,0,w)) := by
  have e : (x,b,w) = (∑ k, x k • ((Pi.single k 1,0,0) : ChartTriple n ι)) +
      ((∑ i, b i • ((0,Pi.single i 1,0) : ChartTriple n ι)) + (0,0,w)) := by
    ext j <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [e,map_add,map_add,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

variable (S : ScaleData n ι) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem chartAxes (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (h : ScaleData.interiorChart (S.x,S.b,S.w)) (x : Fin n → ℝ) (b w : ι → ℝ) :
    let t := ∑ i, S.x i
    fderiv ℝ (S.chartValue G I) (S.x,S.b,S.w) (x,b,w) =
      (∑ k, deriv (S.selectedStep G I t k) 0 * x k) +
      ((∑ i, deriv (S.donorStep G I t i) 0 * b i) + S.freeDrift G I t S.x S.b S.w w) := by
  intro t
  let X : ChartTriple n ι := (S.x,S.b,S.w)
  let A := fderiv ℝ (S.chartValue G I) X
  have a := (S.chartContDiff g I h).differentiableAt one_ne_zero
  have sel (k : Fin n) : A (Pi.single k 1,0,0) = deriv (S.selectedStep G I t k) 0 := by
    refine ((along X (Pi.single k 1,0,0) a).deriv).symm.trans ?_
    apply congrArg (fun f : ℝ → ℝ => deriv f 0)
    ext r
    change S.freeValue G I (∑ i, (S.x+r • (Pi.single k 1 : Fin n → ℝ)) i)
      (S.x+r • (Pi.single k 1 : Fin n → ℝ)) (S.b+r • (0 : ι → ℝ)) (S.w+r • (0 : ι → ℝ)) = _
    have eq : (∑ i, (S.x+r • (Pi.single k 1 : Fin n → ℝ)) i) = t+r := by
      simp [t,Finset.sum_add_distrib,Pi.single_apply,mul_ite]
    rw [eq,smul_zero,add_zero,add_zero]
    rfl
  have don (i : ι) : A (0,Pi.single i 1,0) = deriv (S.donorStep G I t i) 0 := by
    refine ((along X (0,Pi.single i 1,0) a).deriv).symm.trans ?_
    apply congrArg (fun f : ℝ → ℝ => deriv f 0)
    ext r
    change S.chartValue G I (S.x+r • (0 : Fin n → ℝ),S.b+r • (Pi.single i 1 : ι → ℝ),S.w+r • (0 : ι → ℝ)) = _
    rw [smul_zero,smul_zero,add_zero,add_zero]
    rfl
  have wt : A (0,0,w) = S.freeDrift G I t S.x S.b S.w w := by
    refine ((along X (0,0,w) a).deriv).symm.trans ?_
    unfold ScaleData.freeDrift
    apply congrArg (fun f : ℝ → ℝ => deriv f 0)
    ext r
    change S.chartValue G I (S.x+r • (0 : Fin n → ℝ),S.b+r • (0 : ι → ℝ),S.w+r • w) = _
    rw [smul_zero,smul_zero,add_zero,add_zero]
    rfl
  refine (tripleLinear A x b w).trans ?_
  simp only [sel,don,wt]

end SpatialBarrier.Entry

end


/-! ### ChoiceSlice (Part12) -/


section

open Real Set Filter Topology
namespace SpatialBarrier.Frame.Profile
open ScaleData

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

noncomputable def reset (P : Profile n ι) (k : Fin n) (y : ℝ) : Profile n ι :=
  {P with x := Function.update P.x k y}

noncomputable def slice (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (P : Profile n ι) (k : Fin n) (y : ℝ) := (P.reset k y).mean S G I

noncomputable def slotTime (P : Profile n ι) (k : Fin n) (y : ℝ) := (P.reset k 0).total+y

omit [Fintype J] [∀ i, Fintype (ι i)] in
theorem resetStep (P : Profile n ι) (k : Fin n) (y : ℝ) :
    stepPoint (P.reset k 0).x k y = (P.reset k y).x := by
  ext i
  by_cases h : i = k
  · rw [h,stepDiag]
    simp [reset]
  simp [stepPoint,reset,h]

omit [Fintype J] [∀ i, Fintype (ι i)] in
theorem resetTime (P : Profile n ι) (k : Fin n) (y : ℝ) :
    (P.reset k y).total = P.slotTime k y := by
  unfold slotTime total
  rw [← resetStep]
  simp [stepPoint,Finset.sum_add_distrib,Pi.single_apply]

theorem sliceLine (P : Profile n ι) (k : Fin n) (p : P.Positive)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) :
    P.slice S G I k = mixLine (P.atPoint S p) G I (P.reset k 0).x P.b k P.p := by
  funext y
  unfold slice mean amount mixLine
  rw [resetStep,resetTime]
  rfl

variable [∀ i, DecidableEq (ι i)]

theorem choiceSlice (I : Finset (Fin n)) (v : ValidPrice G L D H M) (hp : 0 ≤ H)
    (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ∀ (P : Profile n ι) (k : Fin n) (a d : ℝ) (p : P.Positive),
      (∀ i j, P.w i j ≤ (S i).w j) → (∀ i, 0 ≤ P.p i) → (∑ i, P.p i) = 1 →
      0 < a → P.slotTime k d < ε →
      LineData (P.slice S G I k) (P.slotTime k) (ScaleData.mixCost (P.atPoint S p) D P.p) a d := by
  have e := eventually_all.mpr fun i => eventuallyThreshold (S i) v I
  obtain ⟨ε,ep,z⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  refine ⟨ε,ep,?_⟩
  intro P k a d p w wp wm ap sm
  rw [sliceLine S P k p]
  intro x hx
  have f : Continuous (P.slotTime k) := by unfold slotTime; fun_prop
  have lt : P.slotTime k x < ε := lt_of_le_of_lt (add_le_add le_rfl hx.2) sm
  filter_upwards [lt_mem_nhds (ap.trans_le hx.1),
    f.continuousAt.eventually (gt_mem_nhds lt)] with y yp l
  have q : stepPoint (P.reset k 0).x k y ∈ positiveCone (Fin n) := by
    rw [resetStep]
    intro i
    by_cases b : i = k
    · simpa [reset,b] using! yp
    simpa [reset,b] using! p.xp i
  have mass : ∑ j, stepPoint (P.reset k 0).x k y j = P.slotTime k y := by
    rw [resetStep]
    exact P.resetTime k y
  have eq : stepPoint (P.reset k 0).x k y k = y := by rw [resetStep]; simp [reset]
  have le : y ≤ P.slotTime k y := eq.symm.le.trans
    ((Finset.single_le_sum (fun j _ => (q j).le) (Finset.mem_univ k)).trans_eq mass)
  have cov := P.cover S p w
  have j (i) := (cov i).threshold v.lp v.dp hp
    (z (show P.slotTime k y ∈ Ioo 0 ε from ⟨yp.trans_le le,l⟩) i)
  have i : Nonempty J := by
    by_contra! empty
    simp at wm
  obtain ⟨i⟩ := i
  refine ⟨yp,le,(j i).scale.2.2.1,?_⟩
  have u := fun i j => (p.bp i j).le
  rw [mixTranslate _ I _ _ _ _ y q u]
  have g (i) := (j i).good v (by rw [(cov i).short]; exact kp i)
    _ q mass (P.b i) (u i) k
  have b := goodMean wp wm g
  rw [eq] at b
  exact b

end SpatialBarrier.Frame.Profile

end


/-! ### EntryMarginal (Part12) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}

structure Active (D : ∀ i, ScaleData n (ι i)) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (P : Profile n ι) : Prop where
  pos : P.Positive
  tp : 0 < P.total
  small : 2*P.total < 1
  late : 1 < -log P.total
  value : 0 < P.mean D G I

namespace Active

variable (h : Active D G I P)

noncomputable def sel (h : Active D G I P) (i : J) (k : Fin n) :=
  deriv ((P.atPoint D h.pos i).selectedStep G I P.total k) 0

noncomputable def don (h : Active D G I P) (i : J) (j : ι i) :=
  deriv ((P.atPoint D h.pos i).donorStep G I P.total j) 0

include h

omit [∀ i, DecidableEq (ι i)] in
theorem insideChart (i : J) : ScaleData.interiorChart (P.x,P.b i,P.w i) :=
  ⟨h.pos.xp,h.pos.bp i,h.pos.wp i,h.tp,h.small,h.late⟩

theorem parts (g : ValidPrice G L D₀ H M) (i : J)
    (x : Fin n → ℝ) (b w : ι i → ℝ) :
    fderiv ℝ ((D i).chartValue G I) (P.x,P.b i,P.w i) (x,b,w) =
      (∑ k, h.sel i k * x k) + ((∑ j, h.don i j * b j) +
        (D i).freeDrift G I P.total P.x (P.b i) (P.w i) w) :=
  chartAxes (P.atPoint D h.pos i) g I (h.insideChart i) x b w

theorem selected (g : ValidPrice G L D₀ H M) (i : J) (k : Fin n) :
    HasDerivAt (fun y => (P.reset k y).amount D G I i) (h.sel i k) (P.x k) := by
  let f := (D i).chartValue G I
  let x : ChartTriple n (ι i) := (P.x,P.b i,P.w i)
  let v : ChartTriple n (ι i) := (Pi.single k 1,0,0)
  have e : (fun y => (P.reset k y).amount D G I i) =
      fun y => f (x+(y-P.x k) • v) := by
    have u (y : ℝ) : (P.reset k y).x = P.x + (y-P.x k) • (Pi.single k 1 : Fin n → ℝ) := by
      ext j
      by_cases j₀ : j = k
      · subst j
        simp [reset]
      simp [reset,j₀]
    ext y
    change (D i).chartValue G I ((P.reset k y).x,P.b i,P.w i) = f
      (P.x+(y-P.x k) • (Pi.single k 1 : Fin n → ℝ),P.b i+(y-P.x k) • (0 : ι i → ℝ),
        P.w i+(y-P.x k) • (0 : ι i → ℝ))
    rw [u,smul_zero,add_zero,add_zero]
  have a : DifferentiableAt ℝ f x :=
    ((D i).chartContDiff g I (h.insideChart i)).differentiableAt one_ne_zero
  have b : fderiv ℝ f x v = h.sel i k := by
    have z : (D i).freeDrift G I P.total P.x (P.b i) (P.w i) 0 = 0 := by
      simp [ScaleData.freeDrift]
    simpa [v,f,x,Pi.single_apply,mul_ite,z] using!
      (h.parts g i (Pi.single k 1) 0 0)
  rw [e,← b]
  have m : HasDerivAt (fun y : ℝ => y-P.x k) 1 (P.x k) :=
    (hasDerivAt_id' _).sub_const _
  have r := (along x v a)
  have t : HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f x v) (P.x k - P.x k) := by
    rw [sub_self]
    exact r
  let d := fun y => y-P.x k
  change HasDerivAt _ _ (d (P.x k)) at t
  simpa only [d,Function.comp_def,mul_one] using! (t.comp (P.x k) m)

theorem sliceRate (g : ValidPrice G L D₀ H M) (dp : 0 < δ) (k : Fin n) :
    -deriv (outer δ ∘ P.slice D G I k) (P.x k) =
      outerWeight δ (P.mean D G I) * ∑ i, P.p i * h.sel i k := by
  have y : HasDerivAt (P.slice D G I k) (∑ i, P.p i * h.sel i k) (P.x k) := by
    change HasDerivAt (fun y => ∑ i, P.p i * (P.reset k y).amount D G I i) _ _
    exact HasDerivAt.fun_sum fun i _ => (h.selected g i k).const_mul _
  have e : P.slice D G I k (P.x k) = P.mean D G I := by simp [Profile.slice,Profile.reset]
  have u : HasDerivAt (outer δ) (-outerWeight δ (P.mean D G I))
      (P.slice D G I k (P.x k)) := by rw [e]; exact outerDerivative dp h.value
  rw [(u.comp (P.x k) y).deriv,neg_mul,neg_neg]

end Active
end SpatialBarrier.Entry

end


/-! ### EntryDonorOwn (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ScaleData n ι) {G : (Fin n → ℝ) → ℝ} {L D H M t : ℝ}

noncomputable def donorSize (i : ι) := 4*S.B i + 2*(S.K i+S.P i)

noncomputable def donorFactor (L : ℝ) (i : ι) :=
  S.w i * (2*donorSize S i*(L+7))

omit [Fintype ι] [DecidableEq ι] in
theorem donorSizePos (i : ι) : 0 < donorSize S i := by
  unfold donorSize
  linarith [S.kp i,S.big i,S.pp i]

theorem donorOwn (g : ValidPrice G L D H M) (I : Finset (Fin n)) (tp : 0 < t)
    (tu : t ≤ 1) (late : 1 ≤ -log t) (short : ∑ j, S.w j*(S.K j*(2*t)) ≤ 1)
    (i : ι) (bp : 0 < S.b i) :
    0 ≤ deriv (S.donorStep G I t i) 0 ∧
      deriv (S.donorStep G I t i) 0 * S.b i ≤ donorFactor S L i * (t*(-log t)) := by
  have ap := donorSizePos S i
  have lp := g.lp
  have wp := S.wp i
  have l : 0 ≤ -log t := zero_le_one.trans late
  have e := S.donorDemand tp i I bp g.support g.smooth g.ray
    (fun z => (abs_of_nonneg (g.bound z).1).trans_le (g.bound z).2)
  rw [e.deriv]
  unfold donorFactor
  by_cases h : S.B i*(2*t)^2 ≤ S.b i
  · rw [S.demandZero tp i I G h,mul_zero,zero_mul]
    exact ⟨le_rfl,by positivity⟩
  have m : S.b i ≤ donorSize S i*t^2 := by
    have r : 4*S.B i ≤ donorSize S i := by unfold donorSize; linarith [S.kp i,S.pp i]
    exact (lt_of_not_ge h).le.trans (by
      rw [show S.B i*(2*t)^2 = 4*S.B i*t^2 by ring]
      exact mul_le_mul_of_nonneg_right r (sq_nonneg _))
  have c : 2*(S.K i+S.P i) ≤ donorSize S i := by
    unfold donorSize
    linarith [S.kp i,S.big i]
  obtain ⟨a,b,_⟩ := S.demandBounds (c := 0) I i tp tu late bp lp ap m c (by simp) short
    g.smooth g.ray g.support S.x S.pos le_rfl (fun _ _ => rfl) (Or.inl rfl)
  have r : √(S.b i) ≤ √(donorSize S i) := sqrt_le_sqrt (m.trans
    (mul_le_of_le_one_right ap.le (by nlinarith)))
  refine ⟨mul_nonneg wp a,?_⟩
  calc
    _ = S.w i * (√(S.b i) * (√(S.b i) * S.demand G I i t (S.b i))) := by
      rw [← mul_assoc (√(S.b i)),mul_self_sqrt bp.le]
      ring
    _ ≤ S.w i * (√(donorSize S i) * (2*√(donorSize S i)*(L+7)*t*(-log t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul r b (by positivity) (by positivity)) wp
    _ = _ := by
      rw [show 2*donorSize S i*(L+7) =
        2*(√(donorSize S i))^2*(L+7) by rw [sq_sqrt ap.le]]
      ring

end SpatialBarrier.Entry

end


/-! ### EntryOwnRates (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}

theorem shareLog {a t : ℝ} (p : 0 < a) (b : a ≤ t) (l : 1 ≤ -log t) :
    a*(-log a) ≤ 2*(t*(-log t)) := by
  have t₀ := p.trans_le b
  have h := log_le_sub_one_of_pos (div_pos t₀ p)
  rw [log_div t₀.ne' p.ne'] at h
  have j := mul_le_mul_of_nonneg_left h p.le
  rw [mul_sub a (t/a) 1,mul_div_cancel₀ _ p.ne'] at j
  nlinarith only [j,p,b,l,mul_le_mul_of_nonneg_left l t₀.le,
    mul_le_mul_of_nonneg_right b (zero_le_one.trans l)]

namespace Active
variable (h : Active D G I P)

include h

theorem ownRates (g : ValidPrice G L D₀ H M)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j)
    (cov : ∀ i j, P.w i j ≤ (D i).w j)
    (s : ∀ i, (D i).Threshold G I L D₀ H P.total) (i : J) (k : Fin n) :
    P.amount D G I i ∈ Icc (P.total*(-log P.total)/2) (11*P.total*(-log P.total)) ∧
    (0 ≤ h.sel i k ∧ h.sel i k * P.x k ≤ 14*(P.total*(-log P.total))) ∧
    ∀ j, 0 ≤ h.don i j ∧ h.don i j * P.b i j ≤ donorFactor (D i) L j * (P.total*(-log P.total)) := by
  let A := P.atPoint D h.pos i
  have a := P.cover D h.pos cov i
  have b := a.threshold g.lp g.dp hp (s i)
  have u := b.good g (by rw [a.short]; exact kp i) P.x h.pos.xp rfl
    (P.b i) (fun j => (h.pos.bp i j).le) k
  have z : GoodSlice (A.selectedStep G I P.total k) P.total (P.x k) (A.curveMax D₀) := u
  have e := z.1.1
  rw [A.stepZero] at e
  have v := h.pos.xp k
  have t : P.x k ≤ P.total :=
    Finset.single_le_sum (fun j _ => (h.pos.xp j).le) (Finset.mem_univ k)
  refine ⟨e,⟨?_,?_⟩,?_⟩
  · exact (half_pos (neg_pos.mpr (log_neg v (t.trans_lt (by linarith [h.small,h.tp]))))).le.trans
      z.1.2.2.1
  · have m := mul_le_mul_of_nonneg_right z.2 v.le
    change deriv (A.selectedStep G I P.total k) 0 * P.x k ≤ _
    nlinarith only [m,shareLog v t h.late.le]
  intro j
  have y := donorOwn A g I h.tp b.scale.2.1 h.late.le b.scale.2.2.2.1 j (h.pos.bp i j)
  refine ⟨y.1,y.2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg h.tp.le
    (zero_le_one.trans h.late.le)))⟩
  exact mul_le_mul_of_nonneg_right (cov i j) (mul_nonneg
    (mul_nonneg (by norm_num) (donorSizePos (D i) j).le) (by linarith [g.lp]))

omit [∀ i, DecidableEq (ι i)] in
theorem weightOwn (g : ValidPrice G L D₀ H M) (i : J) {V : ℝ} (vp : 0 ≤ V)
    (w : ι i → ℝ) (bd : ∀ j, |w j| ≤ V) :
    |(D i).freeDrift G I P.total P.x (P.b i) (P.w i) w| ≤
      |(D i).weightRate V L D₀| * (P.total*(-log P.total)) := by
  let A := P.atPoint D h.pos i
  let f := fun r : ℝ => fun j => P.w i j+r*w j
  have near : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, 0 ≤ f r j ∧ HasDerivAt (fun s => f s j) (w j) r ∧
      ContinuousAt (fun _ : ℝ => w j) r ∧ |w j| ≤ V := by
    apply eventually_all.mpr
    intro j
    have c : Continuous (fun r => f r j) := by unfold f; fun_prop
    have p : 0 < f 0 j := by simpa [f] using! h.pos.wp i j
    filter_upwards [(c.tendsto 0).eventually (lt_mem_nhds p)] with r y
    exact ⟨le_of_lt y,by simpa [f] using!
      (((hasDerivAt_id' r).mul_const (w j)).const_add (P.w i j)),continuousAt_const,bd j⟩
  have y := (A.weightValueSlope (w := f) (d := fun _ => w) I g h.tp h.small.le h.late.le vp near).2
  rw [show f 0 = P.w i by ext j; simp [f]] at y
  have a := (A.freeDriftEq I g h.tp h.small.le h.late.le vp (P.w i) w (h.pos.wp i) bd).2
  change |A.freeDrift G I P.total A.x A.b (P.w i) w| ≤ _
  rw [a]
  refine y.trans ?_
  have l : 0 ≤ -log P.total := zero_le_one.trans h.late.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _)
    (by nlinarith [h.small,h.tp] : P.total^2 ≤ P.total) (sq_nonneg _) (abs_nonneg _)) l

end Active
end SpatialBarrier.Entry

end


/-! ### EntryProfileRate (Part12) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}

structure LineRate (X : ℝ → Profile n ι) (Q : Profile n ι) : Prop where
  x : HasDerivAt (fun r => (X r).x) Q.x 0
  b : ∀ i, HasDerivAt (fun r => (X r).b i) (Q.b i) 0
  w : ∀ i, HasDerivAt (fun r => (X r).w i) (Q.w i) 0
  p : ∀ i, HasDerivAt (fun r => (X r).p i) (Q.p i) 0
  cut : HasDerivAt (fun r => (X r).χ) Q.χ 0

noncomputable def Active.extra (h : Active D G I P) (Q : Profile n ι) (i : J) :=
  Q.p i * P.amount D G I i + P.p i * ((∑ j, h.don i j * Q.b i j) +
    (D i).freeDrift G I P.total P.x (P.b i) (P.w i) (Q.w i))

noncomputable def Active.cost (h : Active D G I P) (δ : ℝ) (Q : Profile n ι) :=
  Q.χ * outer δ (P.mean D G I) - P.χ *
    ((∑ k, -deriv (outer δ ∘ P.slice D G I k) (P.x k) * Q.x k) +
      outerWeight δ (P.mean D G I) * ∑ i, h.extra Q i)

variable {X : ℝ → Profile n ι} {Q : Profile n ι}

theorem LineRate.amount (r : LineRate X Q) (g : ValidPrice G L D₀ H M)
    (h : Active D G I (X 0)) (i : J) :
    HasDerivAt (fun s => (X s).amount D G I i)
      ((∑ k, h.sel i k * Q.x k) + ((∑ j, h.don i j * Q.b i j) +
        (D i).freeDrift G I (X 0).total (X 0).x ((X 0).b i) ((X 0).w i) (Q.w i))) 0 := by
  rw [← h.parts g]
  have d := ((D i).chartContDiff g I (h.insideChart i)).differentiableAt one_ne_zero
  exact d.hasFDerivAt.comp_hasDerivAt 0 (r.x.prodMk ((r.b i).prodMk (r.w i)))

theorem LineRate.mean (r : LineRate X Q) (g : ValidPrice G L D₀ H M)
    (h : Active D G I (X 0)) :
    HasDerivAt (fun s => (X s).mean D G I)
      ((∑ k, (∑ i, (X 0).p i * h.sel i k) * Q.x k) + ∑ i, h.extra Q i) 0 := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  unfold Profile.mean
  apply HasDerivAt.fun_sum
  intro i _
  have m := (r.p i).mul (r.amount g h i)
  convert! m using 1
  unfold Active.extra
  simp only [mul_assoc,← Finset.mul_sum]
  ring

theorem LineRate.kernel (r : LineRate X Q) (g : ValidPrice G L D₀ H M)
    (h : Active D G I (X 0)) (dp : 0 < δ) :
    HasDerivAt (fun s => (X s).kernel D G I δ) (h.cost δ Q) 0 := by
  have m := r.cut.mul ((outerDerivative dp h.value).comp 0 (r.mean g h))
  unfold Active.cost
  simp only [h.sliceRate g dp,mul_assoc,← Finset.mul_sum]
  convert! m using 1
  simp only [Function.comp_apply]
  ring

end SpatialBarrier.Entry

end


/-! ### EntryTerm (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}

variable {Q : Profile n ι} {V : ℝ}

structure Losses (P Q : Profile n ι) (V : ℝ) : Prop where
  vp : 0 ≤ V
  sel : ∀ j, -Q.x j ≤ V*P.x j
  don : ∀ i j, -Q.b i j ≤ V*P.b i j
  weight : ∀ i j, |Q.w i j| ≤ V
  patch : ∀ i, |Q.p i| ≤ V
  cut : |Q.χ| ≤ V

structure ProfileBounds (D : ∀ i, ScaleData n (ι i)) (P : Profile n ι) : Prop where
  cov : ∀ i j, P.w i j ≤ (D i).w j
  prob : ∀ i, 0 ≤ P.p i
  mass : ∑ i, P.p i = 1
  cut : 0 ≤ P.χ ∧ P.χ ≤ 1

noncomputable def ownBudget (D : ∀ i, ScaleData n (ι i)) (L D₀ V : ℝ) (i : J) :=
  11*V + ((∑ _k : Fin n, 14*V) +
    ((∑ j, donorFactor (D i) L j * V) + |(D i).weightRate V L D₀|))

noncomputable def Active.term (a : Active D G I P) (Q : Profile n ι) (i : J) :=
  P.p i * (∑ k, a.sel i k * Q.x k) + a.extra Q i

theorem scalarLoss {a b x y R : ℝ} (p : 0 ≤ a) (q : a*x ≤ b*R)
    (vp : 0 ≤ V) (u : -y ≤ V*x) :
    -(a*y) ≤ b*V*R := by
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left u p).trans (by
    rw [mul_left_comm,show b*V*R = V*(b*R) by ring]
    exact mul_le_mul_of_nonneg_left q vp)

theorem Active.termBound (h : Active D G I P) (g : ValidPrice G L D₀ H M)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j) (b : ProfileBounds D P)
    (s : ∀ i, (D i).Threshold G I L D₀ H P.total)
    (v : Losses P Q V) (k : Fin n) (i : J) :
    -h.term Q i ≤ ownBudget D L D₀ V i * (P.total*(-log P.total)) := by
  let R := P.total*(-log P.total)
  have rp : 0 ≤ R := mul_nonneg h.tp.le (zero_le_one.trans h.late.le)
  have a := h.ownRates g hp kp b.cov s i
  have sel : -(∑ j, h.sel i j * Q.x j) ≤ (∑ _j : Fin n, 14*V) * R := by
    rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      scalarLoss (a j).2.1.1 (a j).2.1.2 v.vp (v.sel j)
  have don : -(∑ j, h.don i j * Q.b i j) ≤ (∑ j, donorFactor (D i) L j * V) * R := by
    rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      scalarLoss ((a k).2.2 j).1 ((a k).2.2 j).2 v.vp (v.don i j)
  have wt := (neg_le_abs _).trans (h.weightOwn g i v.vp _ (v.weight i))
  have m : 0 ≤ P.amount D G I i := (div_nonneg rp (by norm_num : (0:ℝ) ≤ 2)).trans (a k).1.1
  have p : - (Q.p i * P.amount D G I i) ≤ 11*V*R := by
    rw [mul_comm (Q.p i)]
    exact scalarLoss (x := 1) (b := 11) (R := R) m (by rw [mul_one]; simpa only [R,mul_assoc] using! (a k).1.2)
      v.vp (by simpa only [mul_one] using! (neg_le_abs _).trans (v.patch i))
  have summ := add_le_add sel (add_le_add don wt)
  have q := mul_le_mul_of_nonneg_left summ (b.prob i)
  have pu : P.p i ≤ 1 := (Finset.single_le_sum (fun j _ => b.prob j)
    (Finset.mem_univ i)).trans_eq b.mass
  let T := (∑ _j : Fin n, 14*V)*R + ((∑ j, donorFactor (D i) L j * V)*R +
    |(D i).weightRate V L D₀| * R)
  have tn : 0 ≤ T := by
    have vp := v.vp
    have dn (j) : 0 ≤ donorFactor (D i) L j := by
      unfold donorFactor
      have y := (D i).wp j
      have z := donorSizePos (D i) j
      have lp := g.lp
      positivity
    refine add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) rp)
      (add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (dn j) vp) rp)
        (mul_nonneg (abs_nonneg _) rp))
  have q' := q.trans (mul_le_of_le_one_left tn pu)

  unfold ownBudget Active.term Active.extra
  unfold R at q' p
  linarith only [p,q']

end SpatialBarrier.Entry

end


/-! ### PhysicalSlice (Part12) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) (u : Fin n → S → ℝ) (τ : ℝ)
    (k : Fin n) (l : ∀ j, ↥(e j).val)

noncomputable def memberInput (j : (e k).val) := u k j.val.val / D.prob k (u k) j + τ

noncomputable def flow := N.exchangeFlow A (e k).val (D.pick (e k)) (D.root (e k)) (u k)

variable [Fintype β] [∀ i, Fintype (ι i)] (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))

noncomputable def response := (translate τ 1 (D.raw l u)).slice D.T G I k

noncomputable def exchange (δ : ℝ) :=
  signedCost (D.flow u k) (D.response u τ k l G I) δ (D.memberInput u τ k)

omit [Fintype β] [∀ i, Fintype (ι i)] in
theorem memberReset (j : (e k).val) :
    ((translate τ 1 (D.raw l u)).reset k (D.memberInput u τ k j)).x =
      (translate τ 1 (D.raw (Function.update l k j) u)).x := by
  ext i
  by_cases h : i = k
  · subst i
    simp [Profile.reset,translate,raw,memberInput]
  simp [Profile.reset,translate,raw,h]

theorem responseValue (j : (e k).val) :
    D.response u τ k l G I (D.memberInput u τ k j) =
      (translate τ 1 (D.raw (Function.update l k j) u)).mean D.T G I := by
  unfold response Profile.slice Profile.mean Profile.amount Profile.total
  rw [D.memberReset u τ k l j]
  rfl

theorem responseFixed (w : ∀ j, ↥(e j).val) (h : ∀ i, i ≠ k → l i = w i) :
    D.response u τ k l G I = D.response u τ k w G I := by
  funext y
  have eq : ((translate τ 1 (D.raw l u)).reset k y).x =
      ((translate τ 1 (D.raw w u)).reset k y).x := by
    ext i
    by_cases b : i = k
    · subst i
      simp [Profile.reset]
    simp [Profile.reset,translate,raw,b,h i b]
  unfold response Profile.slice Profile.mean Profile.amount Profile.total
  rw [eq]
  rfl

end SpatialBarrier.Network.Selection

end


/-! ### PhysicalExchange (Part12) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    (D : Selection N A F e ι) (u : Fin n → S → ℝ) {U : Set (S → ℝ)}
    (d : D.Regular U) (hu : ∀ i, u i ∈ U)

noncomputable def shares (d : D.Regular U) (hu : ∀ i, u i ∈ U) (k : Fin n) :
    FinLaw (e k).val :=
  ⟨D.prob k (u k),fun j => (d.share k _ (hu k) j).1.le,d.stationary k _ (hu k)⟩

variable [∀ i, Fintype (ι i)] (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (τ δ : ℝ)

noncomputable def slopeAt (k : Fin n) (l : ∀ j, ↥(e j).val) :=
  -deriv (outer δ ∘ D.response u τ k l G I) (D.memberInput u τ k (l k))

theorem physicalExchange (d : D.Regular U) (hu : ∀ i, u i ∈ U)
    (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k)))
    (g : terminalGroup (departureSupport (N.departure A)) (e k).val)
    (up : ∀ i, i ∉ A → 0 < u k i) :
    (independent (D.shares u d hu)).avg (fun l =>
      D.slopeAt u G I τ δ k l *
        (N.exchangeDrift A (e k).val (D.pick (e k)) (u k) (l k)/D.prob k (u k) (l k))) =
    (independent (D.shares u d hu)).avg (fun l => D.exchange u τ k l G I δ) := by
  rw [← resample (D.shares u d hu) k]
  refine Finset.sum_congr rfl fun l _ => congrArg ((independent (D.shares u d hu)).w l * ·) ?_
  refine Eq.trans ?_ (pick.exchangeAverage g up (D.root (e k))
    (D.shares u d hu k) rfl τ δ (D.response u τ k l G I))
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [slopeAt,Function.update_self]
  rw [D.responseFixed u τ k (Function.update l k j) G I l
    (fun i b => Function.update_of_ne b _ _)]
  rfl

end SpatialBarrier.Network.Selection

end


/-! ### EntryRawLine (Part12) -/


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

variable [Fintype β] [∀ a, Fintype (ι a)]
    (r : D.Regular U) (h : ∀ j, x j ∈ U)

include r h

omit [∀ a, Fintype (ι a)] in
theorem invDirection (v : Fin n → S → ℝ) :
    fderiv ℝ (invMember D l k) x v =
      fderiv ℝ (fun y => (D.prob k y (l k))⁻¹) (x k) (v k) := by
  have a : DifferentiableAt ℝ (invMember D l k) x :=
    ((shareDiff D l k r h).inv (r.share k _ (h k) _).1.ne').differentiableAt (by simp)
  have b : DifferentiableAt ℝ (fun y => (D.prob k y (l k))⁻¹) (x k) :=
    ((contDiffAt_pi.mp (r.speed k _ (h k)) (l k)).inv
      (r.share k _ (h k) _).1.ne').differentiableAt (by simp)
  exact (along x v a).unique (along (x k) (v k) b)

theorem rawLine (v : Fin n → S → ℝ) (t : ℝ) :
    LineRate (fun s : ℝ => translate t 1 (D.raw l (x+s • v))) (flow D l 1 x v) := by
  have sm := r.smooth l h
  constructor
  · apply hasDerivAt_pi.mpr
    intro j
    let i := (l j).val.val
    have a : DifferentiableAt ℝ (invMember D l j) x :=
      ((shareDiff D l j r h).inv (r.share j _ (h j) _).1.ne').differentiableAt (by simp)
    have c : HasDerivAt (fun s : ℝ => x j i + s*v j i) (v j i) 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (v j i)).const_add (x j i))
    have b := (c.mul (along x v a)).add_const t
    simp only [zero_smul,zero_mul,add_zero] at b
    simpa only [i,translate,Selection.raw,flow,invMember,div_eq_mul_inv,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Pi.mul_def] using b
  · intro a
    apply hasDerivAt_pi.mpr
    intro i
    let j := (D.T a).slot i
    let y := D.donor a i
    simpa only [translate,Selection.raw,flow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      one_mul,j,y] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (v j y)).const_add (x j y)).add_const t)
  · intro a
    exact hasDerivAt_pi.mpr fun i => along x v
      ((contDiffAt_pi.mp (sm.weight a) i).differentiableAt one_ne_zero)
  · exact fun a => along x v ((sm.prob a).differentiableAt one_ne_zero)
  exact (along x v (sm.cut.differentiableAt one_ne_zero)).div_const 1

end SpatialBarrier.Entry

end


/-! ### EntryDecomposition (Part12) -/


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

variable [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    {δ : ℝ} {I : Finset (Fin n)}

theorem rawSlope (r : D.Regular U) (h : ∀ j, x j ∈ U)
    (g : ValidPrice G L D₀ H M) (dp : 0 < δ)
    (a : Active D.T G I (translate t 1 (D.raw l x))) (v : Fin n → S → ℝ) :
    fderiv ℝ (fun y => (translate t 1 (D.raw l y)).kernel D.T G I δ) x v =
      a.cost δ (flow D l 1 x v) := by
  let R := fun y => translate t 1 (D.raw l y)
  have c := kernelContDiffAt D.T g I dp (translateFields (r.smooth l h) t 1)
    a.pos a.tp a.small a.late a.value
  let X := fun s : ℝ => R (x+s • v)
  have e : X 0 = R x := by simp [X]
  have b : Active D.T G I (X 0) := by rw [e]; exact a
  have d := (rawLine D l r h v t).kernel g b dp
  have g₀ (P : Profile n ι) (u : P = R x) (b₀ : Active D.T G I P) :
      b₀.cost δ (flow D l 1 x v) = a.cost δ (flow D l 1 x v) := by subst P; rfl
  exact ((along x v (c.differentiableAt one_ne_zero)).unique d).trans (g₀ _ e b)

theorem selectionSlope (r : D.Regular U) (h : ∀ j, x j ∈ U)
    (g : ValidPrice G L D₀ H M) (dp : 0 < δ)
    (a : Active D.T G I (translate t 1 (D.raw l x))) :
    fderiv ℝ (fun y => (translate t 1 (D.raw l y)).kernel D.T G I δ) x (N.field ∘ x) =
      fderiv ℝ (fun y => (D.raw l y).χ) x (N.field ∘ x) *
        outer δ ((translate t 1 (D.raw l x)).mean D.T G I) -
      (D.raw l x).χ *
        ((∑ k, D.slopeAt x G I t δ k l * (N.field (x k) (l k).val.val / D.prob k (x k) (l k))) +
          (∑ k, D.slopeAt x G I t δ k l * (x k (l k).val.val *
            fderiv ℝ (fun y => (D.prob k y (l k))⁻¹) (x k) (N.field (x k)))) +
          outerWeight δ ((translate t 1 (D.raw l x)).mean D.T G I) *
            ∑ i, a.extra (flow D l 1 x (N.field ∘ x)) i) := by
  rw [rawSlope D l r h g dp a]
  unfold Active.cost
  simp only [translate,flow,div_one,← Finset.sum_add_distrib]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  rw [invDirection D l j r h,mul_add]
  simp only [Function.comp_apply,Selection.slopeAt,Selection.response,
    Selection.memberInput,translate,Selection.raw,invMember,div_eq_mul_inv,inv_one,mul_one]

end SpatialBarrier.Entry

end


/-! ### EntryActiveField (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}

theorem activeThreshold (D : ∀ i, ScaleData n (ι i)) (g : ValidPrice G L D₀ H M)
    (I : Finset (Fin n)) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j) (k : Fin n) :
    ∃ ε > (0:ℝ), ∀ P : Profile n ι, P.Positive → ProfileBounds D P →
      P.total < ε → Active D G I P ∧ ∀ i, (D i).Threshold G I L D₀ H P.total := by
  have j := eventually_all.mpr fun i => ScaleData.eventuallyThreshold (D i) g I
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,ep,m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (j.and (b.and (logDominates (fun _ => (2:ℝ)) continuousAt_const)))
  refine ⟨ε,ep,?_⟩
  intro P q c u
  have p : 0 < P.total := Finset.sum_pos (fun i _ => q.xp i) ⟨k,Finset.mem_univ k⟩
  obtain ⟨t,y,l⟩ := m (show P.total ∈ Ioo 0 ε from ⟨p,u⟩)
  have late : 1 < -log P.total := by linarith
  refine ⟨⟨q,p,by linarith,late,?_⟩,t⟩
  have a (i) : P.total*(-log P.total)/2 ≤ P.amount D G I i := by
    let A := P.atPoint D q i
    have cov := P.cover D q c.cov i
    have v := cov.threshold g.lp g.dp hp (t i)
    have z : GoodSlice (A.selectedStep G I P.total k) P.total (P.x k) (A.curveMax D₀) :=
      v.good g (by rw [cov.short]; exact kp i) _ q.xp rfl _ A.bp k
    have r := z.1.1.1
    rw [A.stepZero] at r
    exact r
  have z := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (a i) (c.prob i)
  rw [← Finset.sum_mul,c.mass,one_mul] at z
  exact (div_pos (mul_pos p (zero_lt_one.trans late)) (by norm_num : (0:ℝ)<2)).trans_le z

end SpatialBarrier.Entry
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

theorem shiftedBounds (r : D.Regular U) (h : ∀ j, x j ∈ U)
    (p : ∀ i j, 0 < x i j) (tt : 0 ≤ t) :
    (translate t 1 (D.raw l x)).Positive ∧ ProfileBounds D.T (translate t 1 (D.raw l x)) ∧
      (translate t 1 (D.raw l x)).total = (D.raw l x).total+n*t := by
  have q := r.positive l h p
  have c := r.closed l h (fun i j => (p i j).le)
  refine ⟨⟨fun i => add_pos_of_pos_of_nonneg (q.xp i) tt,
    fun i j => add_pos_of_pos_of_nonneg (q.bp i j) tt,q.wp⟩,
    ⟨c.cover,c.prob,?_,?_⟩,?_⟩
  · exact D.patchMass l x (fun i => (r.patch _ (h i)).2.1)
  · have a : 0 ≤ (D.raw l x).χ := Finset.prod_nonneg (s := Finset.univ)
      fun j _ => mul_nonneg (r.cut _ (h j)).1 (r.share j _ (h j) (l j)).1.le
    change 0 ≤ (D.raw l x).χ / 1 ∧ (D.raw l x).χ / 1 ≤ 1
    rw [div_one]
    exact ⟨a,(le_abs_self _).trans (r.bound l h)⟩
  simp [Profile.total,translate,Finset.sum_add_distrib]

end SpatialBarrier.Entry

end


/-! ### EntryRawLoss (Part16) -/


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

theorem memberLoss {x v a b C B t : ℝ} (p : 0 ≤ x) (h : -v ≤ C*x)
    (ap : 1 ≤ a) (u : |b| ≤ B) (cp : 0 ≤ C) (tp : 0 ≤ t) :
    -(v*a+x*b) ≤ (C+B)*(x*a+t) := by
  have bp := (abs_nonneg _).trans u
  have y := mul_le_mul_of_nonneg_right h (zero_le_one.trans ap)
  have z := mul_le_mul_of_nonneg_left ((neg_le_abs b).trans u) p
  have w := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right p ap) bp
  linarith only [y,z,w,mul_nonneg (add_nonneg cp bp) tp]

variable [Fintype β] [∀ a, Fintype (ι a)]

theorem rawLosses (r : D.Regular U) (c : IsCompact U) (B : S → ℝ)
    (ub : ∀ x ∈ U, x ≤ B) (k : Fin n) :
    ∃ V ≥ (0:ℝ), ∀ l, ∀ x ∈ interior (region n U), 0 ≤ x → ∀ t ≥ (0:ℝ),
      Losses (translate t 1 (D.raw l x)) (flow D l 1 x (N.field ∘ x)) V := by
  have cont : Continuous (fun y : Fin n → S → ℝ => N.field ∘ y) :=
    continuous_pi fun j => N.continuousField.comp (continuous_apply j)
  obtain ⟨R,m⟩ := (compactRegion n c).exists_bound_of_continuousOn cont.continuousOn
  obtain ⟨A₀,p,j⟩ := uniformJets D r c R
  obtain ⟨A₁,_,y⟩ := interiorFamily (compactRegion n c) (fun i v => (D.raw i v).χ)
    (fun i _ h => cutDiff D i r h) R
  choose b bp own using fun i => ownLoss N i B
  let C := ∑ i, b i
  have cp : 0 ≤ C := Finset.sum_nonneg fun i _ => bp i
  let T := max A₀ A₁
  have t₀ : 0 ≤ T := p.trans (le_max_left _ _)
  refine ⟨C+T,add_nonneg cp t₀,?_⟩
  intro l x hx nn t tp
  have z := m x (interior_subset hx)
  have core : x ∈ region n U := interior_subset hx
  have a := fun i => j T (le_max_left _ _) D.cut r l i x hx _ _ z z
  have u (i s) : -(N.field (x i) s) ≤ C*x i s :=
    (own s _ (nn i) (ub _ (core i))).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => bp i) (Finset.mem_univ s)) (nn i s))
  have tv : T ≤ C+T := le_add_of_nonneg_left cp
  refine ⟨add_nonneg cp t₀,?_,?_,?_,?_,?_⟩
  · intro i
    have e : 1 ≤ invMember D l i x :=
      (one_le_inv₀ (r.share i _ (core i) (l i)).1).mpr (r.share i _ (core i) _).2
    have h := memberLoss (nn i (l i).val.val) (u i _) e
      (by simpa only [one_mul] using! (a i).inv.first :
        |fderiv ℝ (invMember D l i) x (N.field ∘ x)| ≤ T) cp tp
    simpa only [flow,translate,Selection.raw,Function.comp_apply,invMember,div_eq_mul_inv] using! h
  · intro i s
    exact (u ((D.T i).slot s) (D.donor i s)).trans (mul_le_mul
      (le_add_of_nonneg_right t₀) (le_add_of_nonneg_right tp) (nn _ _) (by positivity))
  · intro i s
    simpa only [flow,one_mul] using! ((a k).yield i s).first.trans tv
  · intro i
    simpa only [flow,one_mul] using! ((a k).patch i).first.trans tv
  simpa only [flow,div_one,one_mul] using!
    (y x hx _ _ z z l).first.trans ((le_max_right A₀ _).trans tv)

end SpatialBarrier.Entry

end


/-! ### EntryCost (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}

variable {Q : Profile n ι} {V : ℝ}

theorem Active.costSum (h : Active D G I P) (g : ValidPrice G L D₀ H M)
    (dp : 0 < δ) (Q : Profile n ι) :
    h.cost δ Q = Q.χ * outer δ (P.mean D G I) -
      P.χ * (outerWeight δ (P.mean D G I) * ∑ i, h.term Q i) := by
  unfold Active.cost Active.term
  simp only [h.sliceRate g dp,mul_assoc,← Finset.mul_sum,Finset.sum_add_distrib]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_add,Finset.mul_sum]

theorem Active.costUpper (h : Active D G I P) (g : ValidPrice G L D₀ H M)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j) (b : ProfileBounds D P)
    (s : ∀ i, (D i).Threshold G I L D₀ H P.total)
    (v : Losses P Q V) (k : Fin n) (dp : 0 < δ) (du : δ ≤ 1) :
    h.cost δ Q ≤ V*(14+|log δ|) + 2*|∑ i, ownBudget D L D₀ V i| := by
  let R := P.total*(-log P.total)
  let C := ∑ i, ownBudget D L D₀ V i
  have rp : 0 ≤ R := mul_nonneg h.tp.le (zero_le_one.trans h.late.le)
  have ru : R ≤ 1 := by
    have m := log_le_sub_one_of_pos (inv_pos.mpr h.tp)
    rw [log_inv] at m
    have a := mul_le_mul_of_nonneg_left m h.tp.le
    rw [mul_sub,mul_inv_cancel₀ h.tp.ne',mul_one] at a
    exact a.trans (sub_le_self _ h.tp.le)
  have lo : R/2 ≤ P.mean D G I := by
    have y := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h.ownRates g hp kp b.cov s i k).1.1 (b.prob i)
    rw [← Finset.sum_mul,b.mass,one_mul] at y
    exact y
  have hi : P.mean D G I ≤ 11 := by
    have y := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h.ownRates g hp kp b.cov s i k).1.2 (b.prob i)
    rw [← Finset.sum_mul,b.mass,one_mul,mul_assoc] at y
    exact y.trans (mul_le_of_le_one_right (by norm_num) ru)
  have o := outerBounds dp h.value
  have cap : outerWeight δ (P.mean D G I)*R ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left lo o.1.le,(le_div_iff₀ h.value).mp o.2.1]
  have r : -(∑ i, h.term Q i) ≤ |C| * R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) rp)
    unfold C
    rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => h.termBound g hp kp b s v k i
  rw [h.costSum g dp,sub_eq_add_neg,← mul_neg,← mul_neg]
  refine add_le_add ?_ ?_
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul v.cut (outerSize dp du h.value.le hi) (abs_nonneg _) v.vp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r o.1.le) b.cut.1).trans ?_
  rw [mul_left_comm (outerWeight _ _),mul_comm |C|]
  exact (mul_le_of_le_one_left (by have := o.1; positivity) b.cut.2).trans
    (mul_le_mul_of_nonneg_right cap (abs_nonneg _))

end SpatialBarrier.Entry

end


/-! ### EntryMainUpper (Part16) -/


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

variable [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]

theorem mainUpper (g : ValidPrice G L D₀ H M) (I : Finset (Fin n))
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D.T i).K j) (k : Fin n) :
    ∃ ε > (0:ℝ), ∀ χ : (S → ℝ) → ℝ,
    let R : Selection N A F e ι := { D with cut := χ }
    ∀ U : Set (S → ℝ), ∀ B : S → ℝ, R.Regular U → IsCompact U → (∀ x ∈ U, x ≤ B) →
    (∀ y ∈ tsupport χ, 0 ≤ y → y ∈ interior U) →
    (∀ l, ∀ x : Fin n → S → ℝ, 0 ≤ x → (∀ j, x j ∈ tsupport χ) → (R.raw l x).total < ε) →
    ∃ C ≥ (0:ℝ), ∀ δ > (0:ℝ), δ ≤ 1 → ∀ t ≥ (0:ℝ), n*t ≤ ε →
      ∀ l, ∀ x : Fin n → S → ℝ, (∀ i j, 0 < x i j) →
        fderiv ℝ (fun y => (translate t 1 (R.raw l y)).kernel D.T G I δ) x (N.field ∘ x)
          ≤ C*(1+|log δ|) := by
  obtain ⟨r,rp,a⟩ := activeThreshold D.T g I hp kp k
  refine ⟨r/2,half_pos rp,?_⟩
  intro χ R U B reg c ub su tiny
  obtain ⟨V,vp,z⟩ := rawLosses R reg c B ub k
  let K := |∑ i, ownBudget D.T L D₀ V i|
  have kn : 0 ≤ K := abs_nonneg _
  let C := 14*V+2*K
  have cp : 0 ≤ C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro δ dp du t tp st l x p
  by_cases h : x ∈ tsupport (fun y => (R.raw l y).χ)
  · have hs := R.rawSupport l h
    have nn : 0 ≤ x := fun i j => (p i j).le
    have hx : x ∈ interior (region n U) := by
      apply mem_interior_iff_mem_nhds.mpr
      change ∀ᶠ y in 𝓝 x, ∀ j, y j ∈ U
      exact eventually_all.mpr fun j => ((continuous_apply j).tendsto x).eventually
        (mem_interior_iff_mem_nhds.mp (su _ (hs j) (nn j)))
    have u : x ∈ region n U := interior_subset hx
    obtain ⟨m,b,e⟩ := shiftedBounds R l reg u p tp
    obtain ⟨active,th⟩ := a _ m b (e.trans_lt
      ((add_lt_add_of_lt_of_le (tiny l x nn hs) st).trans_eq (add_halves _)))
    refine (rawSlope R l reg u g dp active _).trans_le
      ((active.costUpper g hp kp b th (z l x hx nn t tp) k dp du).trans ?_)
    change V*(14+|log δ|)+2*K ≤ C*(1+|log δ|)
    unfold C
    nlinarith only [mul_nonneg vp (abs_nonneg (log δ)),mul_nonneg kn (abs_nonneg (log δ))]
  have d : (fun y => (translate t 1 (R.raw l y)).kernel D.T G I δ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport (fun y => (R.raw l y).χ)).isOpen_compl.mem_nhds h] with y m
    have e : (R.raw l y).χ = 0 := Classical.byContradiction fun b => m (subset_tsupport _ b)
    simp [kernel,translate,e]
  rw [d.fderiv_eq]
  simp only [fderiv_const_apply,zero_apply]
  positivity

end SpatialBarrier.Entry

end


/-! ### EntryOrbitRaw (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

def RateBound (q : S → ℝ) (κ s : ℝ) (a : Fin n → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (b : (S → ℝ) → ℝ) (σ : ℕ → S → ℝ) (t : ℕ → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ ε > (0:ℝ),
    ∀ δ > (0:ℝ), δ ≤ ε → δ ≤ 1 →
      let f := fun i v => (D.raw i v).kernel D.T G I δ
      let φ := fun l i x => (translate (t l) 1 (D.raw i x)).kernel D.T G I δ
      ∃ B : ℝ, ∀ m, (∀ i, 0 < m i) → (N.SameClass m q ∧ ∀ i, m i ≤ 1/κ) → Tube A κ s m →
        ∀ v, (∀ i j, 0 < v i j) →
        (∀ l, assemble a (fun i x => fderiv ℝ (φ l i) x (N.field ∘ x))
          (fun x => fderiv ℝ b (x + σ l) (N.field x)) v ≤ B*(1+joint N q m v)) ∧
        orbit (drift N a f b) v ≤ C*(1+|log δ|)*joint N q m v

end SpatialBarrier.Entry
end

/-! ### EntryRateTail (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

variable {D} {κ s : ℝ} {q : S → ℝ} {a : Fin n → ℝ}
    {I : Finset (Fin n)} {b : (S → ℝ) → ℝ}

def Rates (D : Selection N A F e ι) (q : S → ℝ) (κ s : ℝ) (a : Fin n → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (b : (S → ℝ) → ℝ) : Prop :=
  ∃ (σ : ℕ → S → ℝ) (t : ℕ → ℝ),
    (∀ m i, 0 < σ m i) ∧ Tendsto σ atTop (𝓝 0) ∧
    (∀ m, 0 < t m) ∧ Tendsto t atTop (𝓝 0) ∧ RateBound D q κ s a G I b σ t

omit [∀ i, DecidableEq (ι i)] in
theorem Rates.small (h : Rates D q κ s a G I b) {ε : ℝ} (ep : 0 < ε) :
    ∃ (σ : ℕ → S → ℝ) (t : ℕ → ℝ),
      (∀ m i, 0 < σ m i) ∧ Tendsto σ atTop (𝓝 0) ∧
      (∀ m, 0 < t m) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ m, n*t m ≤ ε) ∧ RateBound D q κ s a G I b σ t := by
  obtain ⟨σ,t,sp,sl,tp,tl,C,cp,r,rp,f⟩ := h
  have y : Tendsto (fun i => n*t i) atTop (𝓝 0) := by simpa using! tl.const_mul (n:ℝ)
  obtain ⟨k,g⟩ := eventually_atTop.1 (y.eventually (ge_mem_nhds ep))
  have l : Tendsto (fun i : ℕ => i+k) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i k) tendsto_id
  refine ⟨fun i => σ (i+k),fun i => t (i+k),fun i => sp _,sl.comp l,fun i => tp _,
    tl.comp l,fun i => g _ (Nat.le_add_left _ _),C,cp,r,rp,?_⟩
  intro δ dp dr du
  obtain ⟨B,q⟩ := f δ dp dr du
  refine ⟨B,?_⟩
  intro m mp cl tube v p
  obtain ⟨a,z⟩ := q m mp cl tube v p
  exact ⟨fun i => a (i+k),z⟩

omit [∀ i, DecidableEq (ι i)] in
theorem Rates.shrink (h : Rates D q κ s a G I b) {z : ℝ} (le : z ≤ s) :
    Rates D q κ z a G I b := by
  obtain ⟨σ,t,sp,sl,tp,tl,C,cp,r,rp,f⟩ := h
  refine ⟨σ,t,sp,sl,tp,tl,C,cp,r,rp,?_⟩
  intro δ dp dr du
  obtain ⟨B,q⟩ := f δ dp dr du
  exact ⟨B,fun m mp cl tube => q m mp cl ⟨tube.1.trans_le le,tube.2⟩⟩

end SpatialBarrier.Entry

end


/-! ### EntryEndpointRate (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

def EndpointRate (q : S → ℝ) (κ s : ℝ) (a : Fin n → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (b : (S → ℝ) → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ ε > (0:ℝ),
    ∀ δ > (0:ℝ), δ ≤ ε → δ ≤ 1 →
      let f := fun i v => (D.raw i v).kernel D.T G I δ
      ∀ m, (∀ i, 0 < m i) → (N.SameClass m q ∧ ∀ i, m i ≤ 1/κ) → Tube A κ s m →
        ∀ v, (∀ i j, 0 < v i j) →
          orbit (drift N a f b) v ≤ C*(1+|log δ|)*joint N q m v

variable {D} {κ s : ℝ} {q : S → ℝ} {a : Fin n → ℝ}
    {I : Finset (Fin n)} {b : (S → ℝ) → ℝ}

omit [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [DecidableEq S] in
theorem jointCoordinate (hq : N.Balanced q) (m : S → ℝ)
    (v : Fin n → S → ℝ) (p : ∀ i j, 0 < v i j) (i : Fin n) :
    N.dissipation (v i) q ≤ joint N q m v := by
  have d (j) : N.dissipation (v j) q ≤ deviation N q m (v j) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact (d i).trans (Finset.single_le_sum (fun j _ =>
    (N.entropyPositive hq.1 (p j)).trans (d j)) (Finset.mem_univ i))

omit [∀ a, DecidableEq (ι a)] in
theorem EndpointRate.rates (h : EndpointRate D q κ s a G I b)
    (hq : N.Balanced q) (ap : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    {L M ε : ℝ} (lp : 0 ≤ L) (ep : 0 < ε)
    (upper : ∀ δ > (0:ℝ), δ ≤ 1 → ∀ t ≥ (0:ℝ), n*t ≤ ε → ∀ l,
      ∀ x : Fin n → S → ℝ, (∀ i j, 0 < x i j) →
        fderiv ℝ (fun y => (translate t 1 (D.raw l y)).kernel D.T G I δ) x (N.field ∘ x)
          ≤ L*(1+|log δ|))
    (corr : ∀ t ≥ (0:ℝ), t ≤ 1 → ∀ x, (∀ i, 0 < x i) →
      fderiv ℝ b (x+(fun _ => t)) (N.field x) ≤ M*(1+N.dissipation x q)) (mp : 0 ≤ M) :
    Rates D q κ s a G I b := by
  let t := fun i : ℕ => 1 / ((i:ℝ)+1)
  have tp (i) : 0 < t i := by unfold t; positivity
  have tl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have nt : Tendsto (fun i => n*t i) atTop (𝓝 0) := by simpa using! tl.const_mul (n:ℝ)
  obtain ⟨k,z⟩ := eventually_atTop.1 (nt.eventually (ge_mem_nhds ep))
  have r : Tendsto (fun i : ℕ => i+k) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i k) tendsto_id
  obtain ⟨C,cp,η,yp,u⟩ := h
  refine ⟨fun m _ => t (m+k),fun m => t (m+k),fun _ _ => tp _,tendsto_pi_nhds.mpr
    (fun _ => tl.comp r),fun _ => tp _,tl.comp r,C,cp,η,yp,?_⟩
  intro δ dp du one
  let W := L*(1+|log δ|)
  let Λ := ∀ i, (e i).val
  let H := ∑ _i : Λ, W
  have hp : 0 ≤ H := Finset.sum_nonneg fun _ _ => by unfold W; positivity
  refine ⟨H+M,?_⟩
  intro m p cl tube v pv
  refine ⟨?_,u δ dp du one m p cl tube v pv⟩
  intro l
  have j : 0 ≤ joint N q m v := Finset.sum_nonneg fun i _ =>
    add_nonneg (N.entropyPositive hq.1 (pv i)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have t₀ : t (l+k) ≤ 1 := by
    unfold t
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold assemble
  rw [add_mul]
  refine add_le_add ((Finset.sum_le_sum fun i _ => upper δ dp one _ (tp (l+k)).le
    (z _ (Nat.le_add_left k l)) i v pv).trans (le_mul_of_one_le_right hp (by linarith))) ?_
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((corr _ (tp (l+k)).le t₀ _ (pv i)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (jointCoordinate hq m v pv i)) mp)) (ap i)).trans_eq ?_
  rw [← Finset.sum_mul,mass,one_mul]

end SpatialBarrier.Entry

end


/-! ### EntryPlateauRoot (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
  {A : Finset S} {n : ℕ} {q m M : S → ℝ} {v : Fin n → S → ℝ} {κ s : ℝ}

theorem jointRoot (hq : N.Balanced q) (m : S → ℝ) (p : ∀ i j, 0 < v i j)
    (i : Fin n) (A : Finset S) :
    ∑ j ∈ A, (√(v i j) - √(m j))^2 ≤ joint N q m v := by
  have d (j) : 0 ≤ deviation N q m (v j) :=
    add_nonneg (N.entropyPositive hq.1 (p j)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => d j) (Finset.mem_univ i))
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun _ _ _ => sq_nonneg _)).trans (le_add_of_nonneg_left (N.entropyPositive hq.1 (p i)))

theorem jointPoint (hq : N.Balanced q) (m : S → ℝ) (p : ∀ i j, 0 < v i j)
    (i : Fin n) (j : S) :
    (√(v i j) - √(m j))^2 ≤ joint N q m v := by
  classical
  simpa using! jointRoot hq m p i {j}

theorem jointMissing (hq : N.Balanced q) (z : ∀ i, 0 < m i) (p : ∀ i j, 0 < v i j)
    (i : Fin n) (A : Finset S) :
    missing A (v i) ≤ 2*missing A m + 2*joint N q m v ∧
    missing A m ≤ 2*missing A (v i) + 2*joint N q m v := by
  have h := jointRoot hq m p i A
  have aux (x y : ℝ) (a : 0 < x) (b : 0 < y) :
      x ≤ 2*y + 2*(√x-√y)^2 ∧ y ≤ 2*x + 2*(√x-√y)^2 := by
    constructor
    · nlinarith only [sq_nonneg (√x-2*√y),sq_sqrt a.le,sq_sqrt b.le]
    · nlinarith only [sq_nonneg (√y-2*√x),sq_sqrt a.le,sq_sqrt b.le]
  constructor
  · refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
    unfold missing
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (aux _ _ (p i j) (z j)).1
  · refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
    unfold missing
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => (aux _ _ (p i j) (z j)).2

end SpatialBarrier.Entry

end


/-! ### EntryPlateau (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
  {A : Finset S} {n : ℕ} {q m M : S → ℝ} {v : Fin n → S → ℝ} {κ s : ℝ}


def Plateau (A : Finset S) (M : S → ℝ) (κ s : ℝ) (v : Fin n → S → ℝ) : Prop :=
  ∀ i, missing A (v i) < s/2 ∧ (∀ j ∉ A, κ < v i j) ∧ (∀ j, v i j < M j)

omit [Fintype S] in
theorem Plateau.perm (r : Plateau A M κ s v) (σ : Equiv.Perm (Fin n)) :
    Plateau A M κ s (v ∘ σ) := fun i => r (σ i)

theorem Plateau.localOne [DecidableEq S] {χ : (S → ℝ) → ℝ} (r : Plateau A M κ s v)
    (x : PhysicalCut A M κ s χ) (p : ∀ i j, 0 < v i j) (i : Fin n) :
    χ =ᶠ[𝓝 (v i)] fun _ => 1 := by
  obtain ⟨u,l,b⟩ := r i
  have t : Continuous (missing A) := continuous_finsetSum _ (fun j _ => continuous_apply j)
  have a : ∀ᶠ y in 𝓝 (v i), ∀ j, 0 ≤ y j ∧ y j ≤ M j ∧ (j ∉ A → κ ≤ y j) := by
    apply eventually_all.mpr
    intro j
    have d := (continuous_apply j : Continuous fun y : S → ℝ => y j).continuousAt (x := v i)
    by_cases h : j ∈ A
    · filter_upwards [d.eventually (le_mem_nhds (p i j)),d.eventually (ge_mem_nhds (b j))]
        with y y₁ y₂ using ⟨y₁,y₂,fun z => (z h).elim⟩
    · filter_upwards [d.eventually (le_mem_nhds (p i j)),d.eventually (ge_mem_nhds (b j)),
        d.eventually (le_mem_nhds (l j h))] with y y₁ y₂ y₃ using ⟨y₁,y₂,fun _ => y₃⟩
  filter_upwards [a,t.continuousAt.eventually (ge_mem_nhds u)] with y hy hu
    using x.one y (fun j => (hy j).1) hu (fun j => (hy j).2.2) (fun j => (hy j).2.1)

theorem plateauRadius (hq : N.Balanced q) (kp : 0 < κ) (sp : 0 < s)
    (ub : ∀ i, 1/(2*κ) < M i) :
    ∃ ε > (0:ℝ), ∀ m, (∀ j, 0 < m j) → (N.SameClass m q ∧ ∀ i, m i ≤ 1/(2*κ)) → Tube A (2*κ) ε m →
    ∀ v : Fin n → S → ℝ, (∀ i j, 0 < v i j) → joint N q m v ≤ ε → Plateau A M κ s v := by
  have gap (i : S) : ∀ᶠ η in 𝓝[>] (0:ℝ), η < (√(M i)-√(1/(2*κ)))^2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pow_pos
      (sub_pos.mpr (sqrt_lt_sqrt (by positivity) (ub i))) 2))
  obtain ⟨η,ep,g⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (eventually_all.mpr gap)).exists
  change 0 < η at ep
  let d := √(2*κ)-√κ
  have dp : 0 < d := sub_pos.mpr (sqrt_lt_sqrt kp.le (by linarith))
  refine ⟨min (s/8) (min (d^2/2) η),lt_min (by positivity) (lt_min (by positivity) ep),?_⟩
  intro m pm cl h v p j i
  obtain ⟨s₀,d₀,e₀⟩ := le_min_iff.mp j |>.imp_right le_min_iff.mp
  refine ⟨?_,?_,?_⟩
  · have u := h.1.trans_le (min_le_left _ _)
    linarith only [u,(jointMissing hq pm p i A).1,s₀]
  · intro k hk
    by_contra! r
    have w : d ≤ √(m k)-√(v i k) := sub_le_sub (sqrt_le_sqrt (h.2 _ hk)) (sqrt_le_sqrt r)
    have f := pow_le_pow_left₀ dp.le w 2
    rw [sub_sq_comm] at f
    linarith only [f,d₀,jointPoint hq m p i k,pow_pos dp 2]
  · intro k
    by_contra! r
    have a := (g k).trans_le (pow_le_pow_left₀
      (sub_nonneg.mpr (sqrt_le_sqrt (ub k).le))
      (sub_le_sub_left (sqrt_le_sqrt (cl.2 k)) _) 2)
    have b := (cl.2 k).trans_lt (ub k)
    exact a.not_ge ((pow_le_pow_left₀ (sub_nonneg.mpr (sqrt_le_sqrt b.le))
      (sub_le_sub (sqrt_le_sqrt r) le_rfl) 2).trans ((jointPoint hq m p i k).trans e₀))

end SpatialBarrier.Entry

end

