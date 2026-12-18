module

public import SpatialRelaxation.SelectorPlateau

/- Adapted from Spatial.Parts 13–17 of spatial-global-attractor (Apache-2.0).
The plateau estimate only needs the uniform ceiling for means in the tube. -/
@[expose] public section

/-! ### EntryPlateauRate (Part17) -/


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


def PlateauRate (q M : S → ℝ) (κ s : ℝ) (a : Fin n → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (b : (S → ℝ) → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ ε > (0:ℝ),
    ∀ δ > (0:ℝ), δ ≤ ε → δ ≤ 1 →
      let f := fun i v => (D.raw i v).kernel D.T G I δ
      ∀ m, (∀ i, 0 < m i) → N.SameClass m q → Tube A (2*κ) ε m →
        ∀ v, (∀ i j, 0 < v i j) → Plateau A M κ s v → joint N q m v ≤ ε →
          orbit (drift N a f b) v ≤ C*joint N q m v

variable {D} {κ s : ℝ} {q M₀ : S → ℝ} {a : Fin n → ℝ}
    {I : Finset (Fin n)} {b : (S → ℝ) → ℝ}

omit [∀ a, DecidableEq (ι a)] in
theorem PlateauRate.endpoint (h : PlateauRate D q M₀ κ s a G I b)
    (hq : N.Balanced q) (ap : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    (kp : 0 < κ) (sp : 0 < s)
    (ub : ∀ i, 1/(2*κ) < M₀ i)
    {L M : ℝ} (lp : 0 ≤ L) (mp : 0 ≤ M)
    (upper : ∀ δ > (0:ℝ), δ ≤ 1 → ∀ l,
      ∀ x : Fin n → S → ℝ, (∀ i j, 0 < x i j) →
        fderiv ℝ (fun y => (D.raw l y).kernel D.T G I δ) x (N.field ∘ x)
          ≤ L*(1+|log δ|))
    (corr : ∀ x, (∀ i, 0 < x i) →
      fderiv ℝ b x (N.field x) ≤ M*(1+N.dissipation x q)) :
    ∃ t > (0:ℝ), EndpointRate D q (2*κ) t a G I b := by
  obtain ⟨r,rp,z⟩ := plateauRadius (A := A) (n := n) hq kp sp ub
  obtain ⟨C,cp,ε,ep,u⟩ := h
  let t := min ε r
  have tp : 0 < t := lt_min ep rp
  let Λ := ∀ i, (e i).val
  let B := (∑ _i : Λ, L) + M
  have bp : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => lp) mp
  let W := max C (B*(t⁻¹+1))
  have wp : 0 ≤ W := cp.trans (le_max_left _ _)
  refine ⟨t,tp,W,wp,ε,ep,?_⟩
  intro δ dp du one f m p cl h v pv
  have j (v : Fin n → S → ℝ) (p : ∀ i j, 0 < v i j) : 0 ≤ joint N q m v :=
    Finset.sum_nonneg fun i _ => add_nonneg (N.entropyPositive hq.1 (p i))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let T := 1+|log δ|
  have to₁ : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have tn := zero_le_one.trans to₁
  by_cases y : joint N q m v ≤ t
  · have w (b) (x : t ≤ b) : Tube A (2*κ) b m := ⟨h.1.trans_le x,h.2⟩
    have a₀ := z m p cl (w _ (min_le_right _ _)) v pv (y.trans (min_le_right _ _))
    exact (u δ dp du one m p cl.1 (w _ (min_le_left _ _)) v pv a₀
      (y.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_mul_of_one_le_right wp to₁)) (j v pv))
  have large : 1+joint N q m v ≤ (t⁻¹+1)*joint N q m v := by
    rw [add_mul,one_mul]
    exact add_le_add (by rw [inv_mul_eq_div]; exact (one_le_div tp).mpr (le_of_not_ge y)) le_rfl
  refine (orbitBound (N := N) (q := q) (m := m) (R := B*T) (h := drift N a f b)
    ?_ v pv).trans ?_
  · intro w pw
    unfold drift assemble B
    rw [add_mul,add_mul,Finset.sum_mul]
    refine add_le_add ((Finset.sum_le_sum fun i _ => upper δ dp one i w pw).trans
      (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => mul_nonneg lp tn)
        (le_add_of_nonneg_right (j w pw)))) ?_
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((corr _ (pw i)).trans
        (mul_le_mul (le_mul_of_one_le_right mp to₁)
          (add_le_add le_rfl (jointCoordinate hq m w pw i))
          (add_nonneg zero_le_one (N.entropyPositive hq.1 (pw i))) (mul_nonneg mp tn))) (ap i)).trans_eq ?_
    rw [← Finset.sum_mul,mass,one_mul]
  refine (mul_le_mul_of_nonneg_left large (mul_nonneg bp tn)).trans ?_
  rw [← mul_assoc,mul_right_comm B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) tn) (j v pv)

end SpatialBarrier.Entry

end


/-! ### EntrySlotLoss (Part17) -/


section

open Real Set Filter Topology SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)


variable {L X H M : ℝ}

noncomputable def highBudget (L : ℝ) :=
  2*|∑ i, (14 + ∑ j : N.capableRow A F (e k), donorFactor (D.T i) L ⟨k,j⟩)|

theorem slotLoss (g : ValidPrice G L X H M)
    (dp : 0 < δ) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D.T i).K j)
    (a : Active D.T G I (D.raw l u)) (b : ProfileBounds D.T (D.raw l u))
    (s : ∀ i, (D.T i).Threshold G I L X H (D.raw l u).total)
    (slot : ∀ i (j : PatchColumns N A F e), (D.T i).slot j = j.1)
    (don : ∀ i (j : PatchColumns N A F e), D.donor i j = j.2.val)
    (pp : 0 < D.prob k (u k) (l k))
    {C : ℝ} (cp : 0 ≤ C) (v : S → ℝ) (loss : ∀ i ∈ A, -v i ≤ C*(u k i)) :
    -D.slotDrift u G I δ k l a.pos v ≤ D.highBudget k L*C := by
  classical
  let P := D.raw l u
  let R := P.total*(-log P.total)
  let W := outerWeight δ (P.mean D.T G I)
  let Z := ∑ i, (14 + ∑ j : N.capableRow A F (e k), donorFactor (D.T i) L ⟨k,j⟩)
  let y := v (l k).val.val/D.prob k (u k) (l k)
  let z := fun i => a.sel i k * y +
    ∑ j : N.capableRow A F (e k), a.don i ⟨k,j⟩ * v j.val
  have eq : D.slotDrift u G I δ k l a.pos v = W*∑ i, P.p i*z i := by
    unfold slotDrift slopeAt response memberInput
    rw [translateZero,add_zero]
    change -deriv (outer δ ∘ P.slice D.T G I k) (P.x k) * y + _ = _
    rw [a.sliceRate g dp]
    simp only [z,P,W,a.donBase g,mul_add,Finset.sum_add_distrib,
      mul_assoc,Finset.sum_mul]
  have rp : 0 ≤ R := mul_nonneg a.tp.le (zero_le_one.trans a.late.le)
  have wp : 0 ≤ W := (outerBounds dp a.value).1.le
  have yl : -y ≤ C*P.x k := by
    unfold y
    rw [← neg_div]
    exact (div_le_div_of_nonneg_right (loss _ (l k).val.property) pp.le).trans_eq
      (by rw [mul_div_assoc]; rfl)
  have u₀ : -(∑ i, P.p i*z i) ≤ Z*C*R := by
    unfold Z
    rw [← Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have m := a.ownRates g hp kp b.cov s i k
    have p := (Finset.single_le_sum (fun j _ => b.prob j) (Finset.mem_univ i)).trans_eq b.mass
    have l₀ : -z i ≤ (14 + ∑ j : N.capableRow A F (e k), donorFactor (D.T i) L ⟨k,j⟩)*C*R := by
      unfold z
      rw [neg_add,add_mul,add_mul,← Finset.sum_neg_distrib,Finset.sum_mul,Finset.sum_mul]
      refine add_le_add (scalarLoss m.2.1.1 m.2.1.2 cp yl) (Finset.sum_le_sum fun j _ => ?_)
      have mem : j.val ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp j.property).1).1
      refine scalarLoss (m.2.2 ⟨k,j⟩).1 (m.2.2 ⟨k,j⟩).2 cp ?_
      simp only [raw,slot,don]
      exact loss _ mem
    have bp : 0 ≤ 14 + ∑ j : N.capableRow A F (e k), donorFactor (D.T i) L ⟨k,j⟩ := by
      refine add_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
      unfold donorFactor
      exact mul_nonneg ((D.T i).wp _) (mul_nonneg
        (mul_nonneg (by norm_num) (donorSizePos _ _).le) (by linarith [g.lp]))
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left l₀ (b.prob i)).trans
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg bp cp) rp) p)
  rw [eq,← mul_neg]
  refine (mul_le_mul_of_nonneg_left (u₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) cp) rp)) wp).trans ?_
  change W*(|Z| *C*R) ≤ 2*|Z| *C
  have y₀ : W*R ≤ 2 := a.outerCap g hp kp b s k dp
  linarith only [mul_le_mul_of_nonneg_left y₀ (mul_nonneg (abs_nonneg Z) cp)]

end SpatialBarrier.Network.Selection

end


/-! ### EntryHighLoss (Part17) -/


section

open Real Set Filter
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] (N : Network S E)

theorem highLoss (A : Finset S) (M : S → ℝ) :
    ∃ C ≥ (0:ℝ), ∀ u, (∀ i, 0 < u i) → (∀ i, i ∉ A → u i ≤ M i) →
    missing A u ≤ 1 → ∀ i ∈ A, -N.signedPart A ∅ u i ≤ C*missing A u*u i := by
  classical
  let b := fun e i => |N.flux (residentPart A M) e| * (N.src e i:ℝ)
  let d := fun r => ∑ e ∈ N.linkHigh A r, ∑ i, b e i
  have bp (e i) : 0 ≤ b e i := by unfold b; positivity
  refine ⟨∑ r : N.highClasses A, d (highRoot r),
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => bp _ _),?_⟩
  intro u p ub one i hi
  have t (j) (hj : j ∈ A) : u j ≤ missing A u :=
    Finset.single_le_sum (fun k _ => (p k).le) hj
  have tp := (p i).trans_le (t i hi)
  simp only [signedPart,Finset.notMem_empty,ite_false,d,upperDrift,← Finset.sum_neg_distrib,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun e he => ?_
  have hp := (Finset.mem_filter.mp he).2.2
  have a := (N.fluxPos p e).le
  rw [← Finset.sum_mul,← Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (s := Finset.univ) (fun j _ => bp e j) (Finset.mem_univ i)) tp.le) (p i).le)
  rw [mul_sub,neg_sub]
  refine (sub_le_self _ (mul_nonneg a (Nat.cast_nonneg _))).trans ?_
  by_cases m : N.src e i = 0
  · simp [b,m]
  have v := spareFactor p (fun j hj => (t j hj).trans one) t hp hi (Nat.pos_of_ne_zero m)
  have w := (residentMono N e (fun j _ => p j) ub).trans (le_abs_self _)
  have y : N.flux u e ≤ |N.flux (residentPart A M) e| *(u i*missing A u) := by
    rw [← N.factorFlux A e u]
    exact (mul_le_mul_of_nonneg_left v (N.fluxPos (residentPos A (fun j _ => p j)) e).le).trans
      (mul_le_mul_of_nonneg_right w (mul_nonneg (p i).le tp.le))
  exact (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (N.src e i))).trans_eq (by unfold b; ring)

end SpatialBarrier.Entry

end


/-! ### ChartBridgePatchSum (Part17) -/


section

open Real
namespace SpatialBarrier.Frame

theorem patchSum {A : Type*} [Fintype A] {W U K v r V B : ℝ}
    (w : 0 ≤ W) (wu : W*U ≤ 2)
    (kp : 0 ≤ K) (rp : 0 ≤ r) (p : A → ℝ) (f : A → ℝ)
    (z : ∑ i, p i = 0) (m : ∀ i, |p i| ≤ V*v)
    (e : ∀ i, |f i - B| ≤ K*r*U) :
    |W*∑ i, p i*f i| ≤ Fintype.card A*(2*V*K)*v*r := by
  have eq : ∑ i, p i*f i = ∑ i, p i*(f i-B) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,z,zero_mul,sub_zero]
  rw [eq,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [mul_assoc (Fintype.card A : ℝ),mul_assoc (Fintype.card A : ℝ),
    ← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  have d := (abs_nonneg _).trans (m i)
  rw [abs_mul,abs_of_nonneg w,abs_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (m i) (e i) (abs_nonneg _) d) w).trans
  linarith only [mul_le_mul_of_nonneg_right wu (mul_nonneg d (mul_nonneg kp rp))]

end SpatialBarrier.Frame

end


/-! ### ChartBridgeRetain (Part17) -/


section

open Filter Topology Set Real MeasureTheory ProbabilityTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {a t r C L D M : ℝ} {G : (Fin n → ℝ) → ℝ}
    (S : ScaleData n ι) (h : ι → ℝ)

noncomputable def retained (j : Fin n) :=
  S.x j + ∑ i, S.w i * if j = S.slot i then h i else 0

def Retains (a R : ℝ) : Prop :=
  ∀ i, 0 ≤ h i ∧ h i ≤ min (fullCap (S.B i) (S.b i) a) (S.K i*S.x (S.slot i)*a) ∧
    fullCap (S.B i) (S.b i) a - h i ≤ R

theorem retainLower (p : 0 < a) (z : S.Retains h a C) (m : ι → ℕ) (j : Fin n) :
    S.retained h j ≤ countInput (S.credit a j) (fun i => S.K i*a)
      (fun i => S.P i*a) S.w m (S.x j) := by
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (S.wp i))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (mul_pos (S.pp i) p).le))
  unfold credit
  split
  next eq =>
    rw [eq,mul_right_comm]
    exact (z i).2.1
  exact le_min le_rfl (mul_nonneg (mul_nonneg (S.kp i) p.le) (S.pos j).le)

theorem retainAverage (p : 0 < a) (z : S.Retains h a C)
    (rp : 0 < r) (ru : r ≤ 1) (lp : 0 ≤ L) (g : RayControl G L D)
    (bound : ∀ v, 0 ≤ G v ∧ G v ≤ M) :
    G (S.retained h) ≤ S.average G a ∧ S.average G a - G (S.retained h) ≤
      (L+3-2*log r)*((∑ i, S.w i)*C+n*r^2) := by
  let Y := sampledPoint (S.credit a) (fun i => S.K i*a) (fun i => S.P i*a) S.w S.x
  let μ := Measure.pi (fun i => poissonMeasure (S.r a i))
  have e (i) : (S.r a i : ℝ) = S.w i*(S.P i*a) := by
    rw [← mul_assoc]
    exact Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (S.wp i) (S.pp i).le) p.le)
  have mean (j) := countInputMean (S.credit a j) (fun i => S.K i*a)
    (fun i => S.P i*a) S.w (S.r a) (fun i => mul_pos (S.pp i) p) e (S.x j)
  have pos : S.retained h ∈ positiveCone (Fin n) := by
    intro j
    refine add_pos_of_pos_of_nonneg (S.pos j) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (S.wp i) ?_)
    split
    · exact (z i).1
    exact le_rfl
  have low : ∀ᵐ m ∂μ, S.retained h ≤ Y m :=
    Eventually.of_forall (S.retainLower h p z)
  obtain ⟨_,l,u⟩ := g.averageExcess bound pos Y (fun j => (mean j).1) low
    (pow_pos rp 2) (pow_le_one₀ rp.le ru)
  have eq (j) : (∫ m, Y m j ∂μ) - S.retained h j =
      ∑ i, S.w i * (S.credit a j i - if j = S.slot i then h i else 0) := by
    have q : (∫ m, Y m j ∂μ) = _ := (mean j).2
    rw [q,retained,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have gap : (∑ j, ((∫ m, Y m j ∂μ)-S.retained h j)) ≤ (∑ i, S.w i)*C := by
    simp_rw [eq]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_eq_single_of_mem (S.slot i) (Finset.mem_univ _) (fun j _ b => by simp [credit,b])]
    simp only [credit,ite_true]
    exact mul_le_mul_of_nonneg_left (z i).2.2 (S.wp i)
  rw [log_pow,Nat.cast_ofNat] at u
  have y := u.trans (mul_le_mul_of_nonneg_left (add_le_add gap le_rfl)
    (by linarith [log_nonpos rp.le ru]))
  simp only [Y,S.sampleEq p] at l y
  exact ⟨l,y⟩

end SpatialBarrier.Frame.ScaleData

end


/-! ### ChartBridgeRetainScale (Part17) -/


section

open Real
namespace SpatialBarrier.Frame

variable {t r L B : ℝ}

theorem retainScale (rp : 0 < r) (u : r ≤ t) (late : 1 ≤ -log t) :
    r*(-log r) ≤ t*(-log t) := by
  have tp := rp.trans_le u
  have p := Real.log_le_sub_one_of_pos (div_pos tp rp)
  rw [Real.log_div tp.ne' rp.ne'] at p
  have a := mul_le_mul_of_nonneg_right p rp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ rp.ne'] at a
  linarith only [a,mul_le_mul_of_nonneg_left late (sub_nonneg.mpr u)]

theorem retainFactor (rp : 0 < r) (u : r ≤ t) (late : 1 ≤ -log t)
    (lp : 0 ≤ L) (bp : 0 ≤ B) (n : ℕ) :
    (L+3-2*log r)*(B*r^2+n*r^2)+4*(-log t)*(B*r^2) ≤
      ((L+5)*(B+n)+4*B)*r*(t*(-log t)) := by
  have z := retainScale rp u late
  have y := u.trans (le_mul_of_one_le_right (rp.le.trans u) late)
  have h : r*(L+3-2*log r) ≤ (L+5)*(t*(-log t)) := by
    linarith only [z,mul_le_mul_of_nonneg_left y (show 0 ≤ L+3 by positivity)]
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ r*(B+n) by positivity)
  have b := mul_le_mul_of_nonneg_left u
    (show 0 ≤ 4*(-log t)*(B*r) by have p := zero_le_one.trans late; positivity)
  linarith only [a,b]

end SpatialBarrier.Frame

end


/-! ### ChartBridgeRetainedValue (Part17) -/


section

open Filter Topology Set Real MeasureTheory ProbabilityTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {a t r C L D M : ℝ} {G : (Fin n → ℝ) → ℝ}
    (S : ScaleData n ι) (h : ι → ℝ)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {H B : ℝ}

noncomputable def retainBase (I : Finset (Fin n)) :=
  (∑ k ∈ I, S.x k) + ∑ i ∈ Finset.univ.filter (fun i => S.slot i ∈ I), S.w i*h i

theorem retainBonus (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (tp : 0 < t) (I : Finset (Fin n))
    (cp : 0 ≤ C) (w : ∀ x ∈ scaleWindow, S.Retains h (x*t) C) :
    S.retainBase h I ≤ S.controlled I ν t ∧
    S.controlled I ν t - S.retainBase h I ≤ (∑ i, S.w i)*C := by
  have b (i) : h i ≤ capAverage ν (S.B i) (S.b i) t ∧
      capAverage ν (S.B i) (S.b i) t - h i ≤ C := by
    have c : Continuous (fullCap (S.B i) (S.b i)) := by unfold fullCap; fun_prop
    have hi := windowInt supp tp c.continuousOn (mem_of_mem_nhds (bandMem tp))
    have l := integral_mono_ae (integrable_const (h i)) hi (supp.mono fun x hx =>
      (w x hx i).2.1.trans (min_le_left _ _))
    have u := integral_mono_ae hi (integrable_const (C + h i)) (supp.mono fun x hx =>
      sub_le_iff_le_add.mp (w x hx i).2.2)
    simp only [integral_const,probReal_univ,one_smul] at l u
    exact ⟨l,sub_le_iff_le_add.mpr u⟩
  unfold retainBase controlled
  refine ⟨add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (b i).1 (S.wp i)),?_⟩
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.filter (fun i => S.slot i ∈ I)))
    (fun i _ _ => mul_nonneg (S.wp i) cp))
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (b i).2 (S.wp i)

noncomputable def retainValue (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (t : ℝ) :=
  G (S.retained h) + 4*(-log t)*S.retainBase h I

theorem retainNumerator (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow)
    (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (rp : 0 < r) (u : r ≤ t) (tu : t ≤ 1) (late : 1 ≤ -log t)
    (cp : 0 ≤ C) (bp : 0 ≤ B) (mass : (∑ i, S.w i)*C ≤ B)
    (w : ∀ x ∈ scaleWindow, S.Retains h (x*t) (C*r^2)) :
    |S.numerator G I ν t - S.retainValue h G I t| ≤
      ((L+5)*(B+n)+4*B)*r*(t*(-log t)) := by
  have tp := rp.trans_le u
  have lp := zero_le_one.trans late
  have b (v) := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  have hi := windowInt supp tp (S.continuousScale tp g.ray.1 b) (mem_of_mem_nhds (bandMem tp))
  have s (x) (hx : x ∈ scaleWindow) :=
    S.retainAverage h (tp.trans (windowScale tp hx (mem_of_mem_nhds (bandMem tp))).1)
      (w x hx) rp (u.trans tu) g.lp g.ray g.bound
  have l := integral_mono_ae (integrable_const (G (S.retained h))) hi (supp.mono fun x hx =>
    (s x hx).1)
  let R := (L+3-2*log r)*((∑ i, S.w i)*(C*r^2)+n*r^2)
  have y := integral_mono_ae hi (integrable_const (R + G (S.retained h))) (supp.mono fun x hx =>
    sub_le_iff_le_add.mp (s x hx).2)
  simp only [integral_const,probReal_univ,one_smul] at l y
  obtain ⟨base,q⟩ := S.retainBonus h supp tp I (by positivity) w
  have p : 0 ≤ 4*(-log t) := by positivity
  have m : (∑ i, S.w i)*(C*r^2) ≤ B*r^2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right mass (sq_nonneg _)
  unfold numerator retainValue averagedPrice
  rw [abs_of_nonneg (sub_nonneg.mpr (add_le_add l (mul_le_mul_of_nonneg_left base p))),
    add_sub_add_comm,← mul_sub]
  apply le_trans _ (retainFactor rp u late g.lp bp n)
  refine add_le_add ((sub_le_iff_le_add.mpr y).trans ?_)
    (mul_le_mul_of_nonneg_left (q.trans m) p)
  exact mul_le_mul_of_nonneg_left (add_le_add m le_rfl)
    (by linarith only [g.lp,log_nonpos rp.le (u.trans tu)])

end SpatialBarrier.Frame.ScaleData

end


/-! ### ChartBridgeThreshold (Part17) -/


section

open Filter Topology Set Real MeasureTheory ProbabilityTheory
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {a t r C L D M : ℝ} {G : (Fin n → ℝ) → ℝ}
    (S : ScaleData n ι) (h : ι → ℝ)

variable {J : ℝ}

omit [Fintype ι] in
theorem retainNone (p : 0 < a) (au : a ≤ 2*t) (big : ∀ i, 4*S.B i ≤ C) :
    S.Retains 0 a (C*t^2) := by
  intro i
  have bp := (S.kp i).trans (S.big i).le
  refine ⟨le_rfl,le_min (le_min (S.bp i) (mul_nonneg bp (sq_nonneg _)))
    (mul_nonneg (mul_nonneg (S.kp i) (S.pos _).le) p.le),?_⟩
  rw [Pi.zero_apply,sub_zero]
  refine (min_le_right _ _).trans ?_
  calc
    _ ≤ S.B i * (2*t)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le au 2) bp
    _ = 4*S.B i*t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (big i) (sq_nonneg _)

noncomputable def keep (b : ι → ℝ) (C J : ℝ) (i : ι) :=
  if b i ≤ C*J then 0 else b i

omit [Fintype ι] in
theorem retainSmall (p : 0 < a) (au : a ≤ 2*t) (big : ∀ i, 4*S.B i ≤ C)
    (x : ∀ i, S.x (S.slot i) ≤ a) (cp : 0 ≤ C) (jp : 0 ≤ J)
    (live : ∀ i, 0 < S.j a i → S.b i ≤ C*J) :
    S.Retains (keep S.b C J) a (C*(min t (√J))^2) := by
  intro i
  unfold keep
  split
  next b =>
    obtain ⟨_,s,h⟩ := S.retainNone p au big i
    refine ⟨le_rfl,s,?_⟩
    rcases le_total t (√J) with l|l
    · rw [min_eq_left l]
      exact h
    rw [min_eq_right l,sq_sqrt jp,sub_zero]
    exact (min_le_left _ _).trans b
  next b =>
    have hi : S.K i*S.x (S.slot i)*a < S.B i*a^2 := by
      rw [sq,← mul_assoc]
      exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left (x i) (S.kp i)).trans_lt
        (mul_lt_mul_of_pos_right (S.big i) p)) p
    have lo : S.b i ≤ S.K i*S.x (S.slot i)*a := by
      by_contra! q
      have f : S.K i*S.x (S.slot i)*a < fullCap (S.B i) (S.b i) a := lt_min q hi
      exact b (live i (div_pos (sub_pos.mpr ((min_le_right _ _).trans_lt f))
        (mul_pos (S.pp i) p)))
    rw [fullCap,min_eq_left (lo.trans hi.le),min_eq_left lo,sub_self]
    exact ⟨S.bp i,le_rfl,mul_nonneg cp (sq_nonneg _)⟩

end SpatialBarrier.Frame.ScaleData

end


/-! ### ChartBridgePatchError (Part17) -/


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

variable {I : Finset (Fin n)} {δ C V z y : ℝ}

def PatchData.ColumnSize (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ a i, 4*(d.template e kp big pp a).B i ≤ C

noncomputable def PatchData.patchFactor (X C V : ℝ) :=
  let W := (Fintype.card (PatchColumns N A F e) : ℝ)*d.ceiling*C
  (Fintype.card (Fin n → β) : ℝ)*(2*V*((X+5)*(W+n)+4*W))

def PatchData.PatchEstimate (χ : (S → ℝ) → ℝ) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (k : Fin n) (l : ∀ j, (e j).val)
    (δ X C V y z : ℝ) (h : PatchColumns N A F e → ℝ) : Prop :=
    let T := d.selection e p r kp big pp χ
    let f := T.raw l u
    let v := flow T l 1 u (Pi.single k (N.field (u k)))
    ∀ ac : Active T.T G I f,
    outerWeight δ (f.mean T.T G I)*(f.total*(-log f.total)) ≤ 2 →
    (∀ a, |v.p a| ≤ V*y) → 0 < z → z ≤ f.total →
    (∀ a x, x ∈ scaleWindow →
      (f.atPoint T.T ac.pos a).Retains h (x*f.total) (C*z^2)) →
    |T.slotPatch u G I δ k l| ≤ d.patchFactor e X C V*y*z

set_option maxHeartbeats 650000 in
theorem PatchData.patchError
    (g : ValidPrice G X D H Z) (dp : 0 < δ) (cp : 0 ≤ C)
    (reg : (d.selection e p r kp big pp χ).Regular U)
    (hu : u ∈ interior (region n U))
    (k : Fin n) (l : ∀ j, (e j).val)
    (h : PatchColumns N A F e → ℝ) :
    d.PatchEstimate e p r kp big pp χ u G I k l δ X C V y z h := by
  unfold PatchEstimate
  intro T f v ac cap vel zp zu good
  have site : ∀ j, u j ∈ U := interior_subset hu
  have m := T.patchMass l u (fun j => (reg.patch _ (site j)).2.1)
  obtain ⟨a₀⟩ : Nonempty (Fin n → β) := by
    by_contra b
    let : IsEmpty (Fin n → β) := not_nonempty_iff.mp b
    simp at m
  let W := (Fintype.card (PatchColumns N A F e) : ℝ)*d.ceiling*C
  let K₀ := (X+5)*(W+n)+4*W
  have wp : 0 ≤ W := by have := d.cp; unfold W; positivity
  have kval : 0 ≤ K₀ := by have := g.lp; unfold K₀; positivity
  let A₀ := f.atPoint T.T ac.pos a₀
  refine patchSum (B := A₀.retainValue h G I f.total) (outerBounds dp ac.value).1.le
    cap kval zp.le v.p (f.amount T.T G I)
    (patchStationary T l reg hu (Pi.single k (N.field (u k)))) vel ?_
  intro a
  let S := f.atPoint T.T ac.pos a
  have upper : ∑ i, S.w i ≤ Fintype.card (PatchColumns N A F e)*d.ceiling := by
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => (reg.yield a i _ (site _)).2
  have tu : f.total ≤ 1 := by linarith only [ac.small]
  exact S.retainNumerator h doubleSupport g I zp zu tu ac.late.le cp wp
    (mul_le_mul_of_nonneg_right upper cp) (good a)

end SpatialBarrier.Network

end


/-! ### ChartBridgePatchOuter (Part17) -/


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

variable {I : Finset (Fin n)} {δ C V J : ℝ}

theorem PatchData.columnSizeLate :
    ∀ᶠ C in atTop, d.ColumnSize e kp big pp C :=
  (eventually_ge_atTop 0).and (eventually_all.mpr fun a => eventually_all.mpr fun i =>
    eventually_ge_atTop (4*(d.template e kp big pp a).B i))

theorem PatchData.patchFactorPos (xp : 0 ≤ X) (cp : 0 ≤ C) (vp : 0 ≤ V) :
    0 ≤ d.patchFactor e X C V := by
  have := d.cp
  unfold patchFactor
  dsimp only
  positivity

def PatchData.ExteriorPatch (χ : (S → ℝ) → ℝ) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (k : Fin n) (l : ∀ j, (e j).val)
    (δ X C V : ℝ) : Prop :=
    let T := d.selection e p r kp big pp χ
    let f := T.raw l u
    let v := flow T l 1 u (Pi.single k (N.field (u k)))
    Active T.T G I f →
    outerWeight δ (f.mean T.T G I)*(f.total*(-log f.total)) ≤ 2 →
    (∀ a, |v.p a| ≤ V) →
    |T.slotPatch u G I δ k l| ≤ d.patchFactor e X C V*f.total

theorem PatchData.patchExterior
    (g : ValidPrice G X D H Z) (dp : 0 < δ) (size : d.ColumnSize e kp big pp C)
    (reg : (d.selection e p r kp big pp χ).Regular U)
    (hu : u ∈ interior (region n U))
    (k : Fin n) (l : ∀ j, (e j).val) :
    d.ExteriorPatch e p r kp big pp χ u G I k l δ X C V := by
  unfold ExteriorPatch
  intro T f v ac cap vel
  have b := d.patchError e p r kp big pp (y := 1) (V := V) (I := I) g dp size.1 reg hu k l 0
    ac cap (fun a => by rw [mul_one]; exact vel a) ac.tp le_rfl
  rw [mul_one] at b
  refine b ?_
  intro a x hx
  have u := windowScale ac.tp hx (mem_of_mem_nhds (bandMem ac.tp))
  exact (f.atPoint T.T ac.pos a).retainNone (ac.tp.trans u.1) u.2.le (size.2 a)

def PatchData.PrimaryPatch (χ : (S → ℝ) → ℝ) (u : Fin n → S → ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (k : Fin n) (l : ∀ j, (e j).val)
    (δ X C V J : ℝ) : Prop :=
    let T := d.selection e p r kp big pp χ
    let f := T.raw l u
    let v := flow T l 1 u (Pi.single k (N.field (u k)))
    ∀ ac : Active T.T G I f,
    outerWeight δ (f.mean T.T G I)*(f.total*(-log f.total)) ≤ 2 →
    (∀ a, |v.p a| ≤ V*√J) →
    (∀ a x, x ∈ scaleWindow → ∀ i,
      0 < (f.atPoint T.T ac.pos a).j (x*f.total) i → f.b a i ≤ C*J) →
    |T.slotPatch u G I δ k l| ≤ d.patchFactor e X C V*J

set_option maxHeartbeats 650000 in
theorem PatchData.patchPrimary
    (g : ValidPrice G X D H Z) (dp : 0 < δ) (size : d.ColumnSize e kp big pp C)
    (reg : (d.selection e p r kp big pp χ).Regular U)
    (hu : u ∈ interior (region n U))
    (k : Fin n) (l : ∀ j, (e j).val) (jp : 0 ≤ J) (vp : 0 ≤ V) :
    d.PrimaryPatch e p r kp big pp χ u G I k l δ X C V J := by
  unfold PrimaryPatch
  intro T f v ac cap vel live
  rcases jp.eq_or_lt with h|jpos
  · have s (a) : v.p a = 0 := abs_nonpos_iff.mp (by simpa [← h] using! vel a)
    change |outerWeight δ (f.mean T.T G I) * ∑ a, v.p a * f.amount T.T G I a| ≤ _
    simp [s,← h]
  let b := fun i : PatchColumns N A F e => u i.1 i.2.val
  have y := d.patchError e p r kp big pp g dp size.1 reg hu k l (ScaleData.keep b C J)
    ac cap vel (lt_min ac.tp (sqrt_pos_of_pos jpos)) (min_le_left _ _)
  have m : 0 ≤ d.patchFactor e X C V := d.patchFactorPos e g.lp size.1 vp
  refine le_trans (y ?_) ?_
  · intro a x hx
    let S := f.atPoint T.T ac.pos a
    have w := windowScale ac.tp hx (mem_of_mem_nhds (bandMem ac.tp))
    refine S.retainSmall (ac.tp.trans w.1) w.2.le (size.2 a) ?_ size.1 jp (live a x hx)
    intro i
    exact (Finset.single_le_sum (f := f.x) (fun k _ => (ac.pos.xp k).le)
      (Finset.mem_univ (S.slot i))).trans w.1.le
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg m (sqrt_nonneg J))).trans
  rw [mul_assoc,← sq,sq_sqrt jp]

end SpatialBarrier.Network

end


/-! ### EntryExterior (Part17) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {L X H Z Y : ℝ}

theorem PatchData.exterior (g : ValidPrice G L X H Z) (hp : 0 ≤ H)
    (h : N.Balanced q) (reg : (d.selection e p r kp big pp χ).Regular U)
    (c : IsCompact U) (yp : 0 ≤ Y) :
    let D := d.selection e p r kp big pp χ
    ∃ C ≥ (0:ℝ), ∀ u ∈ interior (region n U), (∀ i j, 0 < u i j) →
      (∀ i j, j ∉ A → u i j ≤ M j) → ∀ z, joint N q z u ≤ 1 →
      (∀ i, missing A (u i) ≤ 1) → (∀ i, missing A (u i) ≤ Y*joint N q z u) →
      ∀ l, (D.raw l u).total ≤ Y*joint N q z u → ∀ k I, ∀ δ > (0:ℝ),
        ∀ a : Active D.T G I (D.raw l u), ProfileBounds D.T (D.raw l u) →
          (∀ i, (D.T i).Threshold G I L X H (D.raw l u).total) →
          -(D.slotDrift u G I δ k l a.pos (N.signedPart A ∅ (u k)) +
            D.slotExtra u G I δ k l) ≤ C*joint N q z u := by
  intro D
  obtain ⟨V,vp,vel⟩ := slotMotion D h reg c
  obtain ⟨W,wp,loss⟩ := highLoss N A M
  obtain ⟨C,size⟩ := (d.columnSizeLate e kp big pp).exists
  let R := ∑ i, 2*|(D.T i).weightRate V L X|
  let T := d.patchFactor e L C V
  let B₀ := ∑ k, D.highBudget k L
  have rp : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
  have tp : 0 ≤ T := d.patchFactorPos e g.lp size.1 vp
  have b₀ (k) : 0 ≤ D.highBudget k L := by unfold Selection.highBudget; positivity
  have bp : 0 ≤ B₀ := Finset.sum_nonneg fun k _ => b₀ k
  refine ⟨(B₀*W+(R+T))*Y,by positivity,?_⟩
  intro u hu pu ub z j one tiny l small k I δ dp a b s
  have x : u ∈ region n U := interior_subset hu
  obtain ⟨a₁,a₂⟩ := vel l k u x pu
  have cap : V*√(N.dissipation (u k) q) ≤ V :=
    mul_le_of_le_one_right vp (sqrt_le_one.mpr ((jointCoordinate h z u pu k).trans j))
  have kw := d.kpos e kp big pp
  have t : |D.slotPatch u G I δ k l| ≤ T*(D.raw l u).total :=
    d.patchExterior e p r kp big pp g dp size reg hu k l a (a.outerCap g hp kw b s k dp)
      (fun i => (a₁ i).trans cap)
  have r₁ : |D.slotResident u G I δ k l| ≤ R*(D.raw l u).total :=
    a.weightBound g hp kw b s k dp vp _ (fun i j => (a₂ i j).trans cap)
  have mi : 0 ≤ missing A (u k) := Finset.sum_nonneg fun j _ => (pu k j).le
  have y := D.slotLoss u G I δ k l g dp hp kw a b s (fun _ _ => rfl) (fun _ _ => rfl)
    (reg.share k _ (x k) (l k)).1 (mul_nonneg wp mi) _ (loss _ (pu k) (ub k) (one k))
  have w := y.trans (mul_le_mul
    (show D.highBudget k L ≤ B₀ from Finset.single_le_sum (fun i _ => b₀ i) (Finset.mem_univ k))
    (mul_le_mul_of_nonneg_left (tiny k) wp) (mul_nonneg wp mi) bp)
  rw [Selection.slotExtra]
  linarith only [w, (neg_le_abs _).trans (r₁.trans (mul_le_mul_of_nonneg_left small rp)),
    (neg_le_abs _).trans (t.trans (mul_le_mul_of_nonneg_left small tp))]

end SpatialBarrier.Network

end

