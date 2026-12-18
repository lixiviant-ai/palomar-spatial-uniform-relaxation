module

public import SpatialRelaxation.SelectorOscillation

/- Adapted from Spatial.Parts 12–16 of spatial-global-attractor (Apache-2.0).
Finite-dimensional estimates for the signed multipoint reaction. -/
@[expose] public section

/-! ### TraceHighEstimate (Part14) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.linkFieldEstimate (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ) (k : F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, ∀ m : ℝ,
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i ∈ A, u i ≤ 1) →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A u) a ≤ m) →
      |N.linkField A r F u M n k| ≤ C * √(N.dissipation u q) * √m := by
  obtain ⟨B,bp,bd⟩ := linkCompact c U compact pos ub q r n k
  obtain ⟨R,rp,src⟩ := h.linkCap N.src lp mp r
  obtain ⟨T,tp,dst⟩ := h.linkCap N.dst lp mp r
  let K := √(B*(4*(R+T)))
  have kp : 0 ≤ K := sqrt_nonneg _
  refine ⟨B+K,add_nonneg bp kp,?_⟩
  intro u b m up l sm max
  obtain ⟨major,cost⟩ := bd u b
  have dp := N.entropyPositive h.1 up
  have a := max r (memLinkage.mpr .refl) high
  have mp' : 0 ≤ m := by
    refine (monomialPos ?_ _).le.trans a
    intro i
    by_cases t : i ∈ A <;> simp [missingPart,t,up i]
  rw [mul_assoc]
  rcases le_total m (N.dissipation u q) with le|le
  · have w : m ≤ √(N.dissipation u q) * √m := by
      exact (mul_self_sqrt mp').symm.trans_le
        (mul_le_mul_of_nonneg_right (sqrt_le_sqrt le) (sqrt_nonneg m))
    exact (N.linkMajorBound A r F u M n k up max).trans (mul_le_mul
      (major.trans (le_add_of_nonneg_right kp)) w mp' (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left bp)
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  have small (e) (e' : N.linked A r (projection A (N.src e))) :
      monomial (u/q) (N.src e) ≤ (R+T)*m ∧ monomial (u/q) (N.dst e) ≤ (R+T)*m := by
    exact ⟨(src u m up l (ub u b) sm le a e e').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right tp) mp'),
      (dst u m up l (ub u b) sm le a e (e'.tail ⟨e,rfl,rfl⟩)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left rp) mp')⟩
  have sq := h.linkFieldSquare fam c cut s high free up (ub u b) n k (R := (R+T)*m) (by positivity) small
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt dp,sq_sqrt mp']
  unfold K
  rw [sq_sqrt (by positivity : 0 ≤ B*(4*(R+T)))]
  refine (sq.trans (mul_le_mul_of_nonneg_right cost (by positivity))).trans_eq ?_
  ring

end SpatialBarrier.Network

end


/-! ### TraceHighJump (Part14) -/


section

open Real MeasureTheory Set SpatialBarrier.Frame
open scoped NNReal
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype ι]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ} {m : ℕ}

theorem Balanced.jumpLink (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ) (k : F)
    {G : (Fin m → ℝ) → ℝ} {X D P B : ℝ} (g : ValidPrice G X D P B) :
    ∃ ε C R : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ R ∧ ∀ u ∈ U, ∀ (T J Z H : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i ∈ A, u i ≤ T) →
      0 ≤ T → T ≤ ε → N.dissipation u q ≤ J → 0 ≤ H →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T < monomial (missingPart A u) a ∧
        Z ≤ H * monomial (missingPart A u) a ∧ monomial (missingPart A u) a ≤ Z) →
      ∀ (x : Fin m → ℝ) (i : Fin m) (slot : ι → Fin m) (v : ι → ℝ≥0)
        (j : ι → ℝ) (W K : ℝ), x ∈ positiveCone (Fin m) → (∀ l, 0 ≤ j l) →
      (∃ a ∈ k.val, u a.val ≤ x i) → 0 ≤ W → R ≤ K → √(H*C) ≤ K → W*T ≤ K →
      (∑ l, (v l : ℝ)) ≤ K^2*T → (∑ l, (v l : ℝ)*j l) ≤ K^2*J →
      |W*N.linkField A r F u M n k*((∫ b, ScaleData.slopeField G i
        (jumpPoint x slot 0 j b) ∂countsLaw v) - ScaleData.slopeField G i x)| ≤ 2*D*m*K^5*J := by
  obtain ⟨ε,C,ep,cp,t⟩ := h.linkMember fam c cut s high lp mp
  obtain ⟨R,rp,lw⟩ := h.linkFieldEstimate fam c cut s high free lp mp U compact pos ub n k
  refine ⟨min ε 1,C,R,lt_min ep one_pos,cp,rp,?_⟩
  intro u b T J Z H up l tube tp sm paid hp large x i slot v j W K xp jp rep wp rk hk
    small events cost
  have kp := rp.trans rk
  have dp := (N.entropyPositive h.1 up).trans paid
  by_cases z : N.linkField A r F u M n k = 0
  · rw [z,mul_zero,zero_mul,abs_zero]
    have p := g.dp
    positivity
  obtain ⟨a,m',y⟩ := rep
  have floor := (t u T J Z H up l (ub u b) tube tp (sm.trans (min_le_left _ _)) paid hp
    (fun w q' d => ⟨(large w q' d).1,(large w q' d).2.1⟩)
    u (pos u b) (ub u b) n k z a m' 1 (x i) one_pos le_rfl (by simpa using! y)).2.2
  have rate := lw u b Z up l (fun e m => (tube e m).trans (sm.trans (min_le_right _ _)))
    (fun w q' d => (large w q' d).2.2)
  refine g.exactJumpLoss x slot v j xp jp i tp dp kp wp small events cost
    (floor.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sqrt_nonneg _))
      (sqrt_nonneg _))) (rate.trans ?_)
  rw [mul_right_comm K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul rk (sqrt_le_sqrt paid) (sqrt_nonneg _) kp)
    (sqrt_nonneg _)

end SpatialBarrier.Network

end


/-! ### TraceHighPhysical (Part14) -/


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

theorem Balanced.physicalJump (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (s : ∀ i, i ∉ A → y i = 0) (high : 2 ≤ ∑ i ∈ A, y i)
    (free : ∀ x, N.linked A y x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ) (i : Fin m)
    {G : (Fin m → ℝ) → ℝ} {X D V B : ℝ} (g : ValidPrice G X D V B) :
    ∃ ε C R : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ R ∧
      ∀ H A' : ℝ, 0 ≤ H → 0 ≤ A' → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J Z W : ℝ),
      N.LinkDraw e o p r U q L M n u P a T J → 0 ≤ T → T ≤ ε →
      (∀ j, R*T ≤ P.K j*a) → (∀ j, P.P j ≤ A') → a ≤ A'*T → 0 ≤ W → W*T ≤ A' →
      (∀ x ∈ N.linkage A y, 2 ≤ ∑ l ∈ A, x l →
        C*J*T < monomial (missingPart A (u i)) x ∧
        Z ≤ H * monomial (missingPart A (u i)) x ∧ monomial (missingPart A (u i)) x ≤ Z) →
      |W*N.linkField A y F (u i) M n (e i)*((∫ b, ScaleData.slopeField G i
        (jumpPoint P.x P.slot (P.z a) (P.j a) b) ∂countsLaw (P.r a)) -
        ScaleData.slopeField G i (P.anchorInput a))| ≤ K*J := by
  obtain ⟨ε,C,D',ep,cp,dp,t⟩ := h.jumpLink (ι := ι) fam c cut s high free lp mp U
    compact pos ub n (e i) g
  obtain ⟨δ,R,δp,rp,w⟩ := h.liveDraw (o := o) (r := r) (U := U) (n := n) fam pick lp mp
  obtain ⟨B',_,weight⟩ := yieldRootBox c compact pos ub mp n
  refine ⟨min ε δ,C,R,lt_min ep δp,cp,rp,?_⟩
  intro H A' hp ap
  let S' := Fintype.card ι * B'^2 * max (A'^2) R
  let K := max (max D' (√(H*C))) (max A' (√S'))
  have l : D' ≤ K := le_max_of_le_left (le_max_left _ _)
  have m' : √(H*C) ≤ K := le_max_of_le_left (le_max_right _ _)
  have b : A' ≤ K := le_max_of_le_right (le_max_left _ _)
  have k : √S' ≤ K := le_max_of_le_right (le_max_right _ _)
  have kp := dp.trans l
  have d := g.dp
  refine ⟨2*D*m*K^5,by positivity,?_⟩
  intro u P a T J Z W f tp sm cap amp scale wp wt big
  have jp := (N.entropyPositive h.1 (f.pos i)).trans (f.paid i)
  have active := w u P a T J f tp (sm.trans (min_le_right _ _)) jp cap
  have weights (j) : √(P.w j) ≤ B' := by
    rw [f.rate j]
    exact (weight _ _ (f.donor j) _ (f.loc _)).1
  obtain ⟨p',h',b'⟩ := scaleCost P f.scale jp tp rp ap active weights amp scale
    (sqrt_le_iff.mp k).2
  have xp : P.anchorInput a ∈ positiveCone (Fin m) :=
    fun j => (P.pos j).trans_le (P.anchorLower f.scale j)
  obtain ⟨j,mj,hj⟩ := f.base fam pick i
  have eq (z : ι → ℕ) : jumpPoint (P.anchorInput a) P.slot 0 (P.j a) z =
      jumpPoint P.x P.slot (P.z a) (P.j a) z := by
    simpa only [add_zero] using! P.anchorJump a 0 z
  simp_rw [← eq]
  exact t _ (f.loc i) T J Z H (f.pos i) (f.lower i) (f.tube i) tp
    (sm.trans (min_le_left _ _)) (f.paid i) hp big _ i P.slot _ _ W K xp p'
    ⟨j,mj,hj.trans (P.anchorLower f.scale i)⟩ wp l m' (wt.trans b) h' b'

end SpatialBarrier.Network

end


/-! ### TraceHighRows (Part14) -/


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

noncomputable def countSlope (P : ScaleData m ι) (G : (Fin m → ℝ) → ℝ) (a : ℝ)
    (i : Fin m) := ∫ b, ScaleData.slopeField G i
      (jumpPoint P.x P.slot (P.z a) (P.j a) b) ∂countsLaw (P.r a)

theorem Balanced.physicalRows (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (s : ∀ i, i ∉ A → y i = 0) (high : 2 ≤ ∑ i ∈ A, y i)
    (free : ∀ x, N.linked A y x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ)
    {G : (Fin m → ℝ) → ℝ} {X D V B : ℝ} (g : ValidPrice G X D V B) :
    ∃ ε C R : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 ≤ R ∧
      ∀ H A' : ℝ, 0 ≤ H → 0 ≤ A' → ∃ K : Fin m → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J Z W : ℝ),
      N.LinkDraw e o p r U q L M n u P a T J → 0 ≤ T → T ≤ ε → 0 ≤ J →
      (∀ j, R*T ≤ P.K j*a) → (∀ j, P.P j ≤ A') → a ≤ A'*T → 0 ≤ W → W*T ≤ A' →
      ∀ i, (∀ x ∈ N.linkage A y, 2 ≤ ∑ l ∈ A, x l →
        C*J*T < monomial (missingPart A (u i)) x ∧
        Z ≤ H * monomial (missingPart A (u i)) x ∧ monomial (missingPart A (u i)) x ≤ Z) →
      |(W*countSlope P G a i - W*ScaleData.slopeField G i (P.anchorInput a))*
        N.linkField A y F (u i) M n (e i)| ≤ K i*J := by
  choose ε C R ep cp rp z using fun i => h.physicalJump (o := o) (r := r)
    fam pick c cut s high free lp mp compact pos ub n i g
  obtain ⟨δ,dp,small⟩ := Frame.commonSmall ε ep
  have p (i) := zero_le_one.trans (cp i)
  refine ⟨δ,1+∑ i, C i,∑ i, R i,dp,le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => p i),Finset.sum_nonneg fun i _ => rp i,?_⟩
  intro H A' hp ap
  choose K kp t using fun i => z i H A' hp ap
  refine ⟨K,kp,?_⟩
  intro u P a T J Z W d tp sm jp cap amp scale wp wt i large
  have rk : R i ≤ ∑ j, R j := Finset.single_le_sum (fun j _ => rp j) (Finset.mem_univ i)
  have ck : C i ≤ 1+∑ j, C j := (Finset.single_le_sum (fun j _ => p j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have x := t i u P a T J Z W d tp (sm.trans (small i).le)
    (fun j => (mul_le_mul_of_nonneg_right rk tp).trans (cap j)) amp scale wp wt
    (fun l b h => ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ck jp) tp).trans_lt
      (large l b h).1,(large l b h).2⟩)
  rw [← mul_sub,mul_right_comm]
  exact x

end SpatialBarrier.Network

end


/-! ### TraceHighSelected (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

theorem Balanced.selectedDraw (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
    ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J : ℝ),
    N.LinkDraw e o p r U q L M n u P a T J → T ≤ ε → ∀ i,
      |√(P.x i) - √(groupTotal A (e i).val (u i))| ≤ K*√J := by
  classical
  let X := Σ i, ↥(e i).val
  choose d C dp cp g using fun v : X => h.physicalRoot (pick v.1)
    (fam.1 _ (e v.1).property) lp mp U compact pos (r v.1) v.2
  obtain ⟨ε,ep,t⟩ := Frame.commonSmall d dp
  refine ⟨ε,∑ v, C v,ep,Finset.sum_nonneg fun v _ => cp v,?_⟩
  intro u P a T J w sm i
  obtain ⟨j,b⟩ := w.member i
  let x : X := ⟨i,j⟩
  rw [b]
  exact (g x _ (w.loc i) (w.pos i) (w.lower i) (w.upper i)
    (fun l m' => (w.tube i l m').trans (sm.trans (t x).le))).trans
    (mul_le_mul (Finset.single_le_sum (fun v _ => cp v) (Finset.mem_univ x))
      (sqrt_le_sqrt (w.paid i)) (sqrt_nonneg _) (Finset.sum_nonneg fun v _ => cp v))

omit [Fintype S] [DecidableEq S] in
theorem drawTotal {B : Finset A} {x y : S → ℝ} (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (dist : ∀ i, |√(x i)-√(y i)| ≤ √J) :
    |√(groupTotal A B x)-√(groupTotal A B y)| ≤ (Fintype.card ↥B : ℝ)*√J := by
  refine (rootSum Finset.univ (fun i : B => x i.val.val) (fun i => y i.val.val)
    (fun _ => (xp _).le) (fun _ => (yp _).le)).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
    Finset.sum_le_sum (s := Finset.univ) (fun i : B => fun _ => dist i.val.val)

end SpatialBarrier.Network

end


/-! ### AnchorDistance (Part14) -/


section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S T : ScaleData n ι) {a b J : ℝ}

omit [Fintype ι] in
theorem capRoot (p : 0 < a) (x : ∀ i, S.x (S.slot i) ≤ a) (i : ι)
    (active : 0 < S.j a i → S.b i ≤ J) :
    |√(S.z a i)-√(S.w i*S.b i)| ≤ √(S.w i)*√J := by
  have wp := S.wp i
  have l := S.kp i
  have hi : S.K i*S.x (S.slot i)*a < S.B i*a^2 := by
    rw [sq,← mul_assoc]
    exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left (x i) l).trans_lt
      (mul_lt_mul_of_pos_right (S.big i) p)) p
  rw [← sqrt_mul wp]
  rcases le_or_gt (S.b i) (S.K i*S.x (S.slot i)*a) with e|e
  · have eq : S.z a i = S.w i*S.b i := by
      change S.w i * min (min (S.b i) (S.B i*a^2)) (S.K i*S.x (S.slot i)*a) = _
      rw [min_eq_left (e.trans hi.le),min_eq_left e]
    rw [eq,sub_self,abs_zero]
    exact sqrt_nonneg _
  have f : S.K i*S.x (S.slot i)*a < fullCap (S.B i) (S.b i) a := lt_min e hi
  have pos : 0 < S.j a i :=
    div_pos (sub_pos.mpr ((min_le_right _ _).trans_lt f)) (mul_pos (S.pp i) p)
  have eq : S.z a i = S.w i*(S.K i*S.x (S.slot i)*a) :=
    congrArg (S.w i * ·) (min_eq_right f.le)
  rw [eq,abs_of_nonpos (sub_nonpos.mpr (sqrt_le_sqrt (mul_le_mul_of_nonneg_left e.le wp)))]
  linarith [sqrt_le_sqrt (mul_le_mul_of_nonneg_left (active pos) wp),
    sqrt_nonneg (S.w i*(S.K i*S.x (S.slot i)*a))]

theorem anchorDistance (pa : 0 < a) (pb : 0 < b) (slots : S.slot = T.slot) (k : Fin n) :
    |√(S.anchorInput a k)-√(T.anchorInput b k)| ≤
      |√(S.x k)-√(T.x k)|+∑ i, |√(S.z a i)-√(T.z b i)| := by
  have pos (U : ScaleData n ι) (t : ℝ) (p : 0 < t) (i : ι) :
      0 ≤ U.z t i * ((Pi.single (T.slot i) 1 : Fin n → ℝ) k) := by
    refine mul_nonneg (mul_nonneg (U.wp _) (le_min
      (le_min (U.bp i) (mul_nonneg ((U.kp i).trans (U.big i).le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (U.kp _) (U.pos _).le) p.le))) ?_
    rw [Pi.single_apply]
    split <;> norm_num
  simp only [anchorInput,jumpPoint,Pi.add_apply,Pi.zero_apply,Nat.cast_zero,zero_mul,add_zero,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,slots]
  refine (rootAddition (S.pos k).le (T.pos k).le
    (Finset.sum_nonneg fun i _ => pos S a pa i)
    (Finset.sum_nonneg fun i _ => pos T b pb i)).trans (add_le_add le_rfl ?_)
  refine (rootSum _ _ _ (pos S a pa) (pos T b pb)).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.single_apply]
  split <;> simp [abs_nonneg]

end SpatialBarrier.Frame.ScaleData

end


/-! ### UncappedDistance (Part14) -/


section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] (S T : ScaleData n ι) {a b J K : ℝ}

theorem uncappedDistance (pa : 0 < a) (pb : 0 < b) (slots : S.slot = T.slot)
    (sx : ∀ i, S.x (S.slot i) ≤ a) (tx : ∀ i, T.x (T.slot i) ≤ b)
    (kp : 0 ≤ K)
    (sa : ∀ i, 0 < S.j a i → S.b i ≤ J) (ta : ∀ i, 0 < T.j b i → T.b i ≤ J)
    (sw : ∀ i, √(S.w i) ≤ K) (tw : ∀ i, √(T.w i) ≤ K)
    (tb : ∀ i, T.b i ≤ 1)
    (diff : ∀ i, |√(S.w i)-√(T.w i)| ≤ K*√J)
    (mass : ∀ i, |√(S.b i)-√(T.b i)| ≤ K*√J)
    (sel : ∀ k, |√(S.x k)-√(T.x k)| ≤ K*√J) (k : Fin n) :
    |√(S.anchorInput a k)-√(T.anchorInput b k)| ≤
      (K+Fintype.card ι*(3*K+K^2))*√J := by
  have z (i) : |√(S.z a i)-√(T.z b i)| ≤ (3*K+K^2)*√J := by
    have r := sqrt_nonneg J
    have s := (S.capRoot pa sx i (sa i)).trans (mul_le_mul_of_nonneg_right (sw i) r)
    have t := (T.capRoot pb tx i (ta i)).trans (mul_le_mul_of_nonneg_right (tw i) r)
    rw [sqrt_mul (S.wp i)] at s
    rw [sqrt_mul (T.wp i)] at t
    have u : √(T.b i) ≤ 1 := by simpa using! sqrt_le_sqrt (tb i)
    have v := (mul_le_mul_of_nonneg_left (mass i) (sqrt_nonneg (S.w i))).trans
      (mul_le_mul_of_nonneg_right (sw i) (mul_nonneg kp r))
    have w := (mul_le_of_le_one_right (abs_nonneg (√(S.w i)-√(T.w i))) u).trans (diff i)
    rw [← abs_of_nonneg (sqrt_nonneg (S.w i)),← abs_mul,mul_sub] at v
    rw [← abs_of_nonneg (sqrt_nonneg (T.b i)),← abs_mul,sub_mul] at w
    obtain ⟨s₁,s₂⟩ := abs_le.mp s
    obtain ⟨t₁,t₂⟩ := abs_le.mp t
    obtain ⟨u₁,u₂⟩ := abs_le.mp v
    obtain ⟨v₁,v₂⟩ := abs_le.mp w
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (S.anchorDistance T pa pb slots k).trans ?_
  refine (add_le_add (sel k) (Finset.sum_le_sum fun i _ => z i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end SpatialBarrier.Frame.ScaleData

end


/-! ### TraceHighVariation (Part14) -/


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

theorem Balanced.drawVariation (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ) :
    ∃ ε R K : ℝ, 0 < ε ∧ 0 ≤ R ∧ 0 ≤ K ∧
    ∀ (u v : Fin m → S → ℝ) (P Q : ScaleData m ι) (a b T J : ℝ),
    N.LinkDraw e o p r U q L M n u P a T J →
    N.LinkDraw e o p r U q L M n v Q b T J →
    P.slot = Q.slot → 0 ≤ T → T ≤ ε → 0 ≤ J →
    (∀ i, R*T ≤ P.K i*a) → (∀ i, R*T ≤ Q.K i*b) →
    (∀ i j, |√(u i j)-√(v i j)| ≤ √J) →
    ∀ i, |√(P.anchorInput a i)-√(Q.anchorInput b i)| ≤ K*√J := by
  obtain ⟨ε,R,ep,rp,w⟩ := h.liveDraw (o := o) (r := r) (U := U) (n := n) fam pick lp mp
  obtain ⟨δ,D,δp,_,z⟩ := h.selectedDraw (o := o) (r := r) (n := n) fam pick lp mp compact pos
  obtain ⟨B,_,weight⟩ := yieldRootBox c compact pos ub mp n
  let d := ∑ i, (Fintype.card ↥(e i).val : ℝ)
  let K := max (max 1 B) (D+d+D)
  have ok : 1 ≤ K := le_max_of_le_left (le_max_left _ _)
  have wk : B ≤ K := le_max_of_le_left (le_max_right _ _)
  have hk : D+d+D ≤ K := le_max_right _ _
  have kp := zero_le_one.trans ok
  refine ⟨min (min ε δ) 1,R,(K+Fintype.card ι*(3*K+K^2))*√(R+1),
    lt_min (lt_min ep δp) one_pos,rp,by positivity,?_⟩
  intro u v P Q a b T J f g slots tp sm jp cap cap' dist i
  have ep' := (sm.trans (min_le_left _ _)).trans (min_le_left _ _)
  have δp' := (sm.trans (min_le_left _ _)).trans (min_le_right _ _)
  have aux (x : ℝ) (t : x ≤ R*J) : x ≤ (R+1)*J :=
    t.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) jp)
  have rj : √J ≤ √((R+1)*J) :=
    sqrt_le_sqrt (le_mul_of_one_le_left jp (by linarith only [rp]))
  rw [mul_assoc,← sqrt_mul (show 0 ≤ R+1 by positivity)]
  refine P.uncappedDistance Q f.scale g.scale slots (fun j => f.short _) (fun j => g.short _)
    kp (fun j t => aux _ (w _ _ _ _ _ f tp ep' jp cap j t))
    (fun j t => aux _ (w _ _ _ _ _ g tp ep' jp cap' j t)) ?_ ?_ ?_ ?_ ?_ ?_ i
  · intro j
    rw [f.rate]
    exact (weight _ _ (f.donor j) _ (f.loc _)).1.trans wk
  · intro j
    rw [g.rate]
    exact (weight _ _ (g.donor j) _ (g.loc _)).1.trans wk
  · intro j
    rw [g.amount]
    exact (g.tube _ _ (Finset.mem_filter.mp (g.row j).1).1).trans (sm.trans (min_le_right _ _))
  · intro j
    rw [f.rate,g.rate,slots]
    exact ((weight _ _ (g.donor j) _ (f.loc _)).2 _ (g.loc _) J (f.pos _) (g.pos _)
      (dist _)).trans (mul_le_mul wk rj (sqrt_nonneg _) kp)
  · intro j
    rw [f.amount,g.amount,slots]
    exact (dist _ _).trans (rj.trans (le_mul_of_one_le_left (sqrt_nonneg _) ok))
  intro j
  have card : (Fintype.card ↥(e j).val : ℝ) ≤ d :=
    Finset.single_le_sum (f := fun l => (Fintype.card ↥(e l).val : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
  have x := z _ _ _ _ _ f δp' j
  have y := z _ _ _ _ _ g δp' j
  rw [abs_sub_comm] at y
  have u' := (drawTotal (B := (e j).val) (f.pos j) (g.pos j) (dist j)).trans
    (mul_le_mul_of_nonneg_right card (sqrt_nonneg _))
  refine (abs_sub_le _ _ _).trans ((add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add x u')) y).trans ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul hk rj (sqrt_nonneg _) kp

end SpatialBarrier.Network

end


/-! ### TraceHighLoss (Part14) -/


section

open Equiv MeasureTheory Filter
namespace SpatialBarrier.Network

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem priceLossAverage (μ : Perm (Fin m) → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
    (p q : Perm (Fin m) → Ω → Fin m → ℝ) (r : Fin m → Fin m → ℝ) (D : Fin m → ℝ)
    (ip : ∀ σ i, Integrable (fun x => p σ x i) (μ σ))
    (iq : ∀ σ i, Integrable (fun x => q σ x i) (μ σ))
    (cost : ∀ σ i, ∀ᵐ x ∂μ σ, |(q σ x i-p σ x i)*r (σ i) i| ≤ D i) :
    (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x, ∑ i, p σ x i*r (σ i) i ∂μ σ) ≤
    (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x, ∑ i, q σ x i*r (σ i) i ∂μ σ) +
      ∑ i, D i := by
  let w := FinLaw.uniform (Perm (Fin m))
  have a (σ : Perm (Fin m)) : (∫ x, ∑ i, p σ x i*r (σ i) i ∂μ σ) ≤
      (∫ x, ∑ i, q σ x i*r (σ i) i ∂μ σ) + ∑ i, D i := by
    rw [integral_finsetSum _ (fun i _ => (ip σ i).mul_const _),
      integral_finsetSum _ (fun i _ => (iq σ i).mul_const _),← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have t : ∀ᵐ x ∂μ σ, p σ x i*r (σ i) i ≤ q σ x i*r (σ i) i + D i := by
      filter_upwards [cost σ i] with x hx
      linarith only [(abs_le.mp hx).1]
    have l := integral_mono_ae ((ip σ i).mul_const _)
      (((iq σ i).mul_const _).add (integrable_const _)) t
    simp only [Pi.add_apply] at l
    rw [integral_add ((iq σ i).mul_const _) (integrable_const _)] at l
    simpa using! l
  have t := w.mono a
  rw [w.add,w.const] at t
  exact t

end SpatialBarrier.Network

end


/-! ### TraceHighCount (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

open Equiv MeasureTheory Filter
variable [Fintype ι] {y : S → ℕ} {Ω : Type*} [MeasurableSpace Ω]

structure DrawScale (P : ScaleData m ι) (a W T R A' : ℝ) (s : ι → Fin m) : Prop where
  slots : P.slot = s
  cap : ∀ j, R*T ≤ P.K j*a
  amp : ∀ j, P.P j ≤ A'
  scale : a ≤ A'*T
  wp : 0 ≤ W
  wt : W*T ≤ A'
  budget : (∑ i, P.w i*(P.K i*a)) ≤ 1
  upper : ∀ i, 2*P.x i ≤ T

variable [Nonempty (Fin m)]

set_option maxHeartbeats 450000 in
theorem Balanced.assignedCount (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (s : ∀ i, i ∉ A → y i = 0) (high : 2 ≤ ∑ i ∈ A, y i)
    (free : ∀ x, N.linked A y x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ) :
    ∃ B C R Q : ℝ, 1 ≤ C ∧ 0 ≤ R ∧ 0 ≤ Q ∧
    ∀ (G : (Fin m → ℝ) → ℝ) (X D V U' : ℝ), ValidPrice G X D V U' →
    ∃ ε C' R' : ℝ, 0 < ε ∧ C ≤ C' ∧ 0 ≤ R' ∧
    ∀ H A' : ℝ, 0 < H → 0 ≤ A' → ∃ M' : ℝ, 0 ≤ M' ∧
    ∀ (u : Fin m → S → ℝ) (T J Z : ℝ) (P : Finset (S → ℕ))
      (μ : Perm (Fin m) → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
      (s₀ : ι → Fin m) (S' : Perm (Fin m) → Ω → ScaleData m ι)
      (a W : Perm (Fin m) → Ω → ℝ) (K W₀ Aw Bw : ℝ),
      0 < T → T ≤ ε → Z ≤ T → T ≤ 1 → 0 ≤ J →
      (∀ x ∈ N.linkage A y, 2 ≤ ∑ i ∈ A, x i → ∀ j,
        C'*J*T < monomial (missingPart A (u j)) x ∧ monomial (missingPart A (u j)) x ≤ Z ∧
        Z ≤ H * monomial (missingPart A (u j)) x) →
      (∀ j l i, |√(u j i)-√(u l i)| ≤ √J) → N.linkage A y ⊆ P →
      (∀ σ i, Integrable (fun x => W σ x *
        ScaleData.slopeField G i ((S' σ x).anchorInput (a σ x))) (μ σ)) →
      (∀ σ i, Integrable (fun x => W σ x * countSlope (S' σ x) G (a σ x) i) (μ σ)) →
      (∀ σ : Perm (Fin m), ∀ᵐ x ∂μ σ, N.LinkDraw e o p r U q L M n (u ∘ σ) (S' σ x) (a σ x) T J ∧
        DrawScale (S' σ x) (a σ x) (W σ x) T R' A' s₀ ∧
        N.GapTest A F Y ((S' σ x).anchorInput (a σ x) ∘ e.symm)
          (groupGradient e G ((S' σ x).anchorInput (a σ x))) B ∧
        LinkTest P Y ((S' σ x).anchorInput (a σ x) ∘ e.symm)
          (groupGradient e G ((S' σ x).anchorInput (a σ x))) B) →
      0 < Z → 1 ≤ log (H*C*T/Z) → 1 ≤ -log T → √Z ≤ K*T →
      0 ≤ K → 0 ≤ W₀ → W₀*(T*(-log T)) ≤ 1 →
      0 ≤ Aw → R ≤ Bw → X+1 ≤ Bw → 2*D*m*Q*√(H*C) ≤ Bw →
      (∀ σ τ, ∀ᵐ x ∂μ σ, ∀ᵐ w ∂μ τ, |W σ x-W τ w| ≤ Aw*W₀*√(J/T) ∧ |W τ w| ≤ Aw*W₀) →
      0 ≤ (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x,
        ∑ i, W σ x * countSlope (S' σ x) G (a σ x) i *
          N.linkField A y F (u (σ i)) M n (e i) ∂μ σ) + M'*J +
        m*(Aw*Bw*Bw*(K*(1+|log (H*C)|)+3)*J) := by
  classical
  obtain ⟨V₀,vp,rep⟩ := drawRepresentative (o := o) (r := r) (n := n) fam pick compact pos
  obtain ⟨B,ε,C,R,ep,cp,rp,base⟩ := h.assignedLink (Ω := Ω) fam c leaf cut s high lp mp
    U compact pos ub vp e n
  obtain ⟨δ,L',Q,dp,l'p,qp,variation⟩ := h.drawVariation (o := o) (r := r)
    fam pick c lp mp compact pos ub n
  refine ⟨B,C,R,Q,cp,rp,qp,?_⟩
  intro G X D V U' g
  obtain ⟨η,C₁,R₁,ηp,_,_,paid⟩ := h.physicalRows (o := o) (r := r)
    fam pick c cut s high free lp mp compact pos ub n g
  refine ⟨min (min ε δ) η,max C C₁,max L' R₁,lt_min (lt_min ep dp) ηp,
    le_max_left _ _,l'p.trans (le_max_left _ _),?_⟩
  intro H A' hp ap
  obtain ⟨k,kp,t⟩ := paid H A' hp.le ap
  refine ⟨∑ i, k i,Finset.sum_nonneg fun i _ => kp i,?_⟩
  intro u T J Z P μ inst s₀ S' a W K W₀ Aw Bw tp sm zt tu jp big dist sub ip iq data
    zp lg late hz k' wp cover aw osc price gradient diff
  let z (σ : Perm (Fin m)) (x : Ω) := (S' σ x).anchorInput (a σ x)
  let rate (j i : Fin m) := N.linkField A y F (u j) M n (e i)
  have cut' (d : ℝ) (dd : d ≤ max C C₁) (x) (m' : x ∈ N.linkage A y)
      (h' : 2 ≤ ∑ l ∈ A, x l) (j) : d*J*T < monomial (missingPart A (u j)) x :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dd jp) tp.le).trans_lt
      (big x m' h' j).1
  have cap (d : ℝ) (dd : d ≤ max L' R₁) (σ : Perm (Fin m)) (x : Ω)
      (f : DrawScale (S' σ x) (a σ x) (W σ x) T (max L' R₁) A' s₀) (i) :
      d*T ≤ (S' σ x).K i * a σ x :=
    (mul_le_mul_of_nonneg_right dd tp.le).trans (f.cap i)
  have loss := priceLossAverage μ (fun σ x i => W σ x * ScaleData.slopeField G i (z σ x))
    (fun σ x i => W σ x * countSlope (S' σ x) G (a σ x) i) rate (fun i => k i * J) ip iq
  have step : (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x,
      ∑ i, W σ x * ScaleData.slopeField G i (z σ x) * rate (σ i) i ∂μ σ) ≤
      (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x,
      ∑ i, W σ x * countSlope (S' σ x) G (a σ x) i * rate (σ i) i ∂μ σ) + (∑ i, k i)*J := by
    rw [Finset.sum_mul]
    apply loss
    intro σ i
    filter_upwards [data σ] with x hx
    obtain ⟨f,d,_⟩ := hx
    exact t _ _ _ _ _ Z _ f tp.le (sm.trans (min_le_right _ _)) jp
      (cap R₁ (le_max_right _ _) σ x d) d.amp d.scale d.wp d.wt i
      (fun l b h' => ⟨cut' C₁ (le_max_right _ _) l b h' (σ i),(big l b h' (σ i)).2.2,
        (big l b h' (σ i)).2.1⟩)
  refine le_trans ?_ (add_le_add step le_rfl)
  obtain ⟨x,d,_⟩ := (data (Equiv.refl (Fin m))).exists
  refine base u T J Z G P μ z W D X V U' H K Q W₀ Aw Bw g d.loc d.pos d.lower d.tube tp
    ((sm.trans (min_le_left _ _)).trans (min_le_left _ _)) zt tu d.paid
    (fun l b h' j => ⟨cut' C (le_max_left _ _) l b h' j,(big l b h' j).2⟩)
    dist sub ip ?_ zp hp lg late hz k' wp cover aw osc price gradient ?_
  · intro σ
    filter_upwards [data σ] with w hw
    obtain ⟨f,d',tests⟩ := hw
    obtain ⟨xp,xt,r'⟩ := rep q L M _ _ _ _ _ f jp d'.budget d'.upper
    exact ⟨d'.wp,xp,xt,fun j => r' _ (d.pos j) (fun i => dist j (σ i)),tests⟩
  intro σ τ
  filter_upwards [data σ,diff σ τ] with w hw dw
  filter_upwards [data τ,dw] with w' hw' dd
  obtain ⟨f,b,_⟩ := hw
  obtain ⟨f',b',_⟩ := hw'
  exact ⟨dd.1,dd.2,variation _ _ _ _ _ _ _ _ f f' (b.slots.trans b'.slots.symm) tp.le
    ((sm.trans (min_le_left _ _)).trans (min_le_right _ _)) jp
    (cap L' (le_max_left _ _) σ w b) (cap L' (le_max_left _ _) τ w' b')
    (fun i => dist (σ i) (τ i))⟩

end SpatialBarrier.Network

end


/-! ### TraceHighBand (Part14) -/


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
variable [Fintype ι] {t R H A' : ℝ}

structure DrawBand (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (o : ι → S) (p : ∀ i, E → ↥(e i).val) (r : ∀ i, ↥(e i).val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (u : Fin m → S → ℝ)
    (P : ScaleData m ι) (t T J R H A' : ℝ) : Prop where
  physical : N.LinkDraw e o p r U q L M n u P t T J
  mass : ∑ i, P.x i = t
  lower : T ≤ H*t
  upper : t ≤ H*T
  size : ∀ i, 2*P.x i ≤ T
  tuning : ∀ j, R*H ≤ P.K j
  cap : ∀ j, P.B j ≤ A'
  amp : ∀ j, P.P j ≤ A'

omit [Fintype ι] in
theorem DrawBand.atScale (d : N.DrawBand e o p r U q L M n u P t T J R H A')
    (rp : 0 ≤ R) (x : ℝ) (hx : x ∈ scaleWindow) :
    N.LinkDraw e o p r U q L M n u P (x*t) T J ∧
      (∀ i, R*T ≤ P.K i*(x*t)) ∧ x*t ≤ 2*t := by
  obtain ⟨l,b⟩ := windowScale d.physical.scale hx (mem_of_mem_nhds (bandMem d.physical.scale))
  refine ⟨{d.physical with scale := d.physical.scale.trans l, short := fun i => (d.physical.short i).trans l.le},?_,b.le⟩
  intro i
  refine (mul_le_mul_of_nonneg_left d.lower rp).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (d.tuning i) l.le d.physical.scale.le (P.kp i)

theorem DrawBand.credit (d : N.DrawBand e o p r U q L M n u P t T J R H A')
    {B : ℝ} (ap : 0 ≤ A') (w : ∑ i, P.w i ≤ B) :
    P.creditBound ≤ B*A'*4 ∧
      ∀ a : ℝ, 0 < a → a ≤ 2*t → ∑ i, P.w i*(P.K i*a) ≤ B*A'*(2*t) := by
  have b : ∑ i, P.w i*P.B i ≤ B*A' := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right w ap)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (d.cap i) (P.wp i)
  refine ⟨?_,?_⟩
  · rw [ScaleData.creditBound,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right b (by norm_num)
  intro a p' u'
  have h (i) : P.w i*(P.K i*a) = P.w i*P.K i*a := (mul_assoc _ _ _).symm
  simp_rw [h]
  rw [← Finset.sum_mul]
  have z : ∑ i, P.w i*P.K i ≤ B*A' :=
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P.big i).le (P.wp i)).trans b
  have bp := (Finset.sum_nonneg fun i _ => P.wp i).trans w
  exact mul_le_mul z u' p'.le (mul_nonneg bp ap)

theorem bandLog {t T H : ℝ} (p : 0 < t) (q : 0 < T) (hp : 1 ≤ H)
    (l : T ≤ H*t) (u : t ≤ H*T) (s : H^2*T ≤ 1) :
    -log t ≤ 2*(-log T) ∧ -log T ≤ 2*(-log t) := by
  have h := one_pos.trans_le hp
  have a : H*T ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : H ≤ H^2) q.le).trans s
  have b : T^2 ≤ t := by
    apply le_of_mul_le_mul_left _ h
    rw [sq,← mul_assoc]
    exact (mul_le_of_le_one_left q.le a).trans l
  have c : t^2 ≤ T := by
    refine (pow_le_pow_left₀ p.le u 2).trans ?_
    rw [mul_pow,sq T,← mul_assoc]
    exact mul_le_of_le_one_left q.le s
  have y := log_le_log (pow_pos q _) b
  have z := log_le_log (pow_pos p _) c
  rw [log_pow] at y z
  norm_num at y z
  constructor <;> linarith

end SpatialBarrier.Network

end


/-! ### OuterOscillation (Part14) -/


section

open Real
namespace SpatialBarrier

variable {x y T δ K : ℝ}

theorem weightCompare (r : 0 < δ) (xp : 0 < x) (yp : 0 < y)
    (k : 1 ≤ K) (le : y ≤ K*x) : outerWeight δ x ≤ K*outerWeight δ y := by
  have kp : 0 < K := one_pos.trans_le k
  have b : y+δ ≤ K*(x+δ) := by
    rw [mul_add]
    exact add_le_add le (le_mul_of_one_le_left r.le k)
  have h := mul_le_mul (sqrt_le_sqrt le) (sqrt_le_sqrt b) (sqrt_nonneg _) (sqrt_nonneg _)
  rw [sqrt_mul kp.le,sqrt_mul kp.le,mul_mul_mul_comm,Real.mul_self_sqrt kp.le] at h
  unfold outerWeight
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h

theorem weightRatio (r : 0 < δ) (xp : 0 < x) (tp : 0 < T) (k : 1 ≤ K)
    (le : T ≤ K*x) : outerWeight δ x / x ≤ K^2*(outerWeight δ T/T) := by
  rw [div_le_iff₀ xp]
  refine (weightCompare r xp tp k le).trans ?_
  have kp : 0 < K := one_pos.trans_le k
  have w := (outerBounds r tp).1
  calc
    _ = K*(outerWeight δ T/T)*T := by rw [mul_assoc,div_mul_cancel₀ _ tp.ne']
    _ ≤ K*(outerWeight δ T/T)*(K*x) := mul_le_mul_of_nonneg_left le (by positivity)
    _ = _ := by ring

theorem outerOscillation (r : 0 < δ) (xp : 0 < x) (yp : 0 < y) (tp : 0 < T)
    (k : 1 ≤ K) (lx : T ≤ K*x) (ly : T ≤ K*y) :
    |outerWeight δ x-outerWeight δ y| ≤ K^2*(outerWeight δ T/T)*|x-y| := by
  have one (a b : ℝ) (ap : 0 < a) (bp : 0 < b) (l : T ≤ K*a) :
      outerWeight δ a-outerWeight δ b ≤ K^2*(outerWeight δ T/T)*|a-b| := by
    have h : b ≤ (1+|a-b|/a)*a := by
      rw [add_mul,one_mul,div_mul_cancel₀ _ ap.ne']
      linarith [neg_le_abs (a-b)]
    have u := weightCompare r ap bp (le_add_of_nonneg_right
      (div_nonneg (abs_nonneg (a-b)) ap.le) : 1 ≤ 1+|a-b|/a) h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (weightRatio r ap tp k l) (abs_nonneg (a-b)))
    have t := weightCompare r bp ap le_rfl
    rcases le_total a b with e|e
    · have v := t (by simpa using! e)
      rw [one_mul] at v
      rw [add_mul,one_mul] at u
      refine le_trans (sub_le_iff_le_add'.mpr u) ?_
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm |a-b|]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right v (abs_nonneg _)) ap.le
    have v := weightCompare r ap bp le_rfl (by simpa using! e)
    rw [one_mul] at v
    have w := (outerBounds r ap).1
    exact (sub_nonpos.mpr v).trans (by positivity)
  rw [abs_le]
  exact ⟨by rw [abs_sub_comm x y]; linarith [one y x yp xp ly],one x y xp yp lx⟩

end SpatialBarrier

end


/-! ### PermutationOscillation (Part14) -/


section

open Real
namespace SpatialBarrier.FinLaw

variable {A B : Type*} [Fintype A] [Fintype B]

theorem avgDist (p : FinLaw A) (q : FinLaw B) (f : A → ℝ) (g : B → ℝ) {D : ℝ}
    (h : ∀ i j, |f i-g j| ≤ D) : |p.avg f-q.avg g| ≤ D := by
  have u (i) : f i ≤ q.avg g + D := by
    have z := q.mono (f := fun _ => f i) (g := fun j => g j+D)
      (fun j => by linarith [(abs_le.mp (h i j)).2])
    rwa [const,add,const] at z
  have v (i) : q.avg g ≤ f i+D := by
    have z := q.mono (f := g) (g := fun _ => f i+D)
      (fun j => by linarith [(abs_le.mp (h i j)).1])
    rwa [const] at z
  have a := p.mono (f := f) (g := fun _ => q.avg g+D) u
  have b := p.mono (f := fun _ => q.avg g) (g := fun i => f i+D) v
  rw [const] at a
  rw [const,add,const] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem permutationOscillation (p : FinLaw A) (q : FinLaw B) (f : A → ℝ) (g : B → ℝ)
    {K δ T C E : ℝ} (k : 1 ≤ K) (r : 0 < δ) (tp : 0 < T)
    (fp : ∀ i, 0 < f i) (gp : ∀ i, 0 < g i)
    (lf : ∀ i, T ≤ K*f i) (lg : ∀ i, T ≤ K*g i)
    (osc : ∀ i j, |f i-g j| ≤ C*T*√E) :
    |p.avg (fun i => outerWeight δ (f i))-q.avg (fun j => outerWeight δ (g j))| ≤
      (K^2*C)*outerWeight δ T*√E := by
  have w := (outerBounds r tp).1
  apply avgDist
  intro i j
  refine (outerOscillation r (fp i) (gp j) tp k (lf i) (lg j)).trans ?_
  refine (mul_le_mul_of_nonneg_left (osc i j) (by positivity :
    0 ≤ K^2*(outerWeight δ T/T))).trans_eq ?_
  field_simp

end SpatialBarrier.FinLaw

end


/-! ### TraceHighPatch (Part14) -/


section

open Real
namespace SpatialBarrier.Network

variable {α β : Type*} [Fintype α] [Fintype β]
    {δ T J K C : ℝ}

theorem patchWeight (p : FinLaw α) (f : α → ℝ) (dp : 0 < δ) (tp : 0 < T)
    (late : 1 ≤ -log T) (kp : 1 ≤ K) (low : ∀ i, T*(-log T) ≤ K*f i) :
    0 < p.avg f ∧ T*(-log T) ≤ K*p.avg f ∧
    0 < outerWeight δ (p.avg f) ∧ outerWeight δ (p.avg f) ≤ K*outerWeight δ (T*(-log T)) ∧
    outerWeight δ (p.avg f)*T ≤ K := by
  have k := one_pos.trans_le kp
  have lp := one_pos.trans_le late
  have t := mul_pos tp lp
  have l := p.mono (f := fun _ => T*(-log T)) (g := fun i => K*f i) low
  rw [p.const,p.mul] at l
  have x := pos_of_mul_pos_right (t.trans_le l) k.le
  have b := outerBounds dp x
  refine ⟨x,l,b.1,weightCompare dp x t kp l,?_⟩
  have d : T ≤ K*p.avg f := (le_mul_of_one_le_right tp.le late).trans l
  refine (mul_le_mul_of_nonneg_right b.2.1 tp.le).trans ?_
  rw [one_div,inv_mul_eq_div,div_le_iff₀ x]
  exact d

theorem patchWeightDist (p : FinLaw α) (q : FinLaw β) (f : α → ℝ) (g : β → ℝ)
    (dp : 0 < δ) (tp : 0 < T) (late : 1 ≤ -log T) (kp : 1 ≤ K)
    (low : ∀ i, T*(-log T) ≤ K*f i) (low' : ∀ i, T*(-log T) ≤ K*g i)
    (dist : ∀ i j, |f i-g j| ≤ C*(T*(-log T))*√(J/T)) :
    |outerWeight δ (p.avg f)-outerWeight δ (q.avg g)| ≤
      (K^2*C)*outerWeight δ (T*(-log T))*√(J/T) := by
  obtain ⟨xp,l,_⟩ := patchWeight p f dp tp late kp low
  obtain ⟨yp,l',_⟩ := patchWeight q g dp tp late kp low'
  have t := mul_pos tp (one_pos.trans_le late)
  have w := (outerBounds dp t).1
  refine (outerOscillation dp xp yp t kp l l').trans ?_
  refine (mul_le_mul_of_nonneg_left (p.avgDist q f g dist) (by positivity :
    0 ≤ K^2*(outerWeight δ (T*(-log T))/(T*(-log T))))).trans_eq ?_
  have lp := one_pos.trans_le late
  have ln : log T ≠ 0 := by linarith only [lp]
  field_simp

end SpatialBarrier.Network

end


/-! ### TraceHighTable (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {u v : Fin m → S → ℝ}

open MeasureTheory Filter
variable {α : Type*} [Fintype α]

structure DrawTable (m : ℕ) (ι α : Type*) [Fintype α] where
  rows : α → ScaleData m ι
  law : FinLaw α
  patch : α
  t : ℝ
  scale : ℝ

namespace DrawTable
variable (P : DrawTable m ι α)

def active := P.rows P.patch
noncomputable def a := P.scale*P.t
noncomputable def num [Fintype ι] (G : (Fin m → ℝ) → ℝ) (I : Finset (Fin m))
    (ν : Measure ℝ) (i : α) := (P.rows i).numerator G I ν P.t
noncomputable def W [Fintype ι] (G : (Fin m → ℝ) → ℝ) (I : Finset (Fin m))
    (ν : Measure ℝ) (δ : ℝ) := outerWeight δ (P.law.avg (P.num G I ν))

end DrawTable

structure InBand (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (o : ι → S) (p : ∀ i, E → ↥(e i).val) (r : ∀ i, ↥(e i).val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (u : Fin m → S → ℝ)
    (P : DrawTable m ι α) (T J R H A' : ℝ) (s : ι → Fin m) : Prop where
  loc : P.scale ∈ scaleWindow
  slot : ∀ i, (P.rows i).slot = s
  data : ∀ i, N.DrawBand e o p r U q L M n u (P.rows i) P.t T J R H A'

variable [Fintype ι] {P : DrawTable m ι α} {R R₀ H A' δ : ℝ} {s : ι → Fin m}
    {G : (Fin m → ℝ) → ℝ} {I : Finset (Fin m)} {ν : Measure ℝ}

theorem InBand.priced (d : N.InBand e o p r U q L M n u P T J R H A' s)
    (tp : 0 < T) (hp : 1 ≤ H) (r₀ : 0 ≤ R₀) (rk : R₀ ≤ R)
    (dp : 0 < δ) (late : 1 ≤ -log T)
    (low : ∀ i, T*(-log T) ≤ 4*H*P.num G I ν i)
    (budget : ∑ i, P.active.w i*(P.active.K i*P.a) ≤ 1) :
    N.LinkDraw e o p r U q L M n u P.active P.a T J ∧
    DrawScale P.active P.a (P.W G I ν δ) T R₀ (max A' (4*H)) s ∧
    |P.W G I ν δ| ≤ 4*H*outerWeight δ (T*(-log T)) := by
  have b := d.data P.patch
  obtain ⟨x,c,t⟩ := b.atScale (r₀.trans rk) _ d.loc
  obtain ⟨_,_,wp,wt,w⟩ := patchWeight P.law _ dp tp late (by linarith : 1 ≤ 4*H) low
  refine ⟨x,⟨d.slot _,?_,fun j => (b.amp j).trans (le_max_left _ _),?_,wp.le,
    w.trans (le_max_right _ _),budget,b.size⟩,?_⟩
  · exact fun j => (mul_le_mul_of_nonneg_right rk tp.le).trans (c j)
  · have lp : 2*H ≤ max A' (4*H) := le_max_of_le_right (by linarith)
    exact t.trans ((mul_le_mul_of_nonneg_left b.upper (by norm_num : (0:ℝ) ≤ 2)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right lp tp.le)))
  exact (abs_of_pos wp).trans_le wt

end SpatialBarrier.Network

end


/-! ### TraceHighTube (Part14) -/


section

open Real Set Filter Topology SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {m : ℕ} {G : (Fin m → ℝ) → ℝ} {X D Y V : ℝ}

structure PriceTube (G : (Fin m → ℝ) → ℝ) (X T H A B : ℝ) : Prop where
  pos : 0 < T
  two : 2*T ≤ 1
  spread : H^2*T ≤ 1
  short : B*A*(2*(H*T)) ≤ 1
  cost : (X+5)*(B*A*4+m)*(H*T) ≤ 1
  late : 4*(1+m+m*X) ≤ -log T
  near : ∀ x ∈ positiveCone (Fin m), (∀ i, x i ≤ T) →
    |G x - ideal x| ≤ m*X*‖x‖

theorem priceSmall (g : ValidPrice G X D Y V) (H A B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℝ, 0 < T → T ≤ ε → PriceTube G X T H A B := by
  obtain ⟨r,rp,w⟩ := Metric.eventually_nhds_iff.mp g.near
  have j (a : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), a*t ≤ 1 := by
    have c : Continuous (fun t => a*t) := by fun_prop
    exact ((c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simp : a*0 < 1))).mono fun _ h => le_of_lt h
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), PriceTube G X t H A B := by
    filter_upwards [self_mem_nhdsWithin,j 2,j (H^2),j (B*A*2*H),j ((X+5)*(B*A*4+m)*H),
      logDominates (fun _ => 4*(1+m+m*X)) continuousAt_const,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds rp)] with t p a b c d f h
    have t' : 0 < t := p
    refine ⟨t',a,b,by simpa only [mul_assoc] using! c,by simpa only [mul_assoc] using! d,f,?_⟩
    intro x xp xt
    refine (w (y := x) ?_ xp).1
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg t'.le).mpr
      fun i => by rw [Real.norm_eq_abs,abs_of_pos (xp i)]; exact xt i) h
  obtain ⟨ε,ep,q⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  exact ⟨ε/2,half_pos ep,fun t tp l => q ⟨tp,l.trans_lt (half_lt_self ep)⟩⟩

end SpatialBarrier.Network

end


/-! ### TraceHighReady (Part14) -/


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

theorem DrawBand.ready (d : N.DrawBand e o p r U q L M n u P t T J R H A')
    (g : ValidPrice G X D Y' V) (tube : PriceTube G X T H A' B)
    (hp : 1 ≤ H) (bp : 0 ≤ B) (ap : 0 ≤ A') (w : ∑ i, P.w i ≤ B)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (I : Finset (Fin m)) :
    1 ≤ -log T ∧ 1 ≤ -log t ∧ -log t ≤ 2*(-log T) ∧
    T*(-log T) ≤ (4*H)*P.numerator G I ν t ∧
    ∀ a : ℝ, 0 < a → a ≤ 2*t →
      (∑ i, P.w i*(P.K i*a)) ≤ 1 ∧ ∀ i, P.anchorInput a i ≤ T := by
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
  obtain ⟨credit,load⟩ := d.credit ap w
  have bound : (X+5)*(P.creditBound+m)*t ≤ 1 := by
    have lp := g.lp
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add credit le_rfl)
      (by positivity : 0 ≤ X+5)) d.upper tp.le (by positivity)).trans tube.cost
  have r' := (P.numeratorRange supp tp tu d.mass I g.lp g.ray g.bound near late bound).1
  refine ⟨l,y,b,?_,?_⟩
  · refine (mul_le_mul d.lower z (by linarith only [l]) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left r' k.le]
  intro a pa a'
  have f := (load a pa a').trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left d.upper (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg bp ap)).trans tube.short)
  exact ⟨f,fun i => (P.anchorUpper pa f i).trans (d.size i)⟩

end SpatialBarrier.Network

end


/-! ### TraceHighMass (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

open MeasureTheory Filter
variable [Fintype ι]

theorem drawMass
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (mp : ∀ i, i ∉ A → 0 < M i) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J : ℝ),
      N.LinkDraw e o p r U q L M n u P a T J → ∑ i, P.w i ≤ B := by
  obtain ⟨W,_,z⟩ := yieldRootBox c compact pos ub mp n
  refine ⟨Fintype.card ι * W^2,by positivity,?_⟩
  intro u P a T J d
  have h (i) : √(P.w i) ≤ W := by
    rw [d.rate]
    exact (z _ _ (d.donor i) _ (d.loc _)).1
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
    Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (sq_sqrt (P.wp i)).symm.trans_le (pow_le_pow_left₀ (sqrt_nonneg _) (h i) 2))

theorem drawCredit (P : ScaleData m ι) (I : Finset (Fin m))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {t B K : ℝ}
    (kp : 0 ≤ K) (w : ∑ i, P.w i ≤ B)
    (s : ∀ i ∈ I, P.x i ≤ K ∧ ∀ j, P.slot j = i → P.b j ≤ K) :
    0 ≤ P.controlled I ν t ∧ P.controlled I ν t ≤ (m+B)*K := by
  have h (i) : capAverage ν (P.B i) (P.b i) t ∈ Icc 0 (P.b i) := by
    have big := (P.kp i).trans (P.big i).le
    refine ⟨integral_nonneg fun x => le_min (P.bp _) (mul_nonneg big (sq_nonneg _)),?_⟩
    unfold capAverage
    by_cases f : Integrable (fun x => fullCap (P.B i) (P.b i) (x*t)) ν
    · simpa using! integral_mono f (integrable_const (P.b i)) (fun _ => min_le_left _ _)
    rw [integral_undef f]
    exact P.bp _
  unfold ScaleData.controlled
  refine ⟨add_nonneg (Finset.sum_nonneg fun i _ => (P.pos i).le)
    (Finset.sum_nonneg fun i _ => mul_nonneg (P.wp i) (h i).1),?_⟩
  rw [add_mul]
  apply add_le_add
  · have d : ∑ i ∈ I, P.x i ≤ ∑ _i : Fin m, K :=
      (Finset.sum_le_sum (fun i b => (s i b).1)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => kp))
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using! d
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w kp)
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.filter fun i => P.slot i ∈ I))
    (fun i _ _ => mul_nonneg (P.wp i) kp))
  exact Finset.sum_le_sum fun i m' => mul_le_mul_of_nonneg_left
    ((h i).2.trans ((s _ (Finset.mem_filter.mp m').2).2 i rfl)) (P.wp i)

end SpatialBarrier.Network

end


/-! ### JumpBracket (Part14) -/


section

open Real MeasureTheory Filter Set
open scoped NNReal
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι]

theorem ValidPrice.jumpBracket (g : ValidPrice G L D H M)
    (x : Fin n → ℝ) (slot : ι → Fin n) (r : ι → ℝ≥0) (j : ι → ℝ)
    (xp : x ∈ positiveCone (Fin n)) (jp : ∀ i, 0 ≤ j i) {J : ℝ} (jn : 0 ≤ J)
    (cost : (∑ i, (r i : ℝ)*j i) ≤ J) :
    (∫ m, G (jumpPoint x slot 0 j m) ∂countsLaw r) ∈ Icc (G x) (G (fun k => x k+J)) := by
  let Y := jumpPoint x slot 0 j
  let Z := fun m : ι → ℕ => ∑ i, (m i : ℝ)*j i
  have h (m) : x ≤ Y m := jumpLower _ _ (fun _ => le_rfl) jp m
  have yp (m) : Y m ∈ positiveCone (Fin n) := fun i => (xp i).trans_le (h m i)
  have hi (i) : Integrable (fun m : ι → ℕ => (m i : ℝ)*j i) (countsLaw r) :=
    (countInt r i).mul_const _
  have zi : Integrable Z (countsLaw r) := integrable_finsetSum _ fun i _ => hi i
  have zc : (∫ m, Z m ∂countsLaw r) ≤ J := by
    unfold Z
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simpa only [integral_mul_const,countsLaw,countMean] using! cost
  let a := fun k => x k+J
  have ap : a ∈ positiveCone (Fin n) := fun k => add_pos_of_pos_of_nonneg (xp k) jn
  let B := ∑ k, partialPrice (fderiv ℝ G a) k
  have bp : 0 ≤ B := Finset.sum_nonneg fun k _ => ((g.ray.2 _ ap).2.1 k).1
  have gi : Integrable (fun m => G (Y m)) (countsLaw r) := by
    refine (integrable_const M).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun m => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (g.bound _).1]
    exact (g.bound _).2
  have upper (m) : G (Y m) ≤ G a+B*(Z m-J) := by
    have pos (i) := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m i)) (jp i)
    have le (l) : Y m l ≤ x l+Z m := by
      simp only [Y,jumpPoint,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Z]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
      rw [Pi.single_apply]
      split <;> simp [pos i]
    refine (g.support a ap _ (yp m)).trans (add_le_add le_rfl ?_)
    rw [sumPrice]
    unfold B
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ ((g.ray.2 _ ap).2.1 i).1
    change Y m i-(x i+J) ≤ Z m-J
    linarith [le i]
  constructor
  · have l := integral_mono (integrable_const (G x)) gi (fun m => g.ray.mono xp (h m))
    simpa only [integral_const,probReal_univ,one_smul] using! l
  have b : Integrable (fun m => Z m-J) (countsLaw r) := zi.sub (integrable_const J)
  refine (integral_mono gi ((integrable_const (G a)).add (b.const_mul B)) upper).trans ?_
  change (∫ m, G a+B*(Z m-J) ∂countsLaw r) ≤ G a
  rw [integral_add (integrable_const (G a)) (b.const_mul B),
    integral_const_mul,integral_sub zi (integrable_const J),integral_const,integral_const,probReal_univ,one_smul,one_smul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos bp (sub_nonpos.mpr zc))

end SpatialBarrier.Frame

end


/-! ### ScaleBracket (Part14) -/


section

open Real MeasureTheory Set
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι : Type*} [Fintype ι]

theorem ValidPrice.scaleBracket (g : ValidPrice G L D H M)
    (S : ScaleData n ι) {a B J : ℝ} (pa : 0 < a)
    (bp : 0 ≤ B) (dp : 0 ≤ J) (budget : (∑ i, S.w i)*B ≤ J)
    (active : ∀ i, 0 < S.j a i → S.b i ≤ B) :
    S.average G a ∈ Icc (G (S.anchorInput a)) (G (fun k => S.anchorInput a k+J)) := by
  have xp : S.anchorInput a ∈ positiveCone (Fin n) :=
    fun i => (S.pos i).trans_le (S.anchorLower pa i)
  have eq (m) : jumpPoint (S.anchorInput a) S.slot 0 (S.j a) m =
      jumpPoint S.x S.slot (S.z a) (S.j a) m := by simpa using! S.anchorJump a 0 m
  unfold ScaleData.average
  simp_rw [← eq]
  have jp (i) : 0 ≤ S.j a i := div_nonneg
    (sub_nonneg.mpr (min_le_left _ _)) (mul_pos (S.pp _) pa).le
  apply g.jumpBracket _ _ _ _ xp jp dp
  refine le_trans (b := ∑ i, S.w i*B) (Finset.sum_le_sum fun i _ => ?_) ?_
  · rcases (jp i).eq_or_lt with e|e
    · rw [← e,mul_zero]
      exact mul_nonneg (S.wp _) bp
    have cons : S.z a i + (S.r a i : ℝ)*S.j a i = S.w i*fullCap (S.B i) (S.b i) a :=
      capConservation pa (S.pp _) (S.wp _)
    have z : 0 ≤ S.z a i := mul_nonneg (S.wp _) (le_min
      (le_min (S.bp i) (mul_nonneg ((S.kp i).trans (S.big i).le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (S.kp _) (S.pos _).le) pa.le))
    exact (le_add_of_nonneg_left z).trans (cons.trans_le
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (active i e)) (S.wp _)))
  rwa [← Finset.sum_mul]

end SpatialBarrier.Frame

end


/-! ### BracketModulus (Part14) -/


section

open Real Set
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D s H J A : ℝ}

theorem RayControl.bracketModulus (g : RayControl G L D) (l : 0 ≤ L) (sp : 0 < s)
    (late : 1 ≤ -log s) (x y : Fin n → ℝ) (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (hp : 0 ≤ H) (jp : 0 ≤ J)
    (cap : ∀ i, max (√(x i+J)) (√(y i)) ≤ min 1 (H*√s))
    (dist : ∀ i, |√(x i)-√(y i)| ≤ A*√J) {a b : ℝ}
    (hi : a ≤ G (fun i => x i+J)) (lo : G y ≤ b) :
    a-b ≤ 2*(H*(L+1)+2)*n*(A+1)*(s*(-log s))*√(J/s) := by
  have p (i) := add_pos_of_pos_of_nonneg (xp i) jp
  have q := g.rootModulus l sp late (fun i => √(y i)) (fun i => √(x i+J))
    (fun i => sqrt_pos_of_pos (yp i)) (fun i => sqrt_pos_of_pos (p i))
    (fun i => by rw [max_comm]; exact cap i)
  simp only [sq_sqrt (p _).le,sq_sqrt (yp _).le] at q
  have e : 0 ≤ -log s := zero_le_one.trans late
  have h (i) : |√(x i+J)-√(y i)| ≤ (A+1)*√J := by
    have a := (sqrt_le_sqrt (le_add_of_nonneg_right jp : x i ≤ x i+J))
    have t : √(x i+J) ≤ √(x i)+√J := by
      have z := (xp i).le
      rw [sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [sq_sqrt z,sq_sqrt jp,mul_nonneg (sqrt_nonneg (x i)) (sqrt_nonneg J)]⟩
    obtain ⟨r,v⟩ := abs_le.mp (dist i)
    exact abs_le.mpr ⟨by linarith [sqrt_nonneg J],by linarith⟩
  refine ((sub_le_sub hi lo).trans ((le_abs_self _).trans q)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
    (by positivity : 0 ≤ 2*((H*(L+1)+2)*√s*(-log s)))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sqrt_div jp]
  have z := sqrt_pos_of_pos sp
  rw [show s*(-log s) = √s*√s*(-log s) by rw [mul_self_sqrt sp.le]]
  field_simp

end SpatialBarrier.Frame

end


/-! ### NumeratorOscillation (Part14) -/


section

open Real Set MeasureTheory Filter
namespace SpatialBarrier.Frame

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ} {ι ξ : Type*} [Fintype ι] [Fintype ξ]

theorem ValidPrice.numeratorOscillation (g : ValidPrice G L D H M)
    (S : ScaleData n ι) (T : ScaleData n ξ) (I : Finset (Fin n))
    {s t u J B C A V : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (supp : ∀ᵐ r ∂ν, r ∈ scaleWindow)
    (sp : 0 < s) (late : 1 ≤ -log s) (tp : 0 < t) (up : 0 < u)
    (hp : 0 ≤ C) (jp : 0 ≤ J) (bp : 0 ≤ B) (budget : (∑ i, S.w i)*B ≤ J)
    (active : ∀ r ∈ scaleWindow, ∀ i, 0 < S.j (r*t) i → S.b i ≤ B)
    (cap : ∀ r ∈ scaleWindow, ∀ i, max (√(S.anchorInput (r*t) i+J)) (√(T.anchorInput (r*u) i)) ≤
      min 1 (C*√s))
    (dist : ∀ r ∈ scaleWindow, ∀ i, |√(S.anchorInput (r*t) i)-√(T.anchorInput (r*u) i)| ≤ A*√J)
    (bonus : 4*(-log t)*S.controlled I ν t ≤ V*(s*(-log s))*√(J/s))
    (other : 0 ≤ 4*(-log u)*T.controlled I ν u) :
    S.numerator G I ν t - T.numerator G I ν u ≤
      (2*(C*(L+1)+2)*n*(A+1)+V)*(s*(-log s))*√(J/s) := by
  let Z := 2*(C*(L+1)+2)*n*(A+1)*(s*(-log s))*√(J/s)
  have b (v) : |G v| ≤ M := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  have hs := windowInt supp tp (S.continuousScale tp g.ray.1 b) (mem_of_mem_nhds (bandMem tp))
  have ht := windowInt supp up (T.continuousScale up g.ray.1 b) (mem_of_mem_nhds (bandMem up))
  have e : ∀ᵐ r ∂ν, S.average G (r*t) - T.average G (r*u) ≤ Z := by
    filter_upwards [supp] with r hr
    have a := tp.trans (windowScale tp hr (mem_of_mem_nhds (bandMem tp))).1
    have d := up.trans (windowScale up hr (mem_of_mem_nhds (bandMem up))).1
    have p := (g.scaleBracket S a bp jp budget (active r hr)).2
    have tb : ∀ i, T.b i ≤ ∑ j, T.b j := fun i =>
      Finset.single_le_sum (f := T.b) (fun j _ => T.bp j) (Finset.mem_univ i)
    have q := (g.scaleBracket T d (Finset.sum_nonneg (fun j _ => T.bp j))
      (mul_nonneg (Finset.sum_nonneg (fun j _ => T.wp j)) (Finset.sum_nonneg (fun j _ => T.bp j)))
      le_rfl (fun i _ => tb i)).1
    exact g.ray.bracketModulus g.lp sp late _ _
      (fun i => (S.pos i).trans_le (S.anchorLower a i))
      (fun i => (T.pos i).trans_le (T.anchorLower d i)) hp jp (cap r hr) (dist r hr) p q
  have h := integral_mono_ae (hs.sub ht) (integrable_const Z) e
  change (∫ r, S.average G (r*t)-T.average G (r*u) ∂ν) ≤ ∫ _ : ℝ, Z ∂ν at h
  rw [integral_sub hs ht,integral_const,probReal_univ,one_smul] at h
  unfold ScaleData.numerator ScaleData.averagedPrice
  unfold Z at h
  linarith only [h,bonus,other]

end SpatialBarrier.Frame

end


/-! ### TraceHighInput (Part14) -/


section

open Real
namespace SpatialBarrier.Network

theorem bonusScale {s t J A Z : ℝ} (sp : 0 < s) (jp : 0 ≤ J) (small : J ≤ s)
    (ap : 0 ≤ A) (zp : 0 ≤ Z) (b : Z ≤ A*J)
    (late : 1 ≤ -log s) (l : -log t ≤ 2*(-log s)) :
    4*(-log t)*Z ≤ (8*A)*(s*(-log s))*√(J/s) := by
  have d : J/s ≤ 1 := (div_le_one sp).mpr small
  have r := sqrt_le_sqrt d
  rw [sqrt_one] at r
  have x : J ≤ s*√(J/s) := by
    have y := mul_le_of_le_one_right (sqrt_nonneg (J/s)) r
    rw [Real.mul_self_sqrt (div_nonneg jp sp.le)] at y
    exact (div_le_iff₀ sp).mp y |>.trans_eq (mul_comm _ _)
  have z := one_pos.trans_le late
  exact (mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 4))
    (b.trans (mul_le_mul_of_nonneg_left x ap)) zp (by positivity)).trans_eq (by ring)

theorem anchorBand {x y J T : ℝ} (tp : 0 < T) (tu : 2*T ≤ 1)
    (xb : x ≤ T) (yb : y ≤ T) (jp : J ≤ T) :
    max (√(x+J)) (√y) ≤ min 1 (2*√T) := by
  have a : √(2*T) ≤ 1 := by simpa using! sqrt_le_sqrt tu
  have b : √(2*T) ≤ 2*√T := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (sqrt_nonneg _)
  exact le_trans (b := √(2*T)) (max_le (sqrt_le_sqrt (by linarith only [xb,jp]))
    (sqrt_le_sqrt (by linarith only [yb,tp]))) (le_min a b)

end SpatialBarrier.Network

end


/-! ### TraceHighNumerator (Part14) -/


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

theorem DrawBand.numerator (d : N.DrawBand e o p r U q L M n u P a T J R H A')
    (f : N.DrawBand e o p r U q L M n v Q b T J R H A')
    (g : ValidPrice G X D Y' V) (tube : PriceTube G X T H A' B)
    (hp : 1 ≤ H) (bp : 0 ≤ B) (ap : 0 ≤ A') (rp : 0 ≤ R)
    (w : ∑ i, P.w i ≤ B) (w' : ∑ i, Q.w i ≤ B)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (I : Finset (Fin m))
    {J' C K : ℝ} (jp : 0 ≤ J) (j : J ≤ J') (js : J' ≤ T)
    (load : B*(R*J) ≤ J') (cp : 0 ≤ C)
    (marked : ∀ i ∈ I, P.x i ≤ C*J ∧ ∀ l, P.slot l = i → P.b l ≤ C*J)
    (active : ∀ x ∈ scaleWindow, ∀ i, 0 < P.j (x*a) i → P.b i ≤ R*J)
    (dist : ∀ x ∈ scaleWindow, ∀ i,
      |√(P.anchorInput (x*a) i)-√(Q.anchorInput (x*b) i)| ≤ K*√J') :
    P.numerator G I ν a - Q.numerator G I ν b ≤
      (2*(2*(X+1)+2)*m*(K+1)+8*((m+B)*C))*(T*(-log T))*√(J'/T) := by
  obtain ⟨late,_,l,_,s⟩ := d.ready g tube hp bp ap w supp I
  obtain ⟨_,late',_,_,s'⟩ := f.ready g tube hp bp ap w' supp I
  obtain ⟨zp,bound⟩ := drawCredit (ν := ν) (t := a) P I (mul_nonneg cp jp) w marked
  have z : P.controlled I ν a ≤ (m+B)*C*J' := by
    rw [mul_assoc]
    exact bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j cp)
      (by positivity))
  have bonus := bonusScale tube.pos (jp.trans j) js (by positivity) zp z late l
  have z' := (Q.controlledRange supp f.physical.scale f.mass I).1
  have t' := one_pos.trans_le late'
  refine g.numeratorOscillation P Q I supp tube.pos late d.physical.scale f.physical.scale
    (by norm_num : (0:ℝ) ≤ 2) (jp.trans j) (mul_nonneg rp jp)
    ((mul_le_mul_of_nonneg_right w (mul_nonneg rp jp)).trans load) active ?_ dist bonus
    (by positivity)
  intro x hx i
  obtain ⟨a',_,ha⟩ := d.atScale rp x hx
  obtain ⟨b',_,hb⟩ := f.atScale rp x hx
  exact anchorBand tube.pos tube.two (s _ a'.scale ha |>.2 i) (s' _ b'.scale hb |>.2 i) js

end SpatialBarrier.Network

end


/-! ### TraceHighMarked (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

theorem Balanced.markedDraw (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
    ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J : ℝ),
    N.LinkDraw e o p r U q L M n u P a T J → T ≤ ε → 0 ≤ J →
    ∀ i, (∃ j ∈ (e i).val, N.Marked A j.val) →
      P.x i ≤ K*J ∧ ∀ j, P.slot j = i → P.b j ≤ K*J := by
  classical
  let X := {j : S // j ∈ A ∧ N.Marked A j}
  choose ε C ep cp g using fun j : X => markedBound h.1 lp mp j.property.1 j.property.2
  obtain ⟨δ,dp,s⟩ := Frame.commonSmall ε ep
  choose V vp w using fun i => (pick i).uniformWeight (fam.1 _ (e i).property) U compact pos (r i)
  let W := 1+∑ i, V i
  have wp : 1 ≤ W := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => zero_le_one.trans (vp i))
  let D := ∑ j, C j
  have hp : 0 ≤ D := Finset.sum_nonneg fun j _ => cp j
  have np := zero_le_one.trans wp
  refine ⟨δ,W*D,dp,mul_nonneg np hp,?_⟩
  intro u P a T J f sm jp i marked
  obtain ⟨l,ml,z⟩ := marked
  have b (j) (mj : j ∈ A) (m' : N.Marked A j) : u i j ≤ D*J := by
    let x : X := ⟨j,mj,m'⟩
    have l' : C x ≤ D := Finset.single_le_sum (fun v _ => cp v) (Finset.mem_univ x)
    exact (g x _ (f.pos i) (f.lower i) (fun k _ => f.upper i k)
      (fun k m' => (f.tube i k m').trans (sm.trans (s x).le))).trans
        ((mul_le_mul_of_nonneg_left (f.paid i) (cp x)).trans
          (mul_le_mul_of_nonneg_right l' jp))
  have path (j) (m' : j ∈ (e i).val) :=
    terminalTransfer (fam.1 _ (e i).property) j l m' ml
  constructor
  · obtain ⟨j,t⟩ := f.member i
    obtain ⟨p',_,h'⟩ := w i _ (f.loc i) j
    have v : V i ≤ W := (Finset.single_le_sum (fun i _ => zero_le_one.trans (vp i))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    have d := h'.trans (mul_le_mul_of_nonneg_right v p'.le)
    rw [t,div_le_iff₀ p']
    refine (b _ j.val.property (z.predecessor (path _ j.property))).trans ?_
    exact (le_mul_of_one_le_left (mul_nonneg hp jp) d).trans_eq (by ring)
  intro j hj
  have a' := f.row j
  rw [hj] at a'
  obtain ⟨hd,l',ml',t⟩ := a'
  rw [f.amount,hj]
  exact (b _ (Finset.mem_filter.mp hd).1
    (z.predecessor ((routeTransfer t).trans (path l' ml')))).trans
    ((le_mul_of_one_le_left (mul_nonneg hp jp) wp).trans_eq (mul_assoc _ _ _).symm)

end SpatialBarrier.Network

end


/-! ### TraceHighBandPrice (Part14) -/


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

set_option maxHeartbeats 340000 in
theorem Balanced.bandPrice (h : N.Balanced q)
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
      ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J : ℝ),
      N.DrawBand e o p r U q L M n u P a T J R H A' →
      0 < T → T ≤ ε → 0 ≤ J → D'*J ≤ T →
      1 ≤ -log T ∧ T*(-log T) ≤ (4*H)*P.numerator G I ν a ∧
      (∀ x ∈ scaleWindow, (∑ i, P.w i*(P.K i*(x*a))) ≤ 1) ∧
      ∀ (v : Fin m → S → ℝ) (Q : ScaleData m ι) (b : ℝ),
      N.DrawBand e o p r U q L M n v Q b T J R H A' → P.slot = Q.slot →
      (∀ i j, |√(u i j)-√(v i j)| ≤ √J) →
      P.numerator G I ν a - Q.numerator G I ν b ≤ C*(T*(-log T))*√(J/T) := by
  obtain ⟨ε,R₁,ep,_,live⟩ :=
    h.liveDraw (o := o) (r := r) (U := U) (n := n) fam pick lp mp
  obtain ⟨δ,R₂,K,dp,_,kp,var⟩ :=
    h.drawVariation (o := o) (r := r) fam pick c lp mp compact pos ub n
  obtain ⟨η,C,zp,cp,bnd⟩ :=
    h.markedDraw (o := o) (r := r) (n := n) fam pick lp mp compact pos
  obtain ⟨B,bp,mass⟩ := drawMass (o := o) (r := r) (p := p) (q := q) (L := L)
    c compact pos ub mp n
  let R := max R₀ (max R₁ R₂)
  have rp : 0 ≤ R := r₀.trans (le_max_left _ _)
  have l : R₁ ≤ R := le_max_of_le_right (le_max_left _ _)
  have k : R₂ ≤ R := le_max_of_le_right (le_max_right _ _)
  let S' := 1+B*R
  have sp : 1 ≤ S' := le_add_of_nonneg_right (mul_nonneg bp rp)
  have hp := zero_le_one.trans sp
  refine ⟨R,S',le_max_left _ _,sp,?_⟩
  intro H A' H' ap
  obtain ⟨ρ,ξ,small⟩ := priceSmall g H A' B
  let V' := 2*(2*(X+1)+2)*m*(K+1)+8*((m+B)*C)
  have lp' := g.lp
  have vp : 0 ≤ V' := by unfold V'; positivity
  refine ⟨min (min ε δ) (min η ρ),V'*√S',lt_min (lt_min ep dp) (lt_min zp ξ),
    by positivity,?_⟩
  intro u P a T J d tp sm jp ds
  obtain ⟨u',v'⟩ := le_min_iff.mp sm
  obtain ⟨e',d'⟩ := le_min_iff.mp u'
  obtain ⟨z',ρ'⟩ := le_min_iff.mp v'
  have tube := small T tp ρ'
  have w := mass _ _ _ _ _ d.physical
  obtain ⟨late,_,_,lo,budget⟩ := d.ready g tube H' bp ap w supp I
  refine ⟨late,lo,fun x hx => (budget _ (d.atScale rp x hx).1.scale (d.atScale rp x hx).2.2).1,?_⟩
  intro v Q b f slots dist
  have j := le_mul_of_one_le_left jp sp
  have load : B*(R*J) ≤ S'*J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) jp
  have active (x) (hx : x ∈ scaleWindow) (i) (on' : 0 < P.j (x*a) i) : P.b i ≤ R*J := by
    obtain ⟨d₁,cap,_⟩ := d.atScale rp x hx
    exact (live _ _ _ _ _ d₁ tp.le e' jp
      (fun i => (mul_le_mul_of_nonneg_right l tp.le).trans (cap i)) i on').trans
        (mul_le_mul_of_nonneg_right l jp)
  have diff (x) (hx : x ∈ scaleWindow) (i) :
      |√(P.anchorInput (x*a) i)-√(Q.anchorInput (x*b) i)| ≤ K*√(S'*J) := by
    obtain ⟨d₁,cap,_⟩ := d.atScale rp x hx
    obtain ⟨f₁,cap',_⟩ := f.atScale rp x hx
    exact (var _ _ _ _ _ _ _ _ d₁ f₁ slots tp.le d' jp
      (fun i => (mul_le_mul_of_nonneg_right k tp.le).trans (cap i))
      (fun i => (mul_le_mul_of_nonneg_right k tp.le).trans (cap' i)) dist i).trans
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt j) kp)
  have bound := d.numerator f g tube H' bp ap rp w (mass _ _ _ _ _ f.physical) supp I
    jp j ds load cp (fun i im => bnd _ _ _ _ _ d.physical z' jp i (mark i im)) active diff
  refine bound.trans_eq ?_
  rw [mul_div_assoc,Real.sqrt_mul hp]
  unfold V'
  ring

end SpatialBarrier.Network

end


/-! ### TraceHighPricing (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {u v : Fin m → S → ℝ}

open MeasureTheory Filter Topology
variable [Fintype ι] {X D Y' V : ℝ}
    {G : (Fin m → ℝ) → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {α : Type*} [Fintype α]

set_option maxHeartbeats 360000 in
theorem Balanced.tablePrices (h : N.Balanced q)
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
      ∀ H A' : ℝ, 1 ≤ H → 0 ≤ A' → ∃ ε Aw : ℝ, 0 < ε ∧ 0 ≤ Aw ∧
      ∀ (u : Fin m → S → ℝ) (P : DrawTable m ι α) (T J δ : ℝ) (s : ι → Fin m),
      N.InBand e o p r U q L M n u P T J R H A' s →
      0 < T → T ≤ ε → 0 ≤ J → D'*J ≤ T → 0 < δ →
      1 ≤ -log T ∧ N.LinkDraw e o p r U q L M n u P.active P.a T J ∧
      DrawScale P.active P.a (P.W G I ν δ) T R₀ (max A' (4*H)) s ∧
      |P.W G I ν δ| ≤ Aw*outerWeight δ (T*(-log T)) ∧
      ∀ (v : Fin m → S → ℝ) (Q : DrawTable m ι α),
      N.InBand e o p r U q L M n v Q T J R H A' s →
      (∀ i j, |√(u i j)-√(v i j)| ≤ √J) →
      |P.W G I ν δ-Q.W G I ν δ| ≤ Aw*outerWeight δ (T*(-log T))*√(J/T) := by
  obtain ⟨R,D',rk,d',b⟩ := h.bandPrice (o := o) (r := r) fam pick c lp mp compact pos ub
    n g supp I mark r₀
  refine ⟨R,D',rk,d',?_⟩
  intro H A' hp ap
  obtain ⟨ε,C,ep,cp,t⟩ := b H A' hp ap
  let W := max (4*H) ((4*H)^2*C)
  have wp : 1 ≤ 4*H := by linarith
  have w₁ : 4*H ≤ W := le_max_left _ _
  have w₂ : (4*H)^2*C ≤ W := le_max_right _ _
  refine ⟨ε,W,(ep),zero_le_one.trans (wp.trans w₁),?_⟩
  intro u P T J δ s d tp sm jp ds dp
  have k i := t _ _ _ _ _ (d.data i) tp sm jp ds
  have late := (k P.patch).1
  have low (i) : T*(-log T) ≤ 4*H*P.num G I ν i := (k i).2.1
  obtain ⟨x,draw,upper⟩ := d.priced tp hp r₀ rk dp late low ((k P.patch).2.2.1 _ d.loc)
  have w := (outerBounds dp (mul_pos tp (one_pos.trans_le late))).1
  refine ⟨late,x,draw,upper.trans (mul_le_mul_of_nonneg_right w₁ w.le),?_⟩
  intro v Q f dist
  have l j := t _ _ _ _ _ (f.data j) tp sm jp ds
  have low' (j) : T*(-log T) ≤ 4*H*Q.num G I ν j := (l j).2.1
  have h₁ (i j) : |P.num G I ν i-Q.num G I ν j| ≤ C*(T*(-log T))*√(J/T) := by
    have z := (d.slot i).trans (f.slot j).symm
    have y := (k i).2.2.2 _ _ _ (f.data j) z dist
    have x' := (l j).2.2.2 _ _ _ (d.data i) z.symm
      (fun a b => by rw [abs_sub_comm]; exact dist a b)
    exact abs_sub_le_iff.mpr ⟨y,x'⟩
  exact (patchWeightDist P.law Q.law _ _ dp tp late wp low low' h₁).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w₂ w.le) (sqrt_nonneg _))

end SpatialBarrier.Network

end


/-! ### TraceHighIntegrable (Part14) -/


section

open Real Set Filter MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {G : (Fin m → ℝ) → ℝ} {X D Y V : ℝ} {d : Ω → DrawTable m ι α}

def FiniteDraw (μ : Measure Ω) (d : Ω → DrawTable m ι α) : Prop :=
  ∃ (k : ℕ) (P : Fin k → DrawTable m ι α) (f : Ω → Fin k) (x : Ω → ℝ),
    (∀ i, 0 < (P i).t) ∧ (∀ i, MeasurableSet {ω | f ω = i}) ∧ Measurable x ∧
    (∀ᵐ ω ∂μ, x ω ∈ scaleWindow) ∧ ∀ᵐ ω ∂μ, d ω = {P (f ω) with scale := x ω}

omit [Fintype ι] in
theorem FiniteDraw.integral (h : FiniteDraw μ d)
    (F : DrawTable m ι α → ℝ → ℝ)
    (fixed : ∀ P t a, F {P with scale := t} a = F P a)
    (cont : ∀ P, ContinuousOn (F P) (Ioi 0)) :
    Integrable (fun ω => F (d ω) (d ω).a) μ := by
  obtain ⟨k,P,f,x,tp,fm,xm,supp,rule⟩ := h
  have s : ∀ᵐ z ∂μ.map x, z ∈ scaleWindow :=
    (ae_map_iff (p := fun z => z ∈ scaleWindow) xm.aemeasurable measurableSet_Icc).mpr supp
  let g (i : Fin k) (ω : Ω) := F (P i) (x ω*(P i).t)
  have b (i) : Integrable (g i) μ :=
    (windowInt s (tp i) ((cont (P i)).mono (fun _ q => (tp i).trans_le q.1))
      (mem_of_mem_nhds (bandMem (tp i)))).comp_measurable xm
  have u : Integrable (fun ω => ∑ i, ({v | f v = i} : Set Ω).indicator (g i) ω) μ :=
    integrable_finsetSum _ fun i _ => (b i).indicator (fm i)
  refine u.congr ?_
  filter_upwards [rule] with ω e
  rw [e,fixed,Finset.sum_eq_single (f ω)]
  · simp only [Set.indicator_of_mem (show ω ∈ {v | f v = f ω} from rfl), g, DrawTable.a]
  · intro j _ ne
    exact Set.indicator_of_notMem (show ω ∉ {v | f v = j} from Ne.symm ne) _
  simp

theorem FiniteDraw.prices (h : FiniteDraw μ d) (g : ValidPrice G X D Y V)
    (I : Finset (Fin m)) (ν : Measure ℝ) (δ : ℝ) (i : Fin m) :
    Integrable (fun ω => (d ω).W G I ν δ *
      ScaleData.slopeField G i ((d ω).active.anchorInput (d ω).a)) μ ∧
    Integrable (fun ω => (d ω).W G I ν δ *
      countSlope (d ω).active G (d ω).a i) μ := by
  constructor
  · refine h.integral (fun P a => P.W G I ν δ *
      ScaleData.slopeField G i (P.active.anchorInput a)) (fun _ _ _ => rfl) ?_
    intro P
    let S := P.active
    have eq (a : ℝ) : P.active.anchorInput a = S.cloud a S.x S.b 0 := by
      simp only [S,ScaleData.anchorInput,ScaleData.cloud,jumpPoint,Pi.zero_apply,Nat.cast_zero,
        zero_mul,add_zero]
      rfl
    simp_rw [eq]
    apply continuousOn_const.mul
    intro a ha
    have z := S.cloudPos ha S.pos S.bp 0
    exact ((S.priceControl i g.smooth (fun v hv => (g.ray.2 v hv).2) _ z.1).2.1.continuousAt.tendsto.comp
      (S.cloudContinuous 0 a ha))
  refine h.integral (fun P a => P.W G I ν δ * countSlope P.active G a i)
    (fun _ _ _ => rfl) ?_
  intro P
  exact continuousOn_const.mul (P.active.meanContinuous g.smooth g.ray i id)

end SpatialBarrier.Network

end


/-! ### TraceHighActual (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {u v : Fin m → S → ℝ}

open Equiv MeasureTheory Filter
variable [Fintype ι] {α : Type*} [Fintype α]
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {y : S → ℕ} [Nonempty (Fin m)]

noncomputable def DrawTable.z (P : DrawTable m ι α) := P.active.anchorInput P.a

def PhysicalCountBound (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (o : ι → S) (p : ∀ i, E → ↥(e i).val) (r : ∀ i, ↥(e i).val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (I : Finset (Fin m))
    (ν : Measure ℝ) (α : Type*) (Ω : Type*) [Fintype α] [MeasurableSpace Ω]
    (Y : A → F → ℕ) (y : S → ℕ) : Prop :=
    ∃ B : ℝ, ∀ (G : (Fin m → ℝ) → ℝ) (X D V U' : ℝ), ValidPrice G X D V U' →
    ∃ C R S' : ℝ, 1 ≤ C ∧ 0 ≤ R ∧ 1 ≤ S' ∧
    ∀ H A' H₀ : ℝ, 1 ≤ H → 0 ≤ A' → 1 ≤ H₀ → ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
    ∀ (u : Fin m → S → ℝ) (T J Z δ : ℝ) (P : Finset (S → ℕ))
      (μ : Perm (Fin m) → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
      (s₀ : ι → Fin m) (d : Perm (Fin m) → Ω → DrawTable m ι α),
      0 < T → T ≤ ε → 0 < Z → Z ≤ T^2 → 0 ≤ J → S'*J ≤ T → 0 < δ →
      (∀ x ∈ N.linkage A y, 2 ≤ ∑ i ∈ A, x i → ∀ j,
        C*J*T < monomial (missingPart A (u j)) x ∧ monomial (missingPart A (u j)) x ≤ Z ∧
        Z ≤ H₀ * monomial (missingPart A (u j)) x) →
      (∀ j l i, |√(u j i)-√(u l i)| ≤ √J) → N.linkage A y ⊆ P →
      (∀ σ, FiniteDraw (μ σ) (d σ)) →
      (∀ σ : Perm (Fin m), ∀ᵐ x ∂μ σ, N.InBand e o p r U q L M n (u ∘ σ) (d σ x) T J R H A' s₀ ∧
        N.GapTest A F Y ((d σ x).z ∘ e.symm) (groupGradient e G (d σ x).z) B ∧
        LinkTest P Y ((d σ x).z ∘ e.symm) (groupGradient e G (d σ x).z) B) →
      0 ≤ (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x,
        ∑ i, (d σ x).W G I ν δ * countSlope (d σ x).active G (d σ x).a i *
          N.linkField A y F (u (σ i)) M n (e i) ∂μ σ) + K*J

set_option maxHeartbeats 500000 in
theorem Balanced.physicalCount (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (s : ∀ i, i ∉ A → y i = 0) (high : 2 ≤ ∑ i ∈ A, y i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (I : Finset (Fin m))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val) :
    N.PhysicalCountBound e o p r U q L M n I ν α Ω Y y := by
  unfold PhysicalCountBound
  classical
  by_cases free : ∀ x, N.linked A y x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j
  case neg =>
    push Not at free
    obtain ⟨x,path,deg,j,jp,marked⟩ := free
    have mem : j ∈ A := by
      by_contra no
      exact jp.ne' (path.support s j no)
    obtain ⟨ε,C,ep,cp,z⟩ := h.highSeparation lp mp zero_le_one
    refine ⟨0,?_⟩
    intro G X D V U' g
    refine ⟨C,0,1,cp,le_rfl,le_rfl,?_⟩
    intro H A' H₀ hp ap h₀
    refine ⟨ε,0,ep,le_rfl,?_⟩
    intro u T J Z δ P μ inst s₀ d tp sm zp zt jp' js dp big dist sub measure data
    obtain ⟨a,b,_⟩ := (data (Equiv.refl (Fin m))).exists
    let i := Classical.arbitrary (Fin m)
    have f := (b.data (d (Equiv.refl (Fin m)) a).patch).physical
    exact False.elim ((z (u i) T J (f.pos i) (f.lower i) (fun k _ => f.upper i k)
      (f.tube i) sm (f.paid i) x deg (big x (memLinkage.mpr path) deg i).1 j mem jp).2 marked)
  obtain ⟨B,C,R,Q,cp,rp,_,z⟩ := h.assignedCount (o := o) (r := r) (Ω := Ω)
    fam pick c leaf cut s high free lp mp compact pos ub n
  refine ⟨B,?_⟩
  intro G X D V U' g
  obtain ⟨ε,C',R',ep,c',r',t⟩ := z G X D V U' g
  obtain ⟨R₁,S',r₁,s',w⟩ := h.tablePrices (o := o) (r := r) (α := α)
    fam pick c lp mp compact pos ub n g supp I mark r'
  refine ⟨C',R₁,S',cp.trans c',r'.trans r₁,s',?_⟩
  intro H A' H₀ hp ap h₀
  obtain ⟨η,Aw,ηp,aw,b⟩ := w H A' hp ap
  obtain ⟨M',mp',avg⟩ := t H₀ (max A' (4*H)) (one_pos.trans_le h₀) (ap.trans (le_max_left _ _))
  let Bw := max R (max (X+1) (2*D*m*Q*√(H₀*C)))
  have k : R ≤ Bw := le_max_left _ _
  have l : X+1 ≤ Bw := le_max_of_le_right (le_max_left _ _)
  have f : 2*D*m*Q*√(H₀*C) ≤ Bw := le_max_of_le_right (le_max_right _ _)
  have bw := rp.trans k
  let loss := Aw*Bw*Bw*(1*(1+|log (H₀*C)|)+3)
  have nn : 0 ≤ loss := by unfold loss; positivity
  refine ⟨min ε η,M'+m*loss,lt_min ep ηp,by positivity,?_⟩
  intro u T J Z δ P μ inst s₀ d tp sm zp zt jp js dp big dist sub measure data
  obtain ⟨a₁,a₂⟩ := le_min_iff.mp sm
  obtain ⟨x,d₀,_⟩ := (data (Equiv.refl (Fin m))).exists
  have late := (b _ _ _ _ _ _ d₀ tp a₂ jp js dp).1
  have p' := mul_pos tp (one_pos.trans_le late)
  have tu := (log_nonpos_iff tp.le).mp (by linarith only [late])
  have w₀ := outerBounds dp p'
  have hz : √Z ≤ 1*T := by
    rw [one_mul]
    exact sqrt_le_iff.mpr ⟨tp.le,zt⟩
  have lg : 1 ≤ log (H₀*C*T/Z) := by
    have hc : 1 ≤ H₀*C := one_le_mul_of_one_le_of_one_le h₀ cp
    have a : T⁻¹ ≤ H₀*C*T/Z := by
      rw [← one_div,div_le_div_iff₀ tp zp,one_mul]
      exact zt.trans (by rw [sq,mul_assoc]; exact le_mul_of_one_le_left (by positivity) hc)
    exact (by rw [log_inv]; exact late : 1 ≤ log T⁻¹).trans (log_le_log (by positivity) a)
  have cover := (le_div_iff₀ p').mp w₀.2.1
  rw [add_mul M',mul_assoc (m : ℝ) loss,← add_assoc]
  refine avg u T J Z P μ s₀ (fun σ x => (d σ x).active) (fun σ x => (d σ x).a)
    (fun σ x => (d σ x).W G I ν δ) 1 (outerWeight δ (T*(-log T))) Aw Bw tp a₁
    (zt.trans (by rw [sq]; exact mul_le_of_le_one_right tp.le tu)) tu jp big dist sub
    (fun σ i => ((measure σ).prices g I ν δ i).1)
    (fun σ i => ((measure σ).prices g I ν δ i).2) ?_ zp lg late hz zero_le_one w₀.1.le cover aw k l f ?_
  · intro σ
    filter_upwards [data σ] with y h'
    obtain ⟨d',tests⟩ := h'
    obtain ⟨_,draw,s',_⟩ := b _ _ _ _ _ _ d' tp a₂ jp js dp
    exact ⟨draw,s',tests⟩
  intro σ τ
  filter_upwards [data σ] with y hy
  filter_upwards [data τ] with y' hy'
  have d' := b _ _ _ _ _ _ hy.1 tp a₂ jp js dp
  have p := b _ _ _ _ _ _ hy'.1 tp a₂ jp js dp
  exact ⟨d'.2.2.2.2 _ _ hy'.1 (fun i => dist (σ i) (τ i)),p.2.2.2.1⟩

end SpatialBarrier.Network

end


/-! ### TraceHighUniform (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {u v : Fin m → S → ℝ}

open MeasureTheory Filter Topology
variable {α : Type*} [Fintype α] {P : DrawTable m ι α}
    {s : ι → Fin m} {R H A' : ℝ}

theorem InBand.weaken (d : N.InBand e o p r U q L M n u P T J R H A' s)
    {B : ℝ} (br : B ≤ R) (hp : 0 ≤ H) :
    N.InBand e o p r U q L M n u P T J B H A' s := by
  refine ⟨d.loc,d.slot,fun i => ?_⟩
  exact { d.data i with tuning := fun j =>
    (mul_le_mul_of_nonneg_right br hp).trans ((d.data i).tuning j) }

variable [Fintype ι] {G : (Fin m → ℝ) → ℝ} {X D Z V : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem InBand.anchor (d : N.InBand e o p r U q L M n u P T J R H A' s)
    {B : ℝ} (g : ValidPrice G X D Z V) (tube : PriceTube G X T H A' B)
    (hp : 1 ≤ H) (bp : 0 ≤ B) (ap : 0 ≤ A') (rp : 0 ≤ R)
    (w : ∑ i, P.active.w i ≤ B)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) :
    P.z ∈ positiveCone (Fin m) ∧ ‖P.z‖ ≤ T := by
  have b := d.data P.patch
  obtain ⟨q,_,t⟩ := b.atScale rp _ d.loc
  have v := ((b.ready g tube hp bp ap w supp ∅).2.2.2.2 _ q.scale t).2
  have p : P.z ∈ positiveCone (Fin m) :=
    fun i => (P.active.pos i).trans_le (P.active.anchorLower q.scale i)
  refine ⟨p,(pi_norm_le_iff_of_nonneg tube.pos.le).mpr fun i => ?_⟩
  rw [Real.norm_eq_abs,abs_of_pos (p i)]
  exact v i

end SpatialBarrier.Network

end


/-! ### TraceHighTotal (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

theorem Balanced.linkTotal (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J : ℝ),
      N.LinkDraw e o p r U q L M n u P a T J → T ≤ 1 →
      (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
      ∀ i, ∀ l ∈ A, u i l ≤ C*((∑ j, P.x j)+J) := by
  obtain ⟨C,cp,v⟩ := N.transferUniform h.1 lp mp
  refine ⟨3*C,by linarith,?_⟩
  intro u P a T J d tu dist i l b
  obtain ⟨k,j,mj,path⟩ := completionTerminal cut (c ⟨l,b⟩)
  obtain ⟨z,rfl⟩ := e.surjective k
  obtain ⟨q',mq,t⟩ := d.base fam pick z
  have f := (routeTransfer path).trans (terminalTransfer (fam.1 _ (e z).property) j q' mj mq)
  have big := v _ J (d.pos i) (d.lower i) (fun j _ => d.upper i j)
    (fun j m => (d.tube i j m).trans tu) (d.paid i) l b q'.val q'.property f
  have jp := (N.entropyPositive h.1 (d.pos i)).trans (d.paid i)
  have sq := pow_le_pow_left₀ (abs_nonneg _) (dist i z q'.val) 2
  rw [sq_abs,sq_sqrt jp] at sq
  have step : u i q'.val ≤ 2*(u z q'.val+J) := by
    nlinarith only [sq,sq_sqrt (d.pos i q'.val).le,sq_sqrt (d.pos z q'.val).le,
      sq_nonneg (√(u i q'.val)-2*√(u z q'.val))]
  have le : u z q'.val ≤ ∑ j, P.x j := t.trans (Finset.single_le_sum
    (f := P.x) (fun j _ => (P.pos j).le) (Finset.mem_univ z))
  refine big.trans ?_
  rw [mul_comm 3 C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans cp)
  linarith only [step,le,d.pos z q'.val]

end SpatialBarrier.Network

end


/-! ### TraceHighPrimary (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}

theorem Balanced.primaryBand (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    {Z : ℝ} (zp : 1 ≤ Z) :
    ∃ W H : ℝ, 1 ≤ W ∧ 1 ≤ H ∧
      ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (t T J R A' : ℝ),
      N.LinkDraw e o p r U q L M n u P t T J → (∑ i, P.x i) = t → T ≤ 1 →
      (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
      (∀ i, ∀ l ∈ A, W*u i l ≤ T) →
      (∃ i, ∃ l ∈ A, T ≤ Z*W*u i l) →
      H*J ≤ T → (∀ i, R*H ≤ P.K i) → (∀ i, P.B i ≤ A') → (∀ i, P.P i ≤ A') →
      N.DrawBand e o p r U q L M n u P t T J R H A' := by
  obtain ⟨C,cp,b⟩ := h.linkTotal (o := o) (r := r) (U := U) (n := n)
    fam pick c cut lp mp
  choose V vp w using fun i => (pick i).uniformWeight (fam.1 _ (e i).property) U compact pos (r i)
  let W := 1+∑ i, V i
  have wp : 1 ≤ W := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (vp i))
  let D := Z*(2*W)*C
  let H := max (1+(m : ℝ)) (2*D)
  have hp : 1 ≤ H := le_max_of_le_left (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have mh : (m : ℝ) ≤ H := le_max_of_le_left (le_add_of_nonneg_left zero_le_one)
  have dh : 2*D ≤ H := le_max_right _ _
  refine ⟨2*W,H,by linarith,hp,?_⟩
  intro u P t T J R A' d mass tu dist tube full js tune cap amp
  obtain ⟨i,l,ml,g⟩ := full
  have jp := (N.entropyPositive h.1 (d.pos i)).trans (d.paid i)
  have tp := d.scale
  have size (k) : 2*P.x k ≤ T := by
    obtain ⟨j,q'⟩ := d.member k
    obtain ⟨p',_,f⟩ := w k _ (d.loc k) j
    have v : V k ≤ W := (Finset.single_le_sum (fun i _ => zero_le_one.trans (vp i))
      (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
    have y := f.trans (mul_le_mul_of_nonneg_right v p'.le)
    rw [q']
    refine le_trans ?_ (tube k j.val.val j.val.property)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_iff₀ p']
    exact (le_mul_of_one_le_left (d.pos k j.val.val).le y).trans_eq (by ring)
  have t' : 0 ≤ T := (d.pos i l).le.trans (d.tube i l ml)
  refine ⟨d,mass,?_,?_,size,tune,cap,amp⟩
  · have z := zero_le_one.trans zp
    have x := zero_le_one.trans wp
    have y := b _ _ _ _ _ d tu dist i l ml
    rw [mass] at y
    have f : T ≤ D*(t+J) := g.trans ((mul_le_mul_of_nonneg_left y (by positivity :
      0 ≤ Z*(2*W))).trans_eq (mul_assoc _ _ _).symm)
    linarith only [f,mul_le_mul_of_nonneg_right dh tp.le,mul_le_mul_of_nonneg_right dh jp,js]
  rw [← mass]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mh t')
  have z : ∑ i, P.x i ≤ ∑ _i : Fin m, T :=
    Finset.sum_le_sum fun i _ => by linarith only [P.pos i,size i]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using! z

end SpatialBarrier.Network

end


/-! ### TraceHighSample (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {u v : Fin m → S → ℝ}

open Equiv
variable {α : Type*} [Fintype α]

structure SampleTable (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (o : ι → S) (p : ∀ i, E → ↥(e i).val) (r : ∀ i, ↥(e i).val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (u : Fin m → S → ℝ)
    (P : DrawTable m ι α) (T J R A' : ℝ) (s : ι → Fin m) : Prop where
  loc : P.scale ∈ scaleWindow
  slot : ∀ i, (P.rows i).slot = s
  data : ∀ i, N.LinkDraw e o p r U q L M n u (P.rows i) P.t T J
  mass : ∀ i, ∑ k, (P.rows i).x k = P.t
  tuning : ∀ i j, R ≤ (P.rows i).K j
  cap : ∀ i j, (P.rows i).B j ≤ A'
  amp : ∀ i j, (P.rows i).P j ≤ A'

theorem Balanced.assignedBand (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    {Z : ℝ} (zp : 1 ≤ Z) :
    ∃ W H : ℝ, 1 ≤ W ∧ 1 ≤ H ∧
      ∀ (u : Fin m → S → ℝ) (σ : Perm (Fin m)) (P : DrawTable m ι α) (t : ι → Fin m)
        (T J R A' : ℝ),
      N.SampleTable e o p r U q L M n (u ∘ σ) P T J (R*H) A' t → T ≤ 1 →
      (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
      (∀ i, ∀ l ∈ A, W*u i l ≤ T) →
      (∃ i, ∃ l ∈ A, T ≤ Z*W*u i l) → H*J ≤ T →
      N.InBand e o p r U q L M n (u ∘ σ) P T J R H A' t := by
  obtain ⟨W,H,wp,hp,b⟩ := h.primaryBand (o := o) (r := r) (n := n)
    fam pick c cut lp mp compact pos zp
  refine ⟨W,H,wp,hp,?_⟩
  intro u σ P t T J R A' d tu dist tube full js
  obtain ⟨i,l,ml,x⟩ := full
  refine ⟨d.loc,d.slot,fun j => ?_⟩
  exact b _ _ _ _ _ _ _ (d.data j) (d.mass j) tu
    (fun k y => dist (σ k) (σ y)) (fun k => tube (σ k))
    ⟨σ.symm i,l,ml,by simpa only [Function.comp_apply,σ.apply_symm_apply] using! x⟩
    js (d.tuning j) (d.cap j) (d.amp j)

end SpatialBarrier.Network

end


/-! ### YieldVelocity (Part14) -/


section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ}

theorem yieldVelocity {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (i : S) (f : F → ℝ) (v : S → ℝ)
    (zero : HasFDerivAt (fun y => ∑ k, N.faceYield A F y M n i k * f k)
      (0 : (S → ℝ) →L[ℝ] ℝ) u) :
    ∑ k, f k * fderiv ℝ (fun y => N.faceYield A F y M n i k) u v = 0 := by
  have d := faceSmooth c p ub n
  have a : HasFDerivAt (fun y => ∑ k, N.faceYield A F y M n i k * f k)
      (∑ k, f k • fderiv ℝ (fun y => N.faceYield A F y M n i k) u) u := by
    apply HasFDerivAt.fun_sum
    intro k _
    have z := contDiffAt_pi.mp (contDiffAt_pi.mp d i) k
    exact (z.differentiableAt (by decide)).hasFDerivAt.mul_const _
  simpa [sum_apply] using! DFunLike.congr_fun (a.unique zero) v

end SpatialBarrier.Network

end


/-! ### FaceSelector (Part14) -/


section

open Filter Topology SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E J : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {A : Finset S} {F : Finset (Finset A)} {m : ℕ}

theorem faceSelector [Finite J] (N : Network S E) (Y : A → F → ℕ)
    (e : Fin m ≃ ↥F) (v : J → F → ℤ) (B : ℝ) :
    ∃ (G : (Fin m → ℝ) → ℝ) (L D H M : ℝ), ValidPrice G L D H M ∧
      0 ≤ H ∧ G 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin m) →
        (∑ i, x i) ≤ G x ∧ N.GapTest A F Y (x ∘ e.symm) (groupGradient e G x) B ∧
        ∀ j, (0 < groupGradient e G x (castDirection (v j)) →
            B < logScore (x ∘ e.symm) (v j)) ∧
          |groupGradient e G x (castDirection (v j)) - logScore (x ∘ e.symm) (v j)| ≤ L := by
  let W := fun a => expandCounts (ambientCounts Y) (projection A (N.dst a))
  let U : S × E × Bool → F → ℤ := fun z =>
    if z.2.2 then exponentGap (W z.2.1) (ambientCounts Y z.1)
    else exponentGap (ambientCounts Y z.1) (W z.2.1)
  obtain ⟨G,L,D,H,M,a,b,c,h⟩ := groupSelector e (Sum.elim v U) B
  refine ⟨G,L,D,H,M,a,b,c,?_⟩
  filter_upwards [h] with x t p
  obtain ⟨s,f⟩ := t p
  refine ⟨s,?_,fun j => f (.inl j)⟩
  intro i j
  exact ⟨(f (.inr (i,j,true))).1,(f (.inr (i,j,false))).1⟩

end SpatialBarrier.Network

end


/-! ### ResidentCancellation (Part14) -/


section

open Filter Topology SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E J : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {m : ℕ}

theorem Balanced.residentCancellation [Finite J] (h : N.Balanced q) {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (e : Fin m ≃ ↥F) (v : J → F → ℤ) (B : ℝ) {V : ℝ} (vp : 1 ≤ V) :
    ∃ (G : (Fin m → ℝ) → ℝ) (R D H W ε C : ℝ), ValidPrice G R D H W ∧
      0 ≤ H ∧ G 0 = 0 ∧ 0 < ε ∧ 1 ≤ C ∧
      ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin m) →
        (∑ i, x i) ≤ G x ∧
        (∀ j, (0 < groupGradient e G x (castDirection (v j)) →
          B < logScore (x ∘ e.symm) (v j)) ∧
          |groupGradient e G x (castDirection (v j)) - logScore (x ∘ e.symm) (v j)| ≤ R) ∧
        ∀ (u : S → ℝ) (Z : ℝ), (∀ j, 0 < u j) →
          (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
          (∀ j ∈ A, u j ≤ ε) → N.dissipation u q ≤ Z →
          (∀ k : F, ∃ j ∈ k.val, TwoWay V Z (u j.val) (x (e.symm k))) →
          ∀ i ∈ donors A F, C*Z < u i →
          ∀ w : S → ℝ, (∀ j, j ∉ A → 0 < w j) → (∀ j, j ∉ A → w j < M j) →
          ∀ (n : ℕ) (ξ : S → ℝ), (∑ k : F, ScaleData.slopeField G (e.symm k) x *
            fderiv ℝ (fun y => N.faceYield A F y M n i k) w ξ) = 0 := by
  classical
  let T := donors A F
  choose b a d ap dp law using fun i : T => h.residentTie fam c leaf lp mp i.val i.property vp
  obtain ⟨ε,t,small⟩ := Frame.commonSmall a ap
  let C := 1 + ∑ i, d i
  have dn (i) := zero_le_one.trans (dp i)
  have cp : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => dn i)
  let B' := max B (∑ i, |b i|)
  obtain ⟨G,R,D,H,W,g,y,z,r⟩ := N.faceSelector Y e v B'
  refine ⟨G,R,D,H,W,ε,C,g,y,z,t,cp,?_⟩
  have u1 : ∀ᶠ x : Fin m → ℝ in 𝓝 0, ∀ i, x i ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i : Continuous (fun x : Fin m → ℝ => x i)).continuousAt
      (x := 0)).eventually (ge_mem_nhds (by simp))
  filter_upwards [r,u1] with x s l xp
  obtain ⟨size,gap,w⟩ := s xp
  refine ⟨size,fun j => ⟨fun q => (le_max_left _ _).trans_lt ((w j).1 q),(w j).2⟩,?_⟩
  intro u Z up lo ub sm paid rep i m big y yp yb n ξ
  let j : T := ⟨i,m⟩
  have bj : b j ≤ B' := ((le_abs_self _).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (b k)) (Finset.mem_univ j))).trans (le_max_right _ _)
  have dj : d j ≤ C := (Finset.single_le_sum (fun k _ => dn k) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)
  have q : N.GapTest A F Y (x ∘ e.symm) (groupGradient e G x) (b j) :=
    fun i a => ⟨fun h => bj.trans_lt ((gap i a).1 h),fun h => bj.trans_lt ((gap i a).2 h)⟩
  have der := law j u (x ∘ e.symm) Z up lo ub (fun k t => (sm k t).trans (small j).le)
    (fun k => xp (e.symm k)) (fun k => l (e.symm k)) paid
    ((mul_le_mul_of_nonneg_right dj ((N.entropyPositive h.1 up).trans paid)).trans_lt big)
    rep _ q y yp yb n
  have f := yieldVelocity c yp (fun k t => (yb k t).le) n i
    (fun k => groupGradient e G x (Pi.single k 1)) ξ der
  simpa only [groupSlope] using! f

end SpatialBarrier.Network

end


/-! ### LinkSelector (Part14) -/


section

open Filter Topology SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q L M : S → ℝ} {m : ℕ}

theorem Balanced.linkSelector (h : N.Balanced q) {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (e : Fin m ≃ ↥F) (P : Finset (S → ℕ)) (B : ℝ) {V : ℝ} (vp : 1 ≤ V) :
    ∃ (G : (Fin m → ℝ) → ℝ) (R D H W ε C : ℝ), ValidPrice G R D H W ∧
      0 ≤ H ∧ G 0 = 0 ∧ 0 < ε ∧ 1 ≤ C ∧
      ∀ᶠ x in 𝓝 0, x ∈ positiveCone (Fin m) →
        (∑ i, x i) ≤ G x ∧
        N.GapTest A F Y (x ∘ e.symm) (groupGradient e G x) B ∧
        LinkTest P Y (x ∘ e.symm) (groupGradient e G x) B ∧
        ∀ (u : S → ℝ) (Z : ℝ), (∀ j, 0 < u j) →
          (∀ j, j ∉ A → L j ≤ u j) → (∀ j, j ∉ A → u j ≤ M j) →
          (∀ j ∈ A, u j ≤ ε) → N.dissipation u q ≤ Z →
          (∀ k : F, ∃ j ∈ k.val, TwoWay V Z (u j.val) (x (e.symm k))) →
          ∀ i ∈ donors A F, C*Z < u i →
          ∀ w : S → ℝ, (∀ j, j ∉ A → 0 < w j) → (∀ j, j ∉ A → w j < M j) →
          ∀ (n : ℕ) (ξ : S → ℝ), (∑ k : F, ScaleData.slopeField G (e.symm k) x *
            fderiv ℝ (fun y => N.faceYield A F y M n i k) w ξ) = 0 := by
  classical
  let W := fun a => expandCounts (ambientCounts Y) (projection A (N.dst a))
  let U : S × E × Bool → F → ℤ := fun z =>
    if z.2.2 then exponentGap (W z.2.1) (ambientCounts Y z.1)
    else exponentGap (ambientCounts Y z.1) (W z.2.1)
  let V' := fun z : P × P => linkGap Y z.1.val z.2.val
  obtain ⟨G,R,D,H,Q,ε,C,g,y,z,t,cp,w⟩ :=
    h.residentCancellation fam c leaf lp mp e (Sum.elim V' U) B vp
  refine ⟨G,R,D,H,Q,ε,C,g,y,z,t,cp,?_⟩
  filter_upwards [w] with x a p
  obtain ⟨s,f,r⟩ := a p
  refine ⟨s,?_,?_,r⟩
  · intro i j
    exact ⟨(f (.inr (i,j,true))).1,(f (.inr (i,j,false))).1⟩
  intro i b j d
  exact (f (.inl (⟨i,b⟩,⟨j,d⟩))).1

end SpatialBarrier.Network

end


/-! ### TraceHighExact (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {u v : Fin m → S → ℝ}

open Equiv MeasureTheory Filter Topology
variable [Fintype ι] {α : Type*} [Fintype α]
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [Nonempty (Fin m)]

def ExactCountBound (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (o : ι → S) (p : ∀ i, E → ↥(e i).val) (r : ∀ i, ↥(e i).val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (I : Finset (Fin m))
    (ν : Measure ℝ) (α : Type*) (Ω : Type*) [Fintype α] [MeasurableSpace Ω]
    (P : Finset (S → ℕ)) (V₀ Z₀ : ℝ) : Prop :=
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
      ∃ C R S' : ℝ, 1 ≤ C ∧ 0 ≤ R ∧ 1 ≤ S' ∧
      ∀ A' H₀ : ℝ, 0 ≤ A' → 1 ≤ H₀ → ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ y ∈ P, ∀ (u : Fin m → S → ℝ) (T J Z δ : ℝ)
        (μ : Perm (Fin m) → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
        (s₀ : ι → Fin m) (d : Perm (Fin m) → Ω → DrawTable m ι α),
        0 < T → T ≤ ε → 0 < Z → Z ≤ T^2 → 0 ≤ J → S'*J ≤ T → 0 < δ →
        (∀ x ∈ N.linkage A y, 2 ≤ ∑ i ∈ A, x i → ∀ j,
          C*J*T < monomial (missingPart A (u j)) x ∧ monomial (missingPart A (u j)) x ≤ Z ∧
          Z ≤ H₀ * monomial (missingPart A (u j)) x) →
        (∀ j l i, |√(u j i)-√(u l i)| ≤ √J) →
        (∀ i, ∀ l ∈ A, W*u i l ≤ T) → (∃ i, ∃ l ∈ A, T ≤ Z₀*W*u i l) →
        (∀ σ, FiniteDraw (μ σ) (d σ)) →
        (∀ σ : Perm (Fin m), ∀ᵐ x ∂μ σ, N.SampleTable e o p r U q L M n (u ∘ σ) (d σ x) T J R A' s₀) →
        0 ≤ (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ x,
          ∑ i, (d σ x).W G I ν δ * countSlope (d σ x).active G (d σ x).a i *
            N.linkField A y F (u (σ i)) M n (e i) ∂μ σ) + K*J

set_option maxHeartbeats 600000 in
theorem Balanced.exactCount (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (leaf : ∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1)
    (cut : ∀ f, touches A (N.src f) ↔ touches A (N.dst f))
    (P : Finset (S → ℕ)) (s : ∀ y ∈ P, ∀ i, i ∉ A → y i = 0)
    (high : ∀ y ∈ P, 2 ≤ ∑ i ∈ A, y i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i) (n : ℕ)
    (supp : ∀ᵐ x ∂ν, x ∈ scaleWindow) (I : Finset (Fin m))
    (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {V₀ Z₀ : ℝ} (vp : 1 ≤ V₀) (z₀ : 1 ≤ Z₀) :
    N.ExactCountBound e o p r U q L M n I ν α Ω P V₀ Z₀ := by
  unfold ExactCountBound
  classical
  obtain ⟨W₀,H,w₀,hp,primary⟩ := h.assignedBand (o := o) (r := r) (α := α) (n := n)
    fam pick c cut lp mp compact pos z₀
  refine ⟨W₀,w₀,?_⟩
  have physical (j : P) := h.physicalCount (o := o) (r := r) (α := α) (Ω := Ω)
    fam pick c leaf cut (s _ j.property) (high _ j.property) lp mp compact pos ub n supp I mark
  unfold PhysicalCountBound at physical
  choose b signs using physical
  let Q := P.biUnion (N.linkage A)
  let B₀ := ∑ j, |b j|
  obtain ⟨G,X,D,V,U',ρ,B,g,pp,gz,ρp,bp,sel⟩ := h.linkSelector fam c leaf lp mp e Q B₀ vp
  refine ⟨G,X,D,V,U',ρ,B,g,pp,gz,ρp,bp,?_,?_⟩
  · filter_upwards [sel] with x hx
    exact fun q => ⟨(hx q).1,(hx q).2.2.2⟩
  choose C R S' cp rp sp ok using fun j => signs j G X D V U' g
  let C₀ := 1+∑ j, C j
  let R₀ := ∑ j, R j
  let S₀ := max H (1+∑ j, S' j)
  have hC (j) := zero_le_one.trans (cp j)
  have hS (j) := zero_le_one.trans (sp j)
  have h₁ := zero_le_one.trans hp
  have l₁ : H ≤ S₀ := le_max_left _ _
  refine ⟨C₀,R₀*H,S₀,le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j),
    mul_nonneg (Finset.sum_nonneg fun j _ => rp j) h₁,hp.trans l₁,?_⟩
  intro A' H₀ ap h₀
  choose ε K ep kp z using fun j => ok j H A' H₀ hp ap h₀
  obtain ⟨η,ηp,small⟩ := Frame.commonSmall ε ep
  obtain ⟨δ₀,δp,margin⟩ := Metric.eventually_nhds_iff.mp sel
  obtain ⟨W,wp,mass⟩ := drawMass (o := o) (r := r) (p := p) (q := q) (L := L)
    c compact pos ub mp n
  obtain ⟨τ,tau,tube⟩ := priceSmall g H A' W
  refine ⟨min η (min τ (δ₀/2)),∑ j, K j,lt_min ηp (lt_min tau (half_pos δp)),
    Finset.sum_nonneg fun j _ => kp j,?_⟩
  intro y m' u T J Z δ μ inst s₀ d tp sm zp zt jp js dp big dist bound full measure data
  let j : P := ⟨y,m'⟩
  have bj : b j ≤ B₀ := (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (b i)) (Finset.mem_univ j))
  have cj : C j ≤ C₀ := (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left zero_le_one)
  have rj : R j ≤ R₀ := Finset.single_le_sum (fun i _ => rp i) (Finset.mem_univ j)
  have sj : S' j ≤ S₀ := le_max_of_le_right
    ((Finset.single_le_sum (fun i _ => hS i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one))
  have kj : K j ≤ ∑ i, K i := Finset.single_le_sum (fun i _ => kp i) (Finset.mem_univ j)
  have sub : N.linkage A y ⊆ Q := Finset.subset_biUnion_of_mem _ m'
  obtain ⟨t₁,t₂⟩ := le_min_iff.mp sm
  obtain ⟨t₃,t₄⟩ := le_min_iff.mp t₂
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right kj jp))
  refine z j u T J Z δ Q μ s₀ d tp (t₁.trans (small j).le) zp zt jp
    ((mul_le_mul_of_nonneg_right sj jp).trans js) dp
    (fun a ma deg i => ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cj jp)
      tp.le).trans_lt (big a ma deg i).1,(big a ma deg i).2⟩) dist sub measure ?_
  intro σ
  filter_upwards [data σ] with x hx
  have t' := tube T tp t₃
  have tu : T ≤ 1 := by linarith only [t'.two,tp]
  have p' := primary _ σ _ _ _ _ R₀ _ hx tu dist bound full
    ((mul_le_mul_of_nonneg_right l₁ jp).trans js)
  have l := p'.weaken rj h₁
  have w := mass _ _ _ _ _ (l.data (d σ x).patch).physical
  obtain ⟨xp,norm⟩ := l.anchor g (tube T tp t₃) hp wp ap (rp j) w supp
  obtain ⟨_,gap,test,_⟩ := margin (y := (d σ x).z)
    (by rw [dist_zero_right]; exact norm.trans_lt (t₄.trans_lt (half_lt_self δp))) xp
  exact ⟨l,fun i a => ⟨fun v => bj.trans_lt ((gap i a).1 v),fun v => bj.trans_lt ((gap i a).2 v)⟩,
    fun a ma u' mu' v => bj.trans_lt (test a ma u' mu' v)⟩

end SpatialBarrier.Network

end


/-! ### TraceHighConstructor (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network.Selection

variable {S E β ι : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {m : ℕ}
    {e : Fin m ≃ ↥F} {U : Set (S → ℝ)}
    (D : Selection N A F e (fun _ : Fin m → β => ι)) (d : D.Regular U)
    (l : ∀ i, ↥(e i).val) (u : Fin m → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)

noncomputable def sample (a : Fin m → β) (x : ℝ)
    (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (l : ∀ i, ↥(e i).val) : DrawTable m ι (Fin m → β) where
  rows := (D.raw l u).atPoint D.T (d.positive l hu up)
  law := ⟨(D.raw l u).p,(d.closed l hu (fun i j => (up i j).le)).prob,
    D.patchMass l u (fun i => (d.patch _ (hu i)).2.1)⟩
  patch := a
  t := (D.raw l u).total
  scale := x

theorem sampleWeight [Fintype ι] (a : Fin m → β) (x : ℝ)
    (G : (Fin m → ℝ) → ℝ) (I : Finset (Fin m)) (δ : ℝ) :
    (D.sample u a x d hu up l).W G I doubleLaw δ =
      outerWeight δ ((D.raw l u).mean D.T G I) := by
  rfl

theorem sampleData [Nonempty (Fin m)] (a : Fin m → β) (x : ℝ) (hx : x ∈ scaleWindow)
    (o : ι → S) (s : ι → Fin m)
    (slot : ∀ a, (D.T a).slot = s) (donor : ∀ a, D.donor a = o)
    (eligible : ∀ i, o i ∈ N.capableRow A F (e (s i)))
    {q L : S → ℝ} {T J R A' : ℝ}
    (low : ∀ i j, j ∉ A → L j ≤ u i j) (hi : ∀ i, u i ≤ D.cap)
    (tube : ∀ i j, j ∈ A → u i j ≤ T) (paid : ∀ i, N.dissipation (u i) q ≤ J)
    (tune : ∀ a i, R ≤ (D.T a).K i) (cap : ∀ a i, (D.T a).B i ≤ A')
    (amp : ∀ a i, (D.T a).P i ≤ A') :
    N.SampleTable e o (fun i => D.pick (e i)) (fun i => D.root (e i))
      U q L D.cap D.level u (D.sample u a x d hu up l) T J R A' s := by
  refine ⟨hx,slot,?_,fun _ => rfl,tune,cap,amp⟩
  intro b
  have pos := (d.positive l hu up).xp
  have short (i) : (D.raw l u).x i ≤ (D.raw l u).total :=
    Finset.single_le_sum (f := (D.raw l u).x) (fun j _ => (pos j).le) (Finset.mem_univ i)
  have tp := (pos (Classical.arbitrary (Fin m))).trans_le (short _)
  refine ⟨hu,up,low,hi,tube,paid,fun i => ⟨l i,rfl⟩,?_,?_,?_,tp,short⟩
  · intro i
    change o i ∈ N.capableRow A F (e ((D.T b).slot i))
    rw [slot]
    exact eligible i
  · intro i
    change u ((D.T b).slot i) (D.donor b i) = u ((D.T b).slot i) (o i)
    rw [donor]
  intro i
  change N.faceYield A F (u ((D.T b).slot i)) D.cap D.level (D.donor b i) (e ((D.T b).slot i)) =
    N.faceYield A F (u ((D.T b).slot i)) D.cap D.level (o i) (e ((D.T b).slot i))
  rw [donor]

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighMenu (Part14) -/


section

open Real Set Filter MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network.Selection

variable {S E β ι Ω : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {m : ℕ}
    {e : Fin m ≃ ↥F} {U : Set (S → ℝ)}
    (D : Selection N A F e (fun _ : Fin m → β => ι)) (d : D.Regular U)
    (u : Fin m → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    [MeasurableSpace Ω] [Nonempty (Fin m)]

theorem sampleFinite (μ : Measure Ω)
    (l : Ω → ∀ i, ↥(e i).val) (a : Ω → Fin m → β) (x : Ω → ℝ)
    (lm : ∀ b, MeasurableSet {ω | l ω = b})
    (am : ∀ b, MeasurableSet {ω | a ω = b})
    (xm : Measurable x) (supp : ∀ᵐ ω ∂μ, x ω ∈ scaleWindow) :
    FiniteDraw μ (fun ω => D.sample u (a ω) (x ω) d hu up (l ω)) := by
  classical
  let B := (∀ i, ↥(e i).val) × (Fin m → β)
  let E' := Fintype.equivFin B
  refine ⟨Fintype.card B,fun i => D.sample u (E'.symm i).2 0 d hu up (E'.symm i).1,
    fun ω => E' (l ω,a ω),x,?_,?_,xm,supp,?_⟩
  · intro i
    have p := (d.positive (E'.symm i).1 hu up).xp
    have l' (j) := Finset.single_le_sum (f := (D.raw (E'.symm i).1 u).x)
      (fun k _ => (p k).le) (Finset.mem_univ j)
    exact (p (Classical.arbitrary (Fin m))).trans_le (l' _)
  · intro i
    have eq : {ω | E' (l ω,a ω) = i} =
        {ω | l ω = (E'.symm i).1} ∩ {ω | a ω = (E'.symm i).2} := by
      ext ω
      simp only [mem_ofPred_eq,mem_inter_iff,← E'.eq_symm_apply]
      exact Prod.ext_iff
    rw [eq]
    exact (lm _).inter (am _)
  refine Eventually.of_forall fun ω => ?_
  have eq (b : B) : D.sample u b.2 (x ω) d hu up b.1 =
      {D.sample u (E'.symm (E' b)).2 0 d hu up (E'.symm (E' b)).1 with scale := x ω} := by
    rw [E'.symm_apply_apply]
    rfl
  exact eq (l ω,a ω)

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgePatches (Part14) -/


section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable [Fintype β] {U : Set (S → ℝ)}

theorem regular {Y : A → F → ℕ} (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.Picks A k.val (D.pick k))
    (u : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i) (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ D.cap i)
    (don : ∀ a i, D.donor a i ∈ N.capableRow A F (e ((D.T a).slot i)))
    {H : ℝ} (b : ∀ k : F, ∀ i ∈ N.capableRow A F k, ∀ x ∈ U,
      0 < N.faceYield A F x D.cap D.level i k ∧ N.faceYield A F x D.cap D.level i k ≤ H)
    (size : ∀ a i, H ≤ (D.T a).w i)
    (pn : ∀ b x, 0 ≤ D.patch b x)
    (part : ∀ x ∈ U, (∀ b, ContDiffAt ℝ ∞ (D.patch b) x) ∧
      ∀ᶠ v in 𝓝 x, ∑ b, D.patch b v = 1)
    (cut : ∀ x ∈ U, 0 ≤ D.cut x ∧ D.cut x ≤ 1 ∧ ContDiffAt ℝ ∞ D.cut x) :
    D.Regular U := by
  have m (j) (x) (hx : x ∈ U) :=
    (pk (e j)).weight (fam.1 _ (e j).property) (u x hx) (D.root (e j))
  refine ⟨?_,fun j x hx => (m j x hx).2.1,fun j x hx => (m j x hx).2.2.2,?_,
    fun x hx => faceSmooth c (u x hx) (ub x hx) D.level,?_,cut⟩
  · intro j x hx i
    have t := m j x hx
    exact ⟨t.1 i,(Finset.single_le_sum (fun k _ => (t.1 k).le)
      (Finset.mem_univ i)).trans_eq t.2.1⟩
  · intro a i x hx
    have t := b _ _ (don a i) x hx
    exact ⟨t.1,t.2.trans (size a i)⟩
  intro x hx
  exact ⟨fun l => pn l x,(part x hx).2.self_of_nhds,(part x hx).1⟩

end SpatialBarrier.Network.Selection

end


/-! ### FiniteWeights (Part14) -/


section

open Filter Topology Real
open scoped ContDiff
namespace SpatialBarrier

theorem finiteWeights {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : Type*} [Fintype J] (w : J → X → ℝ) (p : ∀ j y, 0 ≤ w j y)
    (x : X) (sm : ∀ j, ContDiffAt ℝ ∞ (w j) x)
    (a : ∃ j, 0 < w j x) :
    (∀ j, ContDiffAt ℝ ∞ (fun z => w j z / ∑ k, w k z) x) ∧
    ∀ᶠ z in 𝓝 x, ∑ j, w j z / (∑ k, w k z) = 1 := by
  obtain ⟨j,b⟩ := a
  have u : 0 < ∑ k, w k x :=
    b.trans_le (Finset.single_le_sum (fun i _ => p i x) (Finset.mem_univ j))
  have d : ContDiffAt ℝ ∞ (fun z => ∑ k, w k z) x := by fun_prop
  refine ⟨fun i => (sm i).div d u.ne',?_⟩
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds u)] with z h
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ h.ne'

noncomputable def lengthWeight {S : Type*} [Fintype S] (B : (S → ℝ) → S → S → ℝ)
    (l v : S → ℝ) := ∏ i, smoothTransition (-(∑ j, B v i j * l j) - 1)

variable {S : Type*} [Fintype S] {B : (S → ℝ) → S → S → ℝ}

theorem lengthSmooth {v : S → ℝ} (h : ContDiffAt ℝ ∞ B v) (l : S → ℝ) :
    ContDiffAt ℝ ∞ (lengthWeight B l) v := by
  have d : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold lengthWeight
  fun_prop

theorem lengthActive {l v : S → ℝ} (a : lengthWeight B l v ≠ 0) :
    ∀ i, ∑ j, B v i j * l j ≤ -1 := by
  intro i
  by_contra! h
  exact a (Finset.prod_eq_zero (Finset.mem_univ i)
    (smoothTransition.zero_of_nonpos (by linarith)))

end SpatialBarrier

end


/-! ### PatchLengths (Part14) -/


section

open Filter Topology Real Set
open scoped ContDiff
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M : S → ℝ}

theorem patchLengths {Y : A → F → ℕ}
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    {K : Set (S → ℝ)} (compact : IsCompact K)
    (p : ∀ u ∈ K, ∀ i, i ∉ A → 0 < u i) (ub : ∀ u ∈ K, ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) :
    ∃ (T : Finset K) (l : T → S → ℝ) (w : T → (S → ℝ) → ℝ),
      (∀ a i, 0 < l a i) ∧ (∀ a v, 0 ≤ w a v) ∧
      (∀ u ∈ K, (∀ a, ContDiffAt ℝ ∞ (w a) u) ∧ ∀ᶠ v in 𝓝 u, ∑ a, w a v = 1) ∧
      ∀ a v, w a v ≠ 0 → ∀ i, ∑ j, N.donorMatrix A (donors A F)
        (N.singletonRates A v) (N.rateScale A M) n i j * l a j ≤ -1 := by
  classical
  let B := fun v => N.donorMatrix A (donors A F) (N.singletonRates A v) (N.rateScale A M) n
  choose L pos law using fun x : K => physicalLengths c (p x x.property) (ub x x.property) n
  let U := fun x : K => {v | ∀ i, ∑ j, B v i j * L x j ≤ -1}
  obtain ⟨T,cov⟩ := compact.elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩)
    (fun x hx => law ⟨x,hx⟩)
  let l := fun a : T => fun i => L a.val i * 2
  let f := fun a : T => lengthWeight B (l a)
  have fp (a v) : 0 ≤ f a v := Finset.prod_nonneg fun i _ => smoothTransition.nonneg _
  let w := fun a v => f a v / ∑ b, f b v
  refine ⟨T,l,w,fun a i => mul_pos (pos _ i) (by norm_num),
    fun a v => div_nonneg (fp a v) (Finset.sum_nonneg fun b _ => fp b v),?_,?_⟩
  · intro x hx
    obtain ⟨a,m,r⟩ := Set.mem_iUnion₂.mp (cov hx)
    have b : f ⟨a,m⟩ x = 1 := by
      refine Finset.prod_eq_one fun i _ => smoothTransition.one_of_one_le ?_
      change 1 ≤ -(∑ j, B x i j * (L a j * 2)) - 1
      simp only [← mul_assoc,← Finset.sum_mul]
      linarith only [show ∑ j, B x i j * L a j ≤ -1 from r i]
    exact finiteWeights f fp x
      (fun j => lengthSmooth (matrixSmooth (donors A F) (p x hx) (ub x hx) n) (l j))
      ⟨⟨a,m⟩,zero_lt_one.trans_eq b.symm⟩
  · intro a v h
    apply lengthActive
    intro z
    exact h (by change f a v = 0 at z; simp [w,z])

end SpatialBarrier.Network

end


/-! ### ChartBridgeTemplate (Part14) -/


section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}

abbrev PatchColumns (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (e : Fin n ≃ ↥F) := Σ j : Fin n, ↥(N.capableRow A F (e j))

structure PatchData (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (m : ℕ) (U : Set (S → ℝ)) (β : Type*) [Fintype β] where
  length : β → S → ℝ
  weight : β → (S → ℝ) → ℝ
  ceiling : ℝ
  lp : ∀ a i, 0 < length a i
  wp : ∀ a v, 0 ≤ weight a v
  partition : ∀ x ∈ U, (∀ b, ContDiffAt ℝ ∞ (weight b) x) ∧
    ∀ᶠ v in 𝓝 x, ∑ b, weight b v = 1
  paid : ∀ a v, weight a v ≠ 0 → ∀ i, ∑ j, N.donorMatrix A (donors A F)
    (N.singletonRates A v) (N.rateScale A M) m i j * length a j ≤ -1
  cp : 0 ≤ ceiling
  bound : ∀ k : F, ∀ i ∈ N.capableRow A F k, ∀ x ∈ U,
    0 < N.faceYield A F x M m i k ∧ N.faceYield A F x M m i k ≤ ceiling

variable {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}

theorem patchData {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (compact : IsCompact U) (p : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i)
    (mp : ∀ i, i ∉ A → 0 < M i) (level : ℕ) :
    ∃ J : Finset U, Nonempty (PatchData N A F M level U J) := by
  obtain ⟨J,l,w,lp,wp,t,y⟩ := patchLengths c compact p ub level
  obtain ⟨H,h,b⟩ := selectionCeiling c compact p ub mp level
  exact ⟨J,⟨⟨l,w,H,lp,wp,t,y,h,b⟩⟩⟩

variable [Fintype β] (d : PatchData N A F M m U β)
    (slot : Fin n ≃ ↥F) {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)

noncomputable def PatchData.template (a : Fin n → β) :
    ScaleData n (PatchColumns N A F slot) where
  x := fun _ => 1
  slot i := i.1
  B i := B*d.length (a i.1) i.2.val
  b := fun _ => 0
  K i := K*d.length (a i.1) i.2.val
  P i := P*d.length (a i.1) i.2.val
  w := fun _ => d.ceiling
  pos := fun _ => one_pos
  big i := mul_lt_mul_of_pos_right big (d.lp (a i.1) i.2.val)
  bp := fun _ => le_rfl
  kp := fun _ => (mul_pos kp (d.lp _ _)).le
  pp := fun _ => mul_pos pp (d.lp _ _)
  wp := fun _ => d.cp

theorem PatchData.kpos (a : Fin n → β) (i : PatchColumns N A F slot) :
    0 < (d.template slot kp big pp a).K i := mul_pos kp (d.lp _ _)

end SpatialBarrier.Network

end


/-! ### ChartBridgeBundle (Part14) -/


section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (χ : (S → ℝ) → ℝ)

noncomputable def PatchData.selection :
    Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e) where
  pick := p
  root := r
  cap := M
  level := m
  T := d.template e kp big pp
  donor _ i := i.2.val
  patch := d.weight
  cut := χ

theorem PatchData.ready {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.Picks A k.val (p k))
    (u : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i) (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i)
    (cut : ∀ x ∈ U, 0 ≤ χ x ∧ χ x ≤ 1 ∧ ContDiffAt ℝ ∞ χ x) :
    (d.selection e p r kp big pp χ).Regular U :=
  Selection.regular _ fam c pk u ub (fun _ i => i.2.property)
    d.bound (fun _ _ => le_rfl) d.wp d.partition cut

end SpatialBarrier.Network

end


/-! ### TraceHighTune (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {m n : ℕ}
    {e : Fin m ≃ ↥F} {U : Set (S → ℝ)} {M : S → ℝ}

theorem PatchData.tune (d : PatchData N A F M n U β) {R : ℝ} (rp : 0 ≤ R) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K B P : ℝ, K₀ ≤ K → K < B → 0 < P →
      ∃ A' : ℝ, 0 ≤ A' ∧ ∀ i j, R ≤ K*d.length i j ∧
        B*d.length i j ≤ A' ∧ P*d.length i j ≤ A' := by
  let f (x : β × S) := d.length x.1 x.2
  have fp (x) : 0 < f x := d.lp _ _
  obtain ⟨δ,dp,low⟩ := Frame.commonSmall f fp
  let L := ∑ x, f x
  have lp : 0 ≤ L := Finset.sum_nonneg fun x _ => (fp x).le
  refine ⟨(R+1)/δ,by positivity,?_⟩
  intro K B P large big pp
  have kp := (div_pos (show 0 < R+1 by positivity) dp).trans_le large
  have bp := kp.trans big
  refine ⟨max B P * L,mul_nonneg (bp.le.trans (le_max_left _ _)) lp,?_⟩
  intro i j
  have high : d.length i j ≤ L :=
    Finset.single_le_sum (fun x _ => (fp x).le) (Finset.mem_univ (i,j))
  have h := (div_le_iff₀ dp).mp large
  have w (v : ℝ) (vp : 0 < v) (l : v ≤ max B P) : v*d.length i j ≤ max B P*L :=
    mul_le_mul l high (d.lp i j).le (vp.le.trans l)
  exact ⟨((le_add_of_nonneg_right zero_le_one).trans h).trans
    (mul_le_mul_of_nonneg_left (low (i,j)).le kp.le),w B bp (le_max_left _ _),
    w P pp (le_max_right _ _)⟩

end SpatialBarrier.Network

end


/-! ### TraceHighPhysicalPatch (Part14) -/


section

open Real Set SpatialBarrier.Frame Equiv MeasureTheory Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Network

variable {S E Ω β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ} {m n : ℕ}
    {e : Fin m ≃ ↥F} {p : ∀ k : F, E → k.val} {r : ∀ k : F, k.val}
    {U : Set (S → ℝ)} [MeasurableSpace Ω]

noncomputable def Selection.samplePrice {ι : Type*} [Fintype ι]
    (D : Selection N A F e (fun _ : Fin m → β => ι)) (d : D.Regular U)
    (u : Fin m → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (l : ∀ j, ↥(e j).val) (a : Fin m → β) (x : ℝ)
    (G : (Fin m → ℝ) → ℝ) (I : Finset (Fin m)) (δ : ℝ) (i : Fin m) :=
  outerWeight δ ((D.raw l u).mean D.T G I) *
    countSlope ((D.raw l u).atPoint D.T (d.positive l hu up) a) G (x*(D.raw l u).total) i

def PatchCountBound (N : Network S E) {A : Finset S} {F : Finset (Finset A)}
    (e : Fin m ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (n : ℕ) (I : Finset (Fin m))
    (Ω : Type*) [MeasurableSpace Ω] (P : Finset (S → ℕ)) (V₀ Z₀ : ℝ)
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
      ∀ y ∈ P, ∀ (u : Fin m → S → ℝ) (T J Z δ : ℝ)
        (μ : Perm (Fin m) → Measure Ω) [∀ σ, IsProbabilityMeasure (μ σ)]
        (l : Perm (Fin m) → Ω → ∀ i, ↥(e i).val)
        (a : Perm (Fin m) → Ω → Fin m → β) (x : Perm (Fin m) → Ω → ℝ),
        ∀ (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
        (∀ i j, j ∉ A → L j ≤ u i j) → (∀ i, u i ≤ M) →
        (∀ i, N.dissipation (u i) q ≤ J) →
        0 < T → T ≤ ε → 0 < Z → Z ≤ T^2 → 0 ≤ J → S'*J ≤ T → 0 < δ →
        (∀ b ∈ N.linkage A y, 2 ≤ ∑ i ∈ A, b i → ∀ j,
          C*J*T < monomial (missingPart A (u j)) b ∧ monomial (missingPart A (u j)) b ≤ Z ∧
          Z ≤ H₀ * monomial (missingPart A (u j)) b) →
        (∀ i j k, |√(u i k)-√(u j k)| ≤ √J) →
        (∀ i, ∀ j ∈ A, W*u i j ≤ T) → (∃ i, ∃ j ∈ A, T ≤ Z₀*W*u i j) →
        (∀ σ b, MeasurableSet {ζ | l σ ζ = b}) → (∀ σ b, MeasurableSet {ζ | a σ ζ = b}) →
        (∀ σ, Measurable (x σ)) → (∀ σ, ∀ᵐ ζ ∂μ σ, x σ ζ ∈ scaleWindow) →
        0 ≤ (FinLaw.uniform (Perm (Fin m))).avg (fun σ => ∫ ζ,
          ∑ i, D'.samplePrice h (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
              (l σ ζ) (a σ ζ) (x σ ζ) G I δ i *
            N.linkField A y F (u (σ i)) M n (e i) ∂μ σ) + C'*J

variable [Nonempty (Fin m)]

set_option maxHeartbeats 600000 in
theorem Balanced.patchCount (h : N.Balanced q)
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
    N.PatchCountBound e p r U q L M n I Ω P V₀ Z₀ d χ := by
  classical
  unfold PatchCountBound
  let o := fun i : PatchColumns N A F e => i.2.val
  let s₀ := fun i : PatchColumns N A F e => i.1
  have z := h.exactCount (e := e) (o := o) (r := fun i => r (e i)) (p := fun i => p (e i))
    (α := Fin m → β) (Ω := Ω) fam (fun i => pick (e i)) c leaf cut P s high
    lp mp compact pos ub n doubleSupport I mark vp z₀
  unfold ExactCountBound at z
  obtain ⟨W,wp,G,X,D,V,U',ρ,B,g,v,gz,ρp,bp,cancel,C,R,S',cp,rp,sp,t⟩ := z
  obtain ⟨K₀,kp₀,tune⟩ := d.tune rp
  refine ⟨W,wp,G,X,D,V,U',ρ,B,g,v,gz,ρp,bp,cancel,C,K₀,S',cp,kp₀,sp,?_⟩
  intro K B' P' kp big pp room
  let D' := d.selection e p r kp big pp χ
  have d' : D'.Regular U := d.ready e p r kp big pp χ fam c pick pos ub valid
  refine ⟨d',?_⟩
  intro H₀ h₀
  obtain ⟨A',ap,bound⟩ := tune _ _ _ room big pp
  obtain ⟨ε,C',ep,c'p,avg⟩ := t A' H₀ ap h₀
  refine ⟨ε,C',ep,c'p,?_⟩
  intro y hy u T J Z δ μ inst l a x hu up low hi paid tp sm zp zt jp js dp large dist tube
    full lm am xm supp
  let f (σ : Perm (Fin m)) (ζ : Ω) := D'.sample (u ∘ σ) (a σ ζ) (x σ ζ) d'
    (fun j => hu (σ j)) (fun j => up (σ j)) (l σ ζ)
  refine avg y hy u T J Z δ μ s₀ f tp sm zp zt jp js dp large dist tube full ?_ ?_
  · exact fun σ => D'.sampleFinite d' (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) _
      (l σ) (a σ) (x σ) (lm σ) (am σ) (xm σ) (supp σ)
  intro σ
  filter_upwards [supp σ] with ζ x'
  exact D'.sampleData d' (l σ ζ) (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
    (a σ ζ) (x σ ζ) x' o s₀ (fun _ => rfl) (fun _ => rfl) (fun i => i.2.property)
    (fun j => low (σ j)) (fun j => hi (σ j))
    (fun j k b => (le_mul_of_one_le_left (up (σ j) k).le wp).trans (tube (σ j) k b))
    (fun j => paid (σ j)) (fun v i => (bound (v i.1) i.2.val).1)
    (fun v i => (bound (v i.1) i.2.val).2.1) (fun v i => (bound (v i.1) i.2.val).2.2)

end SpatialBarrier.Network

end


/-! ### TraceHighRawCount (Part14) -/


section

open Real Set MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network.Selection

variable {S E β ι : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β] [Fintype ι]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {D : Selection N A F e (fun _ : Fin n → β => ι)}
    {u : Fin n → S → ℝ} {k : Fin n} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {U : Set (S → ℝ)} {q : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem rawCount (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (ub : ∀ i, i ∉ A → u k i ≤ D.cap i)
    (l : ∀ j, ↥(e j).val) (δ : ℝ) (mark : k ∈ I → ∃ j ∈ (e k).val, N.Marked A j.val) :
    D.rawPrice u k l G I δ (d.positive l hu up) * N.linkField A r F (u k) D.cap D.level (e k) =
      (∑ i, (D.raw l u).p i * ∫ x, D.samplePrice d u hu up l i x G I δ k ∂doubleLaw) *
        N.linkField A r F (u k) D.cap D.level (e k) := by
  by_cases z : N.linkField A r F (u k) D.cap D.level (e k) = 0
  · simp [z]
  have no : k ∉ I := by
    intro b
    obtain ⟨j,a,v⟩ := mark b
    obtain ⟨x,m,t,i,_,y,path⟩ := h.linkWitness fam c cut s high free
      (fun j _ => up k j) ub D.level (e k) z
    exact free x (memLinkage.mp m) t i y (v.predecessor (path j a))
  rw [rawPrice,Finset.mul_sum]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [unshiftedBase,ite_eq_right no,mul_zero,add_zero]
  simp only [samplePrice,integral_const_mul]
  rw [mul_left_comm]
  rfl

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighDriftWitness (Part14) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.driftWitness (h : N.Balanced q) {i : S} (hi : i ∈ A)
    (nz : N.linkDrift A r u i ≠ 0) : ∃ x ∈ N.linkage A r, 0 < x i := by
  classical
  by_contra! z
  apply nz
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases b : projection A (N.src e) ∈ N.linkage A r
  · have m := z _ b
    have n := z _ ((h.linkClosed A r e).mp b)
    simp only [projection,ite_eq_left hi,Nat.le_zero] at m n
    simp [b,m,n]
  exact ite_eq_right b

theorem Balanced.driftFloor (h : N.Balanced q) {i : S} (hi : i ∈ A)
    (up : ∀ j, 0 < u j) (sm : ∀ j ∈ A, u j ≤ 1)
    {Z H : ℝ} (hp : 0 ≤ H)
    (large : ∀ x ∈ N.linkage A r, Z ≤ H*monomial (missingPart A u) x)
    (nz : N.linkDrift A r u i ≠ 0) : Z ≤ H*u i := by
  obtain ⟨x,m,p⟩ := h.driftWitness hi nz
  refine (large x m).trans (mul_le_mul_of_nonneg_left ?_ hp)
  rw [← missingUnit u hi]
  apply missingMono up sm
  intro j _
  by_cases e : j = i
  · subst j
    simpa [unitCount] using! p
  simp [unitCount,e]

theorem Balanced.driftTerminal (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (k : F) (i : k.val) (nz : N.linkDrift A r u i.val.val ≠ 0) :
    ∃ x ∈ N.linkage A r, 2 ≤ ∑ j ∈ A, x j ∧ 0 < x i.val.val := by
  obtain ⟨x,m,p⟩ := h.driftWitness i.val.property nz
  refine ⟨x,m,?_,p⟩
  by_contra sm
  obtain ⟨j,b,_,rfl⟩ := h.lowDonor fam cut s high free (memLinkage.mp m) sm
  have v := (Finset.mem_filter.mp b).2 k i.val i.property
  simp [unitCount,v] at p

end SpatialBarrier.Network

end


/-! ### TraceHighRawWork (Part14) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (k : Fin n) (l : ∀ j, ↥(e j).val)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))

noncomputable def memberWork (δ : ℝ) (p : (D.raw l u).Positive) (r : S → ℕ) :=
  outerWeight δ ((D.raw l u).mean D.T G I) *
    ∑ i, (D.raw l u).p i * ∑ j : N.capableRow A F (e k),
      ((D.raw l u).atPoint D.T p i).donorBase G I ⟨k,j⟩ (D.raw l u).total *
        N.linkDrift A r (u k) j.val

variable {D G I u k l} {L X H M δ R C J Y B : ℝ} {q : S → ℝ}

theorem rawLinear (h : N.Balanced q) (g : ValidPrice G L X H M)
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (p : (D.raw l u).Positive) (r : S → ℕ)
    (up : ∀ j, 0 < u k j) (sm : ∀ j ∈ A, u k j ≤ 1)
    (band : ∀ i, StepBand ((D.raw l u).atPoint D.T p i) I (D.raw l u).total L R C J Y B)
    (large : ∀ x ∈ N.linkage A r, C*J < monomial (missingPart A (u k)) x) :
    D.memberWork u k l G I δ p r =
      D.rawPrice u k l G I δ p * N.linkDonor A r F (u k) D.cap D.level (e k) := by
  classical
  rw [memberWork,rawPrice,mul_assoc,Finset.sum_mul]
  refine congrArg (fun z : ℝ => outerWeight δ ((D.raw l u).mean D.T G I) * z) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,linkDonor]
  refine congrArg (fun z : ℝ => (D.raw l u).p i * z) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let P := (D.raw l u).atPoint D.T p i
  let x : PatchColumns N A F e := ⟨k,j⟩
  by_cases z : N.linkDrift A r (u k) j.val = 0
  · simp [z]
  have b : P.b x = u k j.val := by
    change u ((D.T i).slot x) (D.donor i x) = _
    rw [slot,donor]
  have w : P.w x = N.faceYield A F (u k) D.cap D.level j.val (e k) := by
    change N.faceYield A F (u ((D.T i).slot x)) D.cap D.level (D.donor i x)
      (e ((D.T i).slot x)) = _
    rw [slot,donor]
  have v : P.slot x = k := slot i x
  have a : P.b x ≤ P.K x*P.x (P.slot x)*(D.raw l u).total := by
    by_contra! bad
    have t := (band i).active x bad.le
    change P.b x ≤ C*J at t
    rw [b] at t
    have hi : j.val ∈ A :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp j.property).1).1
    obtain ⟨y,o,yp⟩ := h.driftWitness hi z
    have m : monomial (missingPart A (u k)) y ≤ u k j.val := by
      rw [← missingUnit (u k) hi]
      apply missingMono up sm
      intro j' _
      by_cases eq : j' = j.val
      · subst j'
        simpa [unitCount] using! yp
      simp [unitCount,eq]
    exact (large y o).not_ge (m.trans t)
  change P.donorBase G I x (D.raw l u).total * _ = _
  rw [linearDonor P g I x (band i).tp ((band i).short _) a,w,v]
  unfold P
  ring

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighDriftSize (Part14) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.driftSize (h : N.Balanced q) {L : S → ℝ}
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) (r : S → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S → ℝ) (m : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → N.dissipation u q ≤ m → monomial (missingPart A u) r ≤ m →
      ∀ i ∈ A, |N.linkDrift A r u i| ≤ C * √(N.dissipation u q) * √m := by
  classical
  obtain ⟨R,rp,src⟩ := h.linkCap N.src lp mp r
  obtain ⟨T,tp,dst⟩ := h.linkCap N.dst lp mp r
  let y := fun i => N.linkExtend A r (fun j => if i = j then 1 else 0)
  let B := fun i => ∑ e, N.flux q e * (y i (N.dst e))^2
  have bp (i) : 0 ≤ B i := Finset.sum_nonneg fun e _ =>
    mul_nonneg (N.fluxPos h.1 e).le (sq_nonneg _)
  have bs := Finset.sum_nonneg (s := Finset.univ) fun i _ => bp i
  refine ⟨√((∑ j, B j)*(4*(R+T))),sqrt_nonneg _,?_⟩
  intro u m up l ub sm le a i hi
  have dp := N.entropyPositive h.1 up
  have mn := dp.trans le
  have v (j) : 0 < (u/q) j := div_pos (up j) (h.1 j)
  have small (e) (b : y i (N.dst e) ≠ 0) :
      monomial (u/q) (N.src e) ≤ (R+T)*m ∧ monomial (u/q) (N.dst e) ≤ (R+T)*m := by
    have e' : N.linked A r (projection A (N.src e)) := by
      apply memLinkage.mp
      apply (h.linkClosed A r e).mpr
      by_contra z
      exact b (ite_eq_right z)
    exact ⟨(src u m up l ub sm le a e e').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right tp) mn),
      (dst u m up l ub sm le a e (e'.tail ⟨e,rfl,rfl⟩)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left rp) mn)⟩
  have z := localLinkageError N.src N.dst (N.flux q) (fun e => (N.fluxPos h.1 e).le)
    h.2 (monomial (u/q)) (y i) ((R+T)*m) (fun _ => monomialPos v _) (fun _ => monomialPos v _)
    (by positivity) small
  have eq : N.linkDrift A r u i =
      ∑ e, N.flux u e * (y i (N.dst e) - y i (N.src e)) := by
    have t := h.driftPair u (fun j => if i = j then (1:ℝ) else 0)
      (A := A) (fun j n => ite_eq_right (fun e : i = j => n (e ▸ hi))) r
    simpa [ite_mul,y] using! t
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,eq,mul_pow,mul_pow,sq_sqrt dp,sq_sqrt mn,sq_sqrt (by positivity)]
  simp only [← N.fluxScale u q h.1]
  refine (z.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => bp j) (Finset.mem_univ i)) ?_)).trans_eq ?_
  · have h0 : 0 ≤ N.dissipation u q := dp
    exact mul_nonneg (by positivity) h0
  change (∑ j, B j)*(4*((R+T)*m)*N.dissipation u q) = _
  ring

end SpatialBarrier.Network

end


/-! ### TraceHighSigned (Part14) -/


section

open Real
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {m Q D B A η : ℝ}

theorem signedYoung {z v : ℝ} (mp : 0 < m) (qp : 0 ≤ Q) (dp : 0 ≤ D) (ep : 0 < η)
    (gap : |z| *√m ≤ A*√Q) (rate : |v| ≤ B*√D*√m) :
    z*v ≤ η*Q + (A*B)^2/(4*η)*D := by
  have p := (mul_nonneg (abs_nonneg _) (sqrt_nonneg _)).trans gap
  have t : |z| * |v| ≤ A*√Q*(B*√D) := by
    rw [← mul_le_mul_iff_of_pos_right (sqrt_pos.mpr mp),mul_assoc (A*√Q)]
    rw [mul_right_comm |z|]
    exact mul_le_mul gap rate (abs_nonneg _) p
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine t.trans ?_
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have s := sq_nonneg (2*η*√Q-A*B*√D)
  rw [sub_sq,mul_pow,mul_pow (A*B),sq_sqrt qp,sq_sqrt dp] at s
  linarith only [s]

theorem signedAverage (p : FinLaw ι) (P U v : ι → ℝ) (d f : ℝ)
    (pos : ∀ i, 0 < p.w i) (field : (∑ i, v i) + d = f)
    (mp : 0 < m) (qp : 0 ≤ Q) (dp : 0 ≤ D) (ep : 0 < η)
    (gap : ∀ i j, |P i-P j| *√m ≤ A*√Q)
    (rate : ∀ i, |v i/p.w i| ≤ B*√D*√m) :
    p.avg (fun i => U i*f+(P i-U i)*(∑ j, v j)) ≤
      p.avg (fun i => P i*(v i/p.w i)+U i*d) + (η*Q + (A*B)^2/(4*η)*D) := by
  let R := fun i => v i/p.w i
  have eq : p.avg R = ∑ i, v i := Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (pos i).ne'
  have h := p.covariance P R (fun _ => η*Q + (A*B)^2/(4*η)*D) (fun i j => by

    have a := signedYoung mp qp dp ep (gap i j) (rate j)
    have b := signedYoung mp qp dp ep (gap j i) (rate i)
    unfold R
    linarith only [a,b])
  rw [eq,p.const] at h
  have e (i) : U i*f+(P i-U i)*(∑ j, v j) = P i*(∑ j, v j)+U i*d := by
    rw [← field]
    ring
  simp_rw [e]
  rw [p.add,p.right,p.add,add_right_comm (p.avg (fun i => P i*(v i/p.w i)))]
  exact add_le_add h le_rfl

end SpatialBarrier.Network

end


/-! ### TraceHighSlopeGap (Part14) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {J₀ : ι → ι → ℝ}

theorem slopeGap (strong : StrongRates J₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (J : ι → ι → ℝ) (F t : ℝ → ℝ) (C δ a d m H : ℝ) (y : ι → ℝ),
      LineData F t C a d → 0 ≤ C → 0 < δ → (∀ i, y i ∈ Icc a d) →
      (∀ i j, J₀ j i ≤ J i j) → 0 < m → 0 < H → (∀ x ∈ Icc a d, m ≤ H*(t x*x)) →
      ∀ i j, |-deriv (outer δ ∘ F) (y i)- -deriv (outer δ ∘ F) (y j)| * √m ≤
        K*√(2*(4*C+1600)*H)*√(signedCost J F δ y) := by
  obtain ⟨K,kp,h⟩ := flowControl strong
  refine ⟨K,kp,?_⟩
  intro J F t C δ a d m H y line cp dp mem lower mp hp low i j
  have pos (i j) := (strong.pos j i).trans (lower i j)
  let v := fun i => deriv (outer δ ∘ F) (y i)*√m
  have e (i j) (p : 0 < J₀ j i) : v i-v j ≤
      √(2*(4*C+1600)*H)*√(signedCost J F δ y)/√(J₀ j i) := by
    unfold v
    rw [← sub_mul]
    exact slopeEdge J y line cp dp mem pos mp hp low i j p (lower i j)
  have r := h v _ (by positivity : 0 ≤ √(2*(4*C+1600)*H)*√(signedCost J F δ y)) e j i
  unfold v at r
  rw [← sub_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),← mul_assoc] at r
  rw [neg_sub_neg]
  exact r

end SpatialBarrier.Network

end


/-! ### TraceHighConditional (Part14) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

def ConditionalWork (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M : S → ℝ) (n : ℕ) (k : F)
    (law : FinLaw k.val) (P V : k.val → ℝ) (cost : ℝ) :=
  law.avg (fun i => V i*N.linkField A r F u M n k +
    (P i-V i)*(∑ j : k.val, N.linkDrift A r u j.val.val)) ≤
  law.avg (fun i => P i*(N.linkDrift A r u i.val.val/law.w i)+V i*N.linkDonor A r F u M n k) + cost

theorem Balanced.signedControl (h : N.Balanced q) {L : S → ℝ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (U : Set (S → ℝ)) (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (k : F) {p : E → k.val} (pick : N.Picks A k.val p) (b : k.val) :
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ u ∈ U, ∀ (m : ℝ) (n : ℕ) (law : FinLaw k.val),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → 0 < m → N.dissipation u q ≤ m → monomial (missingPart A u) r ≤ m →
      law.w = N.groupWeight A k.val p b u →
      ∀ (f t : ℝ → ℝ) (C δ a d H η : ℝ) (y V : k.val → ℝ),
      LineData f t C a d → 0 ≤ C → 0 < δ → (∀ i, y i ∈ Icc a d) →
      0 < H → (∀ x ∈ Icc a d, m ≤ H*(t x*x)) → 0 < η →
      N.ConditionalWork A r F u M n k law (fun i => -deriv (outer δ ∘ f) (y i)) V
        (η*signedCost (N.exchangeFlow A k.val p b u) f δ y +
          (K*√(2*(4*C+1600)*H)*B)^2/(4*η)*N.dissipation u q) := by
  obtain ⟨J,W,j,w,hf⟩ := pick.flowFloor (fam.1 _ k.property) lp U compact pos b
  obtain ⟨K,kp,g⟩ := slopeGap j
  obtain ⟨R,rp,z⟩ := h.driftSize lp mp r
  have wp := zero_lt_one.trans_le w
  refine ⟨K,W*R,kp,by positivity,?_⟩
  intro u hu m n law up l ub sm mpos le max eq f t C δ a d H η y V line cp dp mem hp low ep
  have a' := hf u hu l
  have pp (i) : 0 < law.w i := by rw [eq]; exact (a' i).1
  have lower (i j) := (a' i).2.2.2 j
  have qpos := signedCostPos line cp dp mem (fun i l => (j.pos l i).trans (lower i l))
  have gap := g _ f t C δ a d m H y line cp dp mem lower mpos hp low
  refine signedAverage law _ V (fun i => N.linkDrift A r u i.val.val) _ _ pp
    (h.driftField fam c cut s high free (fun i _ => up i) ub n k)
    mpos qpos (N.entropyPositive h.1 up) ep gap ?_
  intro i
  have e : 1 ≤ W*law.w i := by rw [eq]; exact (a' i).2.2.1
  rw [abs_div,abs_of_pos (pp i),div_le_iff₀ (pp i)]
  refine (z u m up l ub sm le max _ i.val.property).trans ?_
  have nn : 0 ≤ R*√(N.dissipation u q)*√m := by positivity
  linarith only [mul_le_mul_of_nonneg_left e nn]

end SpatialBarrier.Network

end


/-! ### TraceHighTerminalBill (Part14) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.terminalSize (h : N.Balanced q) {L : S → ℝ}
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) (r : S → ℕ) (k : F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : S → ℝ) (m : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ 1) → N.dissipation u q ≤ m → monomial (missingPart A u) r ≤ m →
      |∑ j : k.val, N.linkDrift A r u j.val.val| ≤ C*m := by
  obtain ⟨C,cp,g⟩ := h.driftSize lp mp r
  refine ⟨Fintype.card k.val*C,by positivity,?_⟩
  intro u m up l ub sm le z
  have mn := (N.entropyPositive h.1 up).trans le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b (i : k.val) : |N.linkDrift A r u i.val.val| ≤ C*m := by
    refine (g u m up l ub sm le z _ i.val.property).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt le) (sqrt_nonneg _)).trans_eq (mul_self_sqrt mn)) cp
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using!
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)

theorem ConditionalWork.close {k : F} {n : ℕ} {law : FinLaw k.val}
    {P V y t : k.val → ℝ} {cost J C H K Z : ℝ}
    (work : N.ConditionalWork A r F u M n k law P V cost)
    (cp : 0 ≤ C) (hp : 0 ≤ H)
    (size : |∑ j : k.val, N.linkDrift A r u j.val.val| ≤ C*Z)
    (low : ∀ i, Z ≤ H*(t i*y i)) (gap : ∀ i, t i*y i * |P i-V i| ≤ K*J) :
    law.avg (fun i => V i*N.linkField A r F u M n k) ≤
      law.avg (fun i => P i*(N.linkDrift A r u i.val.val/law.w i)+V i*N.linkDonor A r F u M n k) +
      cost+C*H*K*J := by
  let v := ∑ j : k.val, N.linkDrift A r u j.val.val
  have b (i) : -(P i-V i)*v ≤ C*H*K*J := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    have a := size.trans (mul_le_mul_of_nonneg_left (low i) cp)
    refine (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (gap i) (mul_nonneg cp hp)]
  have v' := law.mono (f := fun i => V i*N.linkField A r F u M n k)
    (g := fun i => V i*N.linkField A r F u M n k+(P i-V i)*v+C*H*K*J)
    (fun i => by linarith only [b i])
  rw [law.add,law.const] at v'
  exact v'.trans (add_le_add work le_rfl)

end SpatialBarrier.Network

end


/-! ### TraceHighDriftLine (Part14) -/


section

open Set
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.driftLineFloor (h : N.Balanced q) {L : S → ℝ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : S → ℝ) (T J Z H : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ 1 → N.dissipation u q ≤ J → 0 ≤ H →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T ≤ monomial (missingPart A u) a ∧
        Z ≤ H*monomial (missingPart A u) a) →
      ∀ (k : F), (∃ i : k.val, N.linkDrift A r u i.val.val ≠ 0) →
      ∀ j : k.val, ∀ x t R : ℝ, u j.val.val ≤ x → T ≤ R*t → Z ≤ (H*C*R)*(t*x) := by
  obtain ⟨K,kp,g⟩ := N.transferUniform h.1 lp mp
  refine ⟨2*K,by linarith only [kp],?_⟩
  intro u T J Z H up l ub tube tp small paid hp large k nz j x t R e b
  obtain ⟨i,v⟩ := nz
  obtain ⟨a,m,d,y⟩ := h.driftTerminal fam cut s high free k i v
  have sm (i) (a : i ∈ A) := (tube i a).trans small
  have z := g u J up l ub sm paid _ i.val.property _ j.val.property
    (terminalTransfer (fam.1 _ k.property) _ _ i.property j.property)
  have f := spareFactor up sm tube d i.val.property y
  have w := large a m d
  have p := zero_le_one.trans kp
  have q' : monomial (missingPart A u) a ≤ 2*K*(u j.val.val*T) := by
    linarith only [f,w.1,mul_le_mul_of_nonneg_right z tp]
  have v' := q'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul e b tp ((up _).le.trans e)) (by positivity))
  exact w.2.trans ((mul_le_mul_of_nonneg_left v' hp).trans_eq (by ring))

end SpatialBarrier.Network

end


/-! ### TraceHighPaidWork (Part14) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    {q L : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ} {U : Set (S → ℝ)}

noncomputable def memberSlope (u : Fin n → S → ℝ) (k : Fin n) (l : ∀ i, ↥(e i).val)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) (j : (e k).val) :=
  -deriv (outer δ ∘ D.response u 0 k l G I) (D.memberInput u 0 k j)

noncomputable def signedFee (K B H X η : ℝ) :=
  (K*√(2*(4*X+1600)*H)*B)^2/(4*η)

def PaidWork (U : Set (S → ℝ)) (q L : S → ℝ) (r : S → ℕ) (k : Fin n) :=
  ∃ C K B A' : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ A' ∧
    ∀ (u : Fin n → S → ℝ) (T J Z H R δ η X κ W : ℝ) (m : ℕ) (l : ∀ i, ↥(e i).val)
      (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (law : FinLaw (e k).val) (V : (e k).val → ℝ),
      u k ∈ U → (∀ j, 0 < u k j) → (∀ j, j ∉ A → L j ≤ u k j) →
      (∀ j, j ∉ A → u k j ≤ D.cap j) → (∀ j ∈ A, u k j ≤ T) → 0 ≤ T → T ≤ 1 →
      0 < δ → 0 < η → 0 < Z → 0 < H → 0 < R → 0 ≤ W →
      N.dissipation (u k) q ≤ J → J ≤ Z → monomial (missingPart A (u k)) r ≤ Z →
      (∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → C*J*T ≤ monomial (missingPart A (u k)) x ∧
        Z ≤ H*monomial (missingPart A (u k)) x) →
      (∀ j : (e k).val, T ≤ R*(D.raw (Function.update l k j) u).total) →
      D.PaidLine u 0 δ G I X κ m k l → law.w = D.prob k (u k) →
      (∀ j, (D.raw (Function.update l k j) u).total * D.memberInput u 0 k j *
        |D.memberSlope u k l G I δ j - V j| ≤ W*J) →
      law.avg (fun i => V i*N.linkField A r F (u k) D.cap D.level (e k)) ≤
        law.avg (fun i => D.memberSlope u k l G I δ i*(N.linkDrift A r (u k) i.val.val/law.w i)+
          V i*N.linkDonor A r F (u k) D.cap D.level (e k)) +
          (η*D.exchange u 0 k l G I δ +
          signedFee K B (H*C*R) (ScaleData.mixCost D.T X (D.raw l u).p) η*N.dissipation (u k) q) +
          A'*(H*C*R)*W*J

theorem paidWork (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (d : D.Regular U) (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k))) :
    D.PaidWork U q L r k := by
  obtain ⟨C,cp,floor⟩ := h.driftLineFloor fam cut s high free lp mp
  obtain ⟨K,B,kp,bp,g⟩ := h.signedControl fam c cut s high free lp mp U compact pos
    (e k) pick (D.root (e k))
  obtain ⟨A',ap,a⟩ := h.terminalSize lp mp r (e k)
  refine ⟨C,K,B,A',cp,kp,bp,ap,?_⟩
  intro u T J Z H R δ η X κ W m l G I law V hu up lo ub tube tp ts dp ep zp hp rp wp
    paid jz root large primary line eq gap
  have sm (j) (b : j ∈ A) := (tube j b).trans ts
  have jp := (N.entropyPositive h.1 up).trans paid
  have cpos := zero_lt_one.trans_le cp
  obtain ⟨cost,_,ex,_,path,o,_,_,_,_,mem,ld⟩ := line
  by_cases nz : ∃ i : (e k).val, N.linkDrift A r (u k) i.val.val ≠ 0
  · let t := (translate 0 1 (D.raw l u)).slotTime k
    let y := D.memberInput u 0 k
    have low (x) (hx : x ∈ Icc (y (path o)) (y (path 0))) : Z ≤ H*C*R*(t x*x) := by
      apply floor _ _ _ _ _ up lo ub tube tp ts paid hp.le large (e k) nz (path o)
      · refine le_trans ?_ hx.1
        obtain ⟨p,w⟩ := d.share k _ hu (path o)
        unfold y memberInput
        rw [add_zero,le_div_iff₀ p]
        exact mul_le_of_le_one_right (up _).le w
      have z := primary (path o)
      rw [← D.rawTime u k l (path o)] at z
      exact z.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx.1) rp.le)
    have work := g (u k) hu Z D.level law up lo ub sm zp (paid.trans jz) root eq
      _ _ _ δ _ _ (H*C*R) η y V ld cost dp mem (by positivity) low ep
    refine work.close (t := fun i => t (y i)) ap (by positivity)
      (a _ _ up lo ub sm (paid.trans jz) root) (fun i => low _ (mem i)) ?_
    intro i
    unfold t y

    rw [D.rawTime]
    exact gap i
  push Not at nz
  have e' := h.driftField fam c cut s high free (fun i _ => up i) ub D.level (e k)
  simp only [nz,Finset.sum_const_zero,zero_add] at e'
  simp only [nz,zero_div,mul_zero,zero_add,e']
  have z := N.entropyPositive h.1 up
  unfold signedFee
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

end SpatialBarrier.Network.Selection

end

/-! ### TraceHighSignedCase (Part15) -/


section

open Real Set MeasureTheory SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {q L : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ} {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {X Z' V L' : ℝ}

structure SignedCase (d : D.Regular U) (q L : S → ℝ) (r : S → ℕ) (k : Fin n)
    (C L' X : ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (u : Fin n → S → ℝ) (T J Z H R δ η κ P A' E' B : ℝ) (m : ℕ)
    (l : ∀ i, ↥(e i).val) (law : FinLaw (e k).val) : Prop where
  hu : ∀ i, u i ∈ U
  up : ∀ i j, 0 < u i j
  lo : ∀ j, j ∉ A → L j ≤ u k j
  ub : ∀ j, j ∉ A → u k j ≤ D.cap j
  tube : ∀ j ∈ A, u k j ≤ T
  tp : 0 ≤ T
  ts : T ≤ 1
  dp : 0 < δ
  ep : 0 < η
  zp : 0 < Z
  hp : 0 < H
  rp : 0 < R
  pp : 0 ≤ P
  ap : 0 ≤ A'
  yp : 0 ≤ E'
  bp : 0 ≤ B
  paid : N.dissipation (u k) q ≤ J
  jz : J ≤ Z
  root : monomial (missingPart A (u k)) r ≤ Z
  large : ∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → C*J*T ≤ monomial (missingPart A (u k)) x ∧
    Z ≤ H*monomial (missingPart A (u k)) x
  off : ∀ x ∈ N.linkage A r, A'*J < monomial (missingPart A (u k)) x
  primary : ∀ j : (e k).val, T ≤ R*(D.raw (Function.update l k j) u).total
  line : D.PaidLine u 0 δ G I X κ m k l
  prob : law.w = D.prob k (u k)
  band : ∀ (j : (e k).val) i, StepBand ((D.raw (Function.update l k j) u).atPoint D.T
    (d.positive (Function.update l k j) hu up) i) I (D.raw (Function.update l k j) u).total
    L' P A' J E' B

noncomputable def rowCount (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (k : Fin n) (l : ∀ i, ↥(e i).val) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) :=
  ∑ i, (D.raw l u).p i * ∫ x, D.samplePrice d u hu up l i x G I δ k ∂doubleLaw

def UncappedWork (d : D.Regular U) (q L : S → ℝ) (r : S → ℕ) (k : Fin n)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L' X : ℝ) :=
  ∃ C K B' A' : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B' ∧ 0 ≤ A' ∧
    ∀ (u : Fin n → S → ℝ) (T J Z H R δ η κ P A₀ E' B : ℝ) (m : ℕ)
      (l : ∀ i, ↥(e i).val) (law : FinLaw (e k).val),
      ∀ w : D.SignedCase d q L r k C L' X G I u T J Z H R δ η κ P A₀ E' B m l law,
      law.avg (fun j => D.rowCount d u w.hu w.up k (Function.update l k j) G I δ *
        N.linkField A r F (u k) D.cap D.level (e k)) ≤
        law.avg (fun j => D.memberSlope u k l G I δ j *
          (N.linkDrift A r (u k) j.val.val/law.w j)+
          D.memberWork u k (Function.update l k j) G I δ
            (d.positive (Function.update l k j) w.hu w.up) r) +
          (η*D.exchange u 0 k l G I δ +
          signedFee K B' (H*C*R) (ScaleData.mixCost D.T X (D.raw l u).p) η*N.dissipation (u k) q) +
          A'*(H*C*R)*(2*signedLoss X P E' A₀ B)*J

variable {D} {d : D.Regular U} {k : Fin n} {C T J Z H R δ η κ P A₀ E' B : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ} {l : ∀ i, ↥(e i).val} {law : FinLaw (e k).val}

theorem SignedCase.drop (w : D.SignedCase d q L r k C L' X G I u T J Z H R δ η κ P A₀ E' B m l law)
    (g : ValidPrice G L' X Z' V) (j : (e k).val) :
    (D.raw (Function.update l k j) u).total * D.memberInput u 0 k j *
      |D.memberSlope u k l G I δ j -
        D.rawPrice u k (Function.update l k j) G I δ (d.positive (Function.update l k j) w.hu w.up)| ≤
        2*signedLoss X P E' A₀ B*J := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,mem,line⟩ := w.line
  rw [← D.rawTime u k l j]
  exact rawDrop g w.dp (d.closed l w.hu (fun i j => (w.up i j).le)).prob
    (D.patchMass l u (fun i => (d.patch _ (w.hu i)).2.1)) j _
    (line _ (mem j)).self_of_nhds (w.band j)

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighSlots (Part15) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val) (p : (D.raw l u).Positive)

noncomputable def slotDrift (v : S → ℝ) :=
  D.slopeAt u G I 0 δ k l * (v (l k).val.val/D.prob k (u k) (l k)) +
  outerWeight δ ((D.raw l u).mean D.T G I) *
    ∑ i, (D.raw l u).p i * ∑ j : N.capableRow A F (e k),
      ((D.raw l u).atPoint D.T p i).donorBase G I ⟨k,j⟩ (D.raw l u).total * v j.val

noncomputable def slotReserve :=
  outerWeight δ ((D.raw l u).mean D.T G I) *
    ∑ i, (D.raw l u).p i * ∑ j : N.capableRow A F (e k),
      let P := (D.raw l u).atPoint D.T p i
      P.w ⟨k,j⟩ * P.reserve G I ⟨k,j⟩ (D.raw l u).total

theorem slotDrift_add (v w : S → ℝ) :
    D.slotDrift u G I δ k l p (fun j => v j + w j) =
    D.slotDrift u G I δ k l p v + D.slotDrift u G I δ k l p w := by
  simp only [slotDrift,add_div,mul_add,Finset.sum_add_distrib]
  ring

@[simp] theorem slotDrift_zero :
    D.slotDrift u G I δ k l p (fun _ => 0) = 0 := by
  simp [slotDrift]

theorem slotDrift_sum {α : Type*} (s : Finset α) (v : α → S → ℝ) :
    D.slotDrift u G I δ k l p (fun j => ∑ a ∈ s, v a j) =
    ∑ a ∈ s, D.slotDrift u G I δ k l p (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t h ih =>
    simp only [Finset.sum_insert h]
    rw [D.slotDrift_add u G I δ k l p (v a) (fun j => ∑ i ∈ t, v i j),ih]

end SpatialBarrier.Network.Selection

end


/-! ### EntrySlotField (Part15) -/


section

open Real Set Filter Topology SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)

variable (p : (D.raw l u).Positive)

noncomputable def slotField :=
  D.slotDrift u G I δ k l p (N.field (u k)) -
    D.slopeAt u G I 0 δ k l *
      (N.exchangeDrift A (e k).val (D.pick (e k)) (u k) (l k) / D.prob k (u k) (l k))

theorem slotFieldEq :
    D.slotField u G I δ k l p = D.bareTerm u G I 0 δ l k +
      outerWeight δ ((D.raw l u).mean D.T G I) *
        ∑ i, (D.raw l u).p i * ∑ j : N.capableRow A F (e k),
          ((D.raw l u).atPoint D.T p i).donorBase G I ⟨k,j⟩ (D.raw l u).total *
            N.field (u k) j.val := by
  rw [slotField,slotDrift,bareTerm,sub_div,mul_sub]
  exact add_sub_right_comm _ _ _

end SpatialBarrier.Network.Selection

end


/-! ### EntryWeightCap (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}


namespace Active
variable (h : Active D G I P)

include h

omit [∀ i, DecidableEq (ι i)] in
theorem weightTight (g : ValidPrice G L D₀ H M) (i : J) {V : ℝ} (vp : 0 ≤ V)
    (w : ι i → ℝ) (bd : ∀ j, |w j| ≤ V) :
    |(D i).freeDrift G I P.total P.x (P.b i) (P.w i) w| ≤
      |(D i).weightRate V L D₀| * P.total * (P.total*(-log P.total)) := by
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
  rw [← mul_assoc, mul_assoc |(D i).weightRate V L D₀|,← sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) l

theorem outerCap (g : ValidPrice G L D₀ H M)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j)
    (b : ProfileBounds D P)
    (s : ∀ i, (D i).Threshold G I L D₀ H P.total)
    (k : Fin n) (dp : 0 < δ) :
    outerWeight δ (P.mean D G I)*(P.total*(-log P.total)) ≤ 2 := by
  have lo : P.total*(-log P.total)/2 ≤ P.mean D G I := by
    have y := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (h.ownRates g hp kp b.cov s i k).1.1 (b.prob i)
    rw [← Finset.sum_mul,b.mass,one_mul] at y
    exact y
  have o := outerBounds dp h.value
  linarith only [mul_le_mul_of_nonneg_left lo o.1.le,(le_div_iff₀ h.value).mp o.2.1]

theorem weightBound (g : ValidPrice G L D₀ H M)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j)
    (b : ProfileBounds D P)
    (s : ∀ i, (D i).Threshold G I L D₀ H P.total)
    (k : Fin n) (dp : 0 < δ) {V : ℝ} (vp : 0 ≤ V)
    (w : ∀ i, ι i → ℝ) (bd : ∀ i j, |w i j| ≤ V) :
    |outerWeight δ (P.mean D G I) * ∑ i, P.p i *
      (D i).freeDrift G I P.total P.x (P.b i) (P.w i) (w i)| ≤
      (∑ i, 2*|(D i).weightRate V L D₀|)*P.total := by
  have a := (outerBounds dp h.value).1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have u := (Finset.single_le_sum (fun j _ => b.prob j) (Finset.mem_univ i)).trans_eq b.mass
  rw [abs_mul,abs_of_pos a,abs_mul,abs_of_nonneg (b.prob i)]
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) u).trans
    (h.weightTight g i vp _ (bd i))) a.le).trans ?_

  nlinarith only [mul_le_mul_of_nonneg_left (h.outerCap g hp kp b s k dp)
    (mul_nonneg (abs_nonneg ((D i).weightRate V L D₀)) h.tp.le)]

end Active
end SpatialBarrier.Entry

end


/-! ### EntryAxis (Part16) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}


namespace Active
variable (h : Active D G I P)

include h


theorem weightLinear (g : ValidPrice G L D₀ H M) (i : J) :
    ∃ f : (ι i → ℝ) →L[ℝ] ℝ, ∀ w,
      (D i).freeDrift G I P.total P.x (P.b i) (P.w i) w = f w := by
  let b : (ι i → ℝ) →L[ℝ] (ι i → ℝ) × (ι i → ℝ) := ContinuousLinearMap.prod 0
    (ContinuousLinearMap.id ℝ _)
  let d : (ι i → ℝ) →L[ℝ] ChartTriple n (ι i) := ContinuousLinearMap.prod 0 b
  refine ⟨(fderiv ℝ ((D i).chartValue G I) (P.x,P.b i,P.w i)).comp d,?_⟩
  intro w
  change _ = fderiv ℝ ((D i).chartValue G I) (P.x,P.b i,P.w i) (0,0,w)
  simp [h.parts g i]

theorem donBase (g : ValidPrice G L D₀ H M) (i : J) (j : ι i) :
    h.don i j = (P.atPoint D h.pos i).donorBase G I j P.total :=
  ((P.atPoint D h.pos i).donorNumerator h.tp j I (h.pos.bp i j) g.support g.smooth g.ray
    (fun z => (abs_of_nonneg (g.bound z).1).trans_le (g.bound z).2)).deriv

theorem weightScaled (g : ValidPrice G L D₀ H M) (i : J) {V z : ℝ}
    (vp : 0 ≤ V) (zp : 0 ≤ z)
    (w : ι i → ℝ) (bd : ∀ j, |w j| ≤ V*z) :
    |(D i).freeDrift G I P.total P.x (P.b i) (P.w i) w| ≤
      |(D i).weightRate V L D₀| * (P.total*z) * (P.total*(-log P.total)) := by
  obtain ⟨f,u⟩ := h.weightLinear g i
  rw [u]
  rcases zp.eq_or_lt with a|a
  · have b : w = 0 := by
      ext j
      exact abs_nonpos_iff.mp (by simpa [← a] using! bd j)
    simp [b,← a]
  let y := z⁻¹ • w
  have e : z • y = w := smul_inv_smul₀ a.ne' w
  have r (j) : |y j| ≤ V := by
    change |z⁻¹*w j| ≤ V
    rw [abs_mul,abs_of_pos (inv_pos.mpr a),inv_mul_le_iff₀ a,mul_comm]
    exact bd j
  have j := h.weightTight g i vp y r
  rw [u] at j
  rw [← e,map_smul,smul_eq_mul,abs_mul,abs_of_pos a]
  exact (mul_le_mul_of_nonneg_left j zp).trans_eq (by ring)

end Active
end SpatialBarrier.Entry

end


/-! ### EntryExtra (Part16) -/


section

open Real Set Filter Topology SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)

noncomputable def slotResident :=
  let P := D.raw l u
  let v := Entry.flow D l 1 u (Pi.single k (N.field (u k)))
  outerWeight δ (P.mean D.T G I) * ∑ i, P.p i *
    (D.T i).freeDrift G I P.total P.x (P.b i) (P.w i) (v.w i)

noncomputable def slotPatch :=
  let P := D.raw l u
  let v := Entry.flow D l 1 u (Pi.single k (N.field (u k)))
  outerWeight δ (P.mean D.T G I) * ∑ i, v.p i * P.amount D.T G I i

noncomputable def slotExtra :=
  D.slotResident u G I δ k l + D.slotPatch u G I δ k l

theorem slotExtraEq :
    D.slotExtra u G I δ k l = D.slotResident u G I δ k l + D.slotPatch u G I δ k l := rfl

end SpatialBarrier.Network.Selection

end


/-! ### EntryExtraLinear (Part16) -/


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


def Partitioned (a : Active D.T G I (D.raw l x)) (v : Fin n → S → ℝ) (i : Fin n → β) : Prop :=
    let P := D.raw l x
    let Q := flow D l 1 x v
    let Qk := fun k => flow D l 1 x (Pi.single k (v k))
    a.extra Q i = (∑ k, (Qk k).p i * P.amount D.T G I i) +
      ((P.p i * ∑ j, a.don i j * Q.b i j) +
        ∑ k, P.p i * (D.T i).freeDrift G I P.total P.x (P.b i) (P.w i) ((Qk k).w i))

theorem extraPartition (g : ValidPrice G L D₀ H M)
    (a : Active D.T G I (D.raw l x)) (v : Fin n → S → ℝ) (i : Fin n → β) :
    Partitioned D l a v i := by
  unfold Partitioned
  intro P Q Qk
  have e : ∑ k, (Pi.single k (v k) : Fin n → S → ℝ) = v := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  have b : ∑ k, (Qk k).p i = Q.p i := by
    simp only [Qk,Q,flow,← map_sum,e]
  have w : ∑ k, (Qk k).w i = Q.w i := by
    ext j
    simp only [Qk,Q,flow,Finset.sum_apply,← map_sum,e]
  obtain ⟨f,u⟩ := a.weightLinear g i
  unfold Active.extra
  unfold P
  simp only [← Finset.sum_mul,b,u,← Finset.mul_sum,← map_sum,w,mul_add]

end SpatialBarrier.Entry

end


/-! ### EntrySlotLinear (Part16) -/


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

theorem extraIdentity (g : ValidPrice G L X H M)
    (slot : ∀ i (j : PatchColumns N A F e), (D.T i).slot j = j.1)
    (don : ∀ i (j : PatchColumns N A F e), D.donor i j = j.2.val)
    (a : Active D.T G I (D.raw l u)) :
    (∑ k, D.bareTerm u G I 0 δ l k) +
      outerWeight δ ((D.raw l u).mean D.T G I) *
        ∑ i, a.extra (Entry.flow D l 1 u (N.field ∘ u)) i =
    ∑ k, (D.slotField u G I δ k l a.pos + D.slotExtra u G I δ k l) := by
  have r (i : Fin n → β) := extraPartition D l g a (N.field ∘ u) i
  unfold Partitioned at r
  have y (i : Fin n → β) :
      (∑ j, a.don i j * (Entry.flow D l 1 u (N.field ∘ u)).b i j) =
      ∑ k, ∑ j : N.capableRow A F (e k),
          ((D.raw l u).atPoint D.T a.pos i).donorBase G I ⟨k,j⟩ (D.raw l u).total *
            N.field (u k) j.val := by
    rw [Fintype.sum_sigma]
    simp only [a.donBase g,Entry.flow,slot,don,Function.comp_apply]
  simp only [r,y,slotFieldEq,slotExtra,slotResident,slotPatch,Finset.sum_add_distrib,
    mul_add,Finset.mul_sum]
  simp only [Function.comp_apply, Finset.sum_comm (s := Finset.univ (α := Fin n → β)) (t := Finset.univ (α := Fin n))]
  ring

end SpatialBarrier.Network.Selection

end


/-! ### EntryMotion (Part16) -/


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
    {δ : ℝ} {I : Finset (Fin n)}


theorem patchStationary (r : D.Regular U) (h : x ∈ interior (region n U))
    (v : Fin n → S → ℝ) : ∑ a, (flow D l 1 x v).p a = 0 := by
  let f := fun i y => (D.raw l y).p i
  have h₁ : (fun y => ∑ i, f i y) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
    exact D.patchMass l y (fun j => (r.patch _ (hy j)).2.1)
  have sm := r.smooth l (interior_subset h)
  have u := h₁.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (A := f) (fun i _ => (sm.prob i).differentiableAt one_ne_zero),
    fderiv_const_apply] at u
  have w := DFunLike.congr_fun u v
  simpa only [flow,f,sum_apply,zero_apply] using! w

theorem operatorFamily {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J]
    {K : Set X} (c : IsCompact K) (f : J → X → ℝ)
    (h : ∀ j x, x ∈ K → ContDiffAt ℝ 1 (f j) x) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ v j, |fderiv ℝ (f j) x v| ≤ C*‖v‖ := by
  have a (j) : ContinuousOn (fderiv ℝ (f j)) K :=
    fun x hx => ((h j x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  choose b u using fun j => c.exists_bound_of_continuousOn (a j)
  refine ⟨∑ j, |b j|,Finset.sum_nonneg fun j _ => abs_nonneg _,?_⟩
  intro x hx v j
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (f j) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((u j x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (b i))
      (Finset.mem_univ j)))) (norm_nonneg _))

theorem slotMotion {q : S → ℝ} (hq : N.Balanced q) (r : D.Regular U) (c : IsCompact U) :
    ∃ V ≥ (0:ℝ), ∀ l k, ∀ x ∈ region n U, (∀ i j, 0 < x i j) →
      let v := flow D l 1 x (Pi.single k (N.field (x k)))
      (∀ a, |v.p a| ≤ V*√(N.dissipation (x k) q)) ∧
      ∀ a j, |v.w a j| ≤ V*√(N.dissipation (x k) q) := by
  let W := fun i : (∀ b, (e b).val) × (Σ a, ι a) =>
    fun y => (D.raw i.1 y).w i.2.1 i.2.2
  let B := fun i : (∀ b, (e b).val) × (Fin n → β) => fun y => (D.raw i.1 y).p i.2
  obtain ⟨L,lp,s⟩ := operatorFamily (compactRegion n c) W
    (fun i _ h => contDiffAt_pi.mp ((r.smooth i.1 h).weight i.2.1) i.2.2)
  obtain ⟨R,rp,t⟩ := operatorFamily (compactRegion n c) B
    (fun i _ h => (r.smooth i.1 h).prob i.2)
  obtain ⟨C,cp,u⟩ := compactField hq c
  refine ⟨(L+R)*C,by positivity,?_⟩
  intro l k x hx p v
  have a : ‖(Pi.single k (N.field (x k)) : Fin n → S → ℝ)‖ ≤ C*√(N.dissipation (x k) q) := by
    rw [Pi.norm_single]
    exact u _ (hx k) (p k)
  rw [mul_assoc]
  exact ⟨fun i => (t x hx _ (l,i)).trans (mul_le_mul (le_add_of_nonneg_left lp) a
      (norm_nonneg _) (add_nonneg lp rp)),
    fun i j => (s x hx _ (l,⟨i,j⟩)).trans (mul_le_mul (le_add_of_nonneg_right rp) a
      (norm_nonneg _) (add_nonneg lp rp))⟩

end SpatialBarrier.Entry

end


/-! ### EntrySlotPaid (Part16) -/


section

open SpatialBarrier.FinLaw
open Real Set Filter Topology SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)


variable {L X H M κ η : ℝ} {R : ℕ} {U : Set (S → ℝ)}

noncomputable def slopeBill (a : ∀ l, Active D.T G I (D.raw l u)) :=
  fun l => ∑ k, (D.slotField u G I δ k l (a l).pos + D.slotExtra u G I δ k l)

theorem slotPaid (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (pick : ∀ k : F, N.Picks A k.val (D.pick k))
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (kp : 0 < κ) (dp : 0 < δ) (ep : 0 < η)
    (line : ∀ k l, D.PaidLine u 0 δ G I X κ R k l)
    (q m : S → ℝ) (B : ℝ)
    (speed : ∀ i, ∑ j, |D.shareSpeed i (u i) j| ≤ B*√(N.dissipation (u i) q))
    (qp : ∀ i, 0 < q i)
    (g : ValidPrice G L X H M)
    (slot : ∀ i (j : PatchColumns N A F e), (D.T i).slot j = j.1)
    (don : ∀ i (j : PatchColumns N A F e), D.donor i j = j.2.val)
    (on₀ : ∀ i, D.cut =ᶠ[𝓝 (u i)] fun _ => 1)
    (a : ∀ l, Active D.T G I (D.raw l u)) :
    (∑ l, fderiv ℝ (fun y => (D.raw l y).kernel D.T G I δ) u (N.field ∘ u)) ≤
      ((R:ℝ)*√(2*(4*(∑ i, (D.T i).curveMax X)+400)/κ)*B)^2/(4*η)*joint N q m u -
        (1-η)*(independent (D.shares u d hu)).avg (D.commonCost u 0 δ G I) -
        (independent (D.shares u d hu)).avg (D.slopeBill u G I δ a) := by
  have a₀ (l) : Active D.T G I (translate 0 1 (D.raw l u)) := by rw [translateZero]; exact a l
  have w := D.reactionDerivative u G I 0 δ d hu up pick fam kp le_rfl dp ep
    line q m B speed qp g a₀
  have b : D.maskSpeed u = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(on₀ j).fderiv_eq,fderiv_const_apply,zero_apply,mul_zero]
  have c : D.mask u = 1 := Finset.prod_eq_one fun i _ => (on₀ i).self_of_nhds
  have e (l) : D.extraRate u G I 0 δ l (a₀ l) =
      outerWeight δ ((D.raw l u).mean D.T G I) *
        ∑ i, (a l).extra (Entry.flow D l 1 u (N.field ∘ u)) i := by
    unfold extraRate
    simp only [translateZero]
  simpa only [b,c,e,translateZero,zero_mul,zero_add,one_mul,
    fun l => D.extraIdentity u G I δ l g slot don (a l),slopeBill] using! w

end SpatialBarrier.Network.Selection

end


/-! ### EntryPlateauData (Part16) -/


section

open Real Filter Topology Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (D : Selection N A F e ι)
    {M q : S → ℝ} {κ s : ℝ}
    {G : (Fin n → ℝ) → ℝ} {L X H Z : ℝ}

structure PlateauData (U : Set (S → ℝ)) (q M : S → ℝ) (κ s : ℝ)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L X H ρ W B : ℝ) (R : ℕ)
    (δ : ℝ) (u : Fin n → S → ℝ) : Prop where
  mem : u ∈ interior (region n U)
  box : ∀ i, DriftBox A (fun _ => κ) M s (u i)
  wt : ∀ l, outerWeight δ ((D.raw l u).mean D.T G I)*(D.raw l u).total ≤ 2
  cap : ∀ l, outerWeight δ ((D.raw l u).mean D.T G I)*
    ((D.raw l u).total*(-log (D.raw l u).total)) ≤ 2
  profile : ∀ l, ProfileBounds D.T (D.raw l u)
  act : ∀ l, Active D.T G I (D.raw l u)
  threshold : ∀ l i, (D.T i).Threshold G I L X H (D.raw l u).total
  scale : ∀ t, 0 < t → (∃ l, t ≤ (D.raw l u).total) → ∀ i, (D.T i).SmallScale G H t
  lines : ∀ k l, D.PaidLine u 0 δ G I X ρ R k l
  speed : ∀ i, ∑ j, |D.shareSpeed i (u i) j| ≤ B*√(N.dissipation (u i) q)
  floor : ∀ k i, 1 ≤ W*D.prob k (u k) i
  total : ∀ l, (D.raw l u).total ≤ s

theorem plateauData (ne : A.Nonempty)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (D.pick k))
    (kp : 0 < κ) (h : N.Balanced q) (reg : D.Regular (residentBox A M κ))
    (g : ValidPrice G L X H Z) (hp : 0 ≤ H)
    (tp : ∀ i j, 0 < (D.T i).K j) (I : Finset (Fin n)) (k : Fin n) :
    ∃ (ρ W B : ℝ) (R : ℕ), 0 < ρ ∧ 1 ≤ W ∧ 0 ≤ B ∧
      ∀ s > (0:ℝ), ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ u, (∀ i j, 0 < u i j) →
        Plateau A M κ ε u → ∀ σ : Equiv.Perm (Fin n),
        D.PlateauData (residentBox A M κ) q (fun i => M i+2) κ s G I L X H ρ W B R δ (u ∘ σ) := by
  let U := residentBox A M κ
  let L₀ := fun _ : S => κ
  let M₀ := fun i => M i+2
  have lp : ∀ i, i ∉ A → 0 < L₀ i := fun _ _ => kp
  have pos := fun x (h : x ∈ U) => residentBoxPos kp h
  obtain ⟨b,ρ,W,R,bp,rp,wp,line⟩ := D.exchangeLine I g hp tp fam pick lp isCompact_Icc pos
  obtain ⟨B,hb,speed⟩ := ((eventually_ge_atTop 0).and (D.shareRate fam pick h lp M₀)).exists
  obtain ⟨a,ap,active⟩ := activeThreshold D.T g I hp tp k
  obtain ⟨c,cp,sc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_all.mpr (fun i => ScaleData.eventuallyThreshold (D.T i) g I))
  refine ⟨ρ,W,B,R,rp,wp,hb,?_⟩
  intro s sp
  obtain ⟨y,yp,small⟩ := D.smallTotal fam pick isCompact_Icc pos
    (lt_min sp (lt_min bp (lt_min ap cp)))
  refine ⟨min s y,lt_min sp yp,?_⟩
  intro δ dp v pv pl σ
  let u := v ∘ σ
  have p : ∀ i j, 0 < u i j := fun i => pv (σ i)
  have w := pl.perm σ
  have mem : u ∈ interior (region n U) := by
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 u, ∀ j, y j ∈ U
    refine eventually_all.mpr fun j => ((continuous_apply j).tendsto u).eventually ?_
    exact residentInterior kp (fun i => by linarith [p j i])
      (fun i => ((w j).2.2 i).le.trans (le_add_of_nonneg_right zero_le_one))
      (fun i hi => (half_lt_self kp).le.trans ((w j).2.1 i hi).le)
  have m : u ∈ region n U := interior_subset mem
  have t (i) : missing A (u i) ≤ min s y := (w i).1.le.trans
    (half_lt_self (lt_min sp yp)).le
  have box (i) : DriftBox A L₀ M₀ s (u i) :=
    ⟨p i,fun j h => ((w i).2.1 j h).le,(m i).2,(t i).trans (min_le_left _ _),
      Finset.sum_pos (fun j _ => p i j) ne⟩
  have z : u ∈ selectionDomain A U y := fun i =>
    ⟨m i,fun j => (p i j).le,(t i).trans (min_le_right _ _)⟩
  have us (l) := small l u z
  have high (l) := lt_min_iff.mp (us l) |>.2
  obtain ⟨floor,lines⟩ := line u 0 δ reg m p (fun i => (box i).lower) le_rfl dp
    (fun l => by rw [translateZero]; exact (lt_min_iff.mp (high l)).1)
  have profile (l) : ProfileBounds D.T (D.raw l u) := by
    simpa only [translateZero] using! (shiftedBounds D l reg m p (le_refl (0:ℝ))).2.1
  have st (l) := active _ (reg.positive l m p) (profile l)
    (lt_min_iff.mp (lt_min_iff.mp (high l)).2).1
  have cap (l) := (st l).1.outerCap g hp tp (profile l) (st l).2 k dp
  refine ⟨mem,box,?_,cap,profile,fun l => (st l).1,fun l => (st l).2,?_,lines,
    fun i => speed i _ (box i).shelfMem (p i),floor,fun l => (lt_min_iff.mp (us l)).1.le⟩
  · intro l
    have h₀ := (st l).1
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h₀.tp.le h₀.late.le)
      (outerBounds dp h₀.value).1.le).trans (cap l)
  · rintro d dd ⟨l,ld⟩ i
    exact (sc (show d ∈ Ioo 0 c from ⟨dd,ld.trans_lt
      (lt_min_iff.mp (lt_min_iff.mp (high l)).2).2⟩) i).scale

end SpatialBarrier.Network.Selection

end

