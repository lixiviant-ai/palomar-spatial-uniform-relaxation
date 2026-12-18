module

public import SpatialRelaxation.SelectorPlan

/- Adapted from Spatial.Parts 17–21 of spatial-global-attractor (Apache-2.0).
Only finite-dimensional rate estimates are used. The scalable plan is
independent of the existence of a boundary equilibrium and of any upper
bound for the whole compatibility class. -/
@[expose] public section

/-! ### ChartBridgeParameters (Part17) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame

universe us
variable {S : Type us} {E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S}
    {M q d : S → ℝ} {κ : ℝ}

theorem residentPatches {F : Finset (Finset A)} {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (mp : ∀ i, 0 < M i) (kp : 0 < κ) (m : ℕ) :
    ∃ J : Finset (residentBox A M κ),
      Nonempty (PatchData N A F (fun i => M i+2) m (residentBox A M κ) J) :=
  patchData c isCompact_Icc (fun _ h => residentBoxPos kp h) (fun _ h i _ => h.2 i)
    (fun i _ => by linarith [mp i]) m

omit [Fintype S] [Fintype E] in
theorem groupChoices {F : Finset (Finset A)}
    (fam : terminalFamily (departureSupport (N.departure A)) F) :
    ∃ (p : ∀ k : F, E → k.val), (∀ k : F, N.Picks A k.val (p k)) ∧
      Nonempty (∀ k : F, ↥k.val) := by
  choose p a using fun k : F => terminalPick (fam.1 _ k.property)
  exact ⟨p,a,⟨fun k => ⟨(fam.1 _ k.property).1.1.choose,(fam.1 _ k.property).1.1.choose_spec⟩⟩⟩

end SpatialBarrier.Network

end


/-! ### EntryPlateauCorrection (Part18) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q : S → ℝ} {κ s t : ℝ}

theorem plateauCorrection {Y : A → F → ℕ} (ne : A.Nonempty)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (h : N.Balanced q) (kp : 0 < κ) (mp : ∀ i, 0 < M i) (m : ℕ) :
    ∀ᶠ J in atTop, ∃ B ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ H ≥ (0:ℝ), ∃ t > (0:ℝ),
      ∀ (n : ℕ) (u : Fin n → S → ℝ), (∀ i j, 0 < u i j) → Plateau A M κ t u →
      ∀ i, let v := u i
           let g := N.localDonor A F (fun j => M j+2) m J (fun _ => 1)
           fderiv ℝ g v (N.field v) ≤ N.donorBill A F v q (fun j => M j+2) m J B D ∧
           fderiv ℝ g v (N.field v) ≤ H*(missing A v + N.dissipation v q) := by
  filter_upwards [physicalCorrection ne fam c cut h kp mp m] with J p
  obtain ⟨B,bp,D,dp,t,tp,w⟩ := p
  obtain ⟨χ,x⟩ := physicalCut A M kp tp
  obtain ⟨b,H,hp,d⟩ := w t le_rfl χ x
  refine ⟨B,bp,D,dp,H,hp,t,tp,?_⟩
  intro n u up pl i v g
  have a := pl.localOne x up i
  have e : g =ᶠ[𝓝 v] N.localDonor A F (fun j => M j+2) m J χ := by
    filter_upwards [a] with y hy
    unfold g localDonor localCorrection
    rw [hy]
  rw [e.fderiv_eq]
  exact ⟨b _ (up i) a.self_of_nhds,d _ (up i)⟩

end SpatialBarrier.Network

namespace SpatialBarrier.Entry
open Network

variable {S : Type*} {n : ℕ} {v : Fin n → S → ℝ} {A : Finset S} {M : S → ℝ} {κ s t : ℝ}

theorem Plateau.mono (h : Plateau A M κ s v) (st : s ≤ t) : Plateau A M κ t v :=
  fun i => ⟨(h i).1.trans_le (by linarith),(h i).2⟩

end SpatialBarrier.Entry

end


/-! ### EntryPrimary (Part18) -/


section

open Filter Topology Set Real MeasureTheory
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame Correction Network

universe us uo
variable {S : Type us} {E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q d : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)


def PrimaryPlan (a : Fin n → ℝ) (q : S → ℝ) (L X H : ℝ) : Prop :=
  let D := C.selection e p r kp big pp (fun _ => 1)
  let b := N.localDonor A F (fun i => M i+2) m J (fun _ => 1)
  ∀ ρ > (0:ℝ), ∀ W ≥ (1:ℝ), ∀ B₀ ≥ (0:ℝ), ∀ R : ℕ,
    ∃ Y ≥ (0:ℝ), ∃ Z ≥ (0:ℝ), ∃ s > (0:ℝ), s ≤ 1 ∧ ∃ s' > (0:ℝ), s' ≤ s ∧
      ∀ δ > (0:ℝ), δ ≤ s →
      ∀ z, (∀ i, 0 < z i) → N.SameClass z q → Tube A (2*κ) s z →
      ∀ u, (∀ i j, 0 < u i j) → Plateau A M κ s' u → joint N q z u ≤ s →
      (∀ σ : Equiv.Perm (Fin n), D.PlateauData (residentBox A M κ) q (fun i => M i+2)
        κ s G I L X H ρ W B₀ R δ (u ∘ σ)) →
      (∃ i, Y*joint N q z u < missing A (u i)) →
      orbit (drift N a (fun l v => (D.raw l v).kernel D.T G I δ) b) u ≤ Z*joint N q z u

omit [DecidableEq S] in
theorem boundDrift (h : N.Balanced q) (a : Fin n → ℝ) (ap : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    {Λ : Type*} [Fintype Λ] (f : Λ → (Fin n → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ)
    (u : Fin n → S → ℝ) (up : ∀ i j, 0 < u i j) (z : S → ℝ)
    {Y V B₁ : ℝ} (vp : 0 ≤ V)
    (ext : ∀ i, missing A (u i) ≤ Y*joint N q z u)
    (main : (∑ l, fderiv ℝ (f l) u (N.field ∘ u)) ≤ B₁*joint N q z u)
    (cor : ∀ i, fderiv ℝ b (u i) (N.field (u i)) ≤
      V*(missing A (u i) + N.dissipation (u i) q)) :
    drift N a f b u ≤ (B₁+V*(Y+1))*joint N q z u := by
  rw [add_mul]
  refine add_le_add main ?_
  have le (i) : fderiv ℝ b (u i) (N.field (u i)) ≤ V*(Y+1)*joint N q z u :=
    (cor i).trans (by
      rw [mul_assoc,add_mul,one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (ext i) (jointCoordinate h z u up i)) vp)
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (ap i)).trans_eq
    (by rw [← Finset.sum_mul,mass,one_mul])

omit [DecidableEq S] in
theorem exteriorOrbit {f : (Fin n → S → ℝ) → ℝ} {u : Fin n → S → ℝ}
    {V : ℝ} (z : S → ℝ)
    (w : ∀ σ : Equiv.Perm (Fin n), f (u ∘ σ) ≤ V*joint N q z (u ∘ σ)) :
    orbit f u ≤ V*joint N q z u := by
  have b (σ : Equiv.Perm (Fin n)) : f (u ∘ σ) ≤ V*joint N q z u := (w σ).trans_eq
    (congrArg (V * ·) (Equiv.sum_comp σ (fun i => deviation N q z (u i))))
  exact (Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (b σ) (uniformNonneg σ)).trans_eq
    (by rw [← Finset.sum_mul,uniformMass,one_mul])

end SpatialBarrier.Entry

end


/-! ### EntryPrimaryPlateau (Part18) -/


section

open Filter Topology Set Real MeasureTheory
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame Correction Network

universe us uo
variable {S : Type us} {E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q d : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)


theorem PrimaryPlan.toPlateauPlan {a : Fin n → ℝ} {L X H Z : ℝ}
    (h : N.Balanced q) (ne : A.Nonempty)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (p k))
    (kpos : 0 < κ) (g : ValidPrice G L X H Z) (hp : 0 ≤ H) (k : Fin n)
    (a₀ : Fin n → β) (ap : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    (reg : (C.selection e p r kp big pp (fun _ => 1)).Regular (residentBox A M κ))
    (sample : ∀ ρ > (0:ℝ), ∀ W ≥ (1:ℝ), ∀ B₀ ≥ (0:ℝ), ∀ (R : ℕ), ∀ D ≥ (0:ℝ),
      C.SamplePayment e p r kp big pp G I q κ L X H ρ W B₀ R D 0)
    (cor : ∃ V ≥ (0:ℝ), ∃ t > (0:ℝ), ∀ u : Fin n → S → ℝ, (∀ i j, 0 < u i j) →
      Plateau A M κ t u → ∀ i,
        fderiv ℝ (N.localDonor A F (fun j => M j+2) m J (fun _ => 1)) (u i) (N.field (u i)) ≤
          V*(missing A (u i) + N.dissipation (u i) q))
    (pl : PrimaryPlan C e p r kp big pp G I J a q L X H) :
    PlateauPlan C e p r kp big pp G I J a q := by
  let D := C.selection e p r kp big pp (fun _ => 1)
  obtain ⟨ρ,W,B₀,R,rp,wp,bp,dat⟩ := D.plateauData ne fam pick kpos h reg g hp
    (C.kpos e kp big pp) I k
  obtain ⟨Y,yp,Z,zp,s,sp,su,s',sp',_,w⟩ := pl ρ rp W wp B₀ bp R
  obtain ⟨V,vp,t,tp,ex⟩ := cor
  obtain ⟨ε,ep,data⟩ := dat s sp
  obtain ⟨Q,qp,b⟩ := C.exteriorMain e p r kp big pp g hp h reg isCompact_Icc yp wp a₀
    (sample ρ rp W wp B₀ bp R _ (Selection.tailFactorPos wp yp n))
  let C₀ := max Z (Q+V*(Y+1))
  let τ := min s' (min ε t)
  refine ⟨τ,lt_min sp' (lt_min ep tp),C₀,zp.trans (le_max_left _ _),s,sp,?_⟩
  intro δ dp du _ f z pm cl tube u up cut j
  have j₀ : 0 ≤ joint N q z u := Finset.sum_nonneg fun i _ =>
    add_nonneg (N.entropyPositive h.1 (up i)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have sm : τ ≤ min ε t := min_le_right _ _
  have atSlots := data δ dp u up (cut.mono (sm.trans (min_le_left _ _)))
  by_cases a₁ : ∃ i, Y*joint N q z u < missing A (u i)
  · exact (w δ dp du z pm cl tube u up (cut.mono (min_le_left _ _)) j atSlots a₁).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) j₀)
  push Not at a₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) j₀)
  apply exteriorOrbit z
  intro σ
  have eq : joint N q z (u ∘ σ) = joint N q z u :=
    Equiv.sum_comp σ (fun i => deviation N q z (u i))
  have y (i) : missing A ((u ∘ σ) i) ≤ Y*joint N q z (u ∘ σ) := by rw [eq]; exact a₁ (σ i)
  have up' := fun i => up (σ i)
  have plt := (cut.mono (sm.trans (min_le_right _ _))).perm σ
  exact boundDrift h a ap mass f _ (u ∘ σ) up' z vp y
    (b z _ y (eq.trans_le (j.trans su)) s su δ dp (atSlots σ)) (ex _ up' plt)

end SpatialBarrier.Entry

end


/-! ### OutputConstants (Part18) -/


section

open Real
namespace SpatialBarrier.Frame

theorem outputConstants {n : ℕ} {J ι : Type*} [Fintype J] [Fintype ι] (S : J → ScaleData n ι) :
    ∃ A Z : ℝ, 0 < A ∧ 0 < Z ∧
      (∀ i j, 2*((S i).K j+(S i).P j) ≤ A) ∧
      (∀ i j, 2*((S i).K j+2*(S i).P j)*Z ≤ 1) ∧
      (∀ i j, 4*(S i).B j ≤ A) := by
  let f := fun i j => 4*(S i).B j + 4*((S i).K j+(S i).P j)
  let A := 1 + ∑ i, ∑ j, |f i j|
  have ap : 0 < A := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have w (i j) : f i j ≤ A := (le_abs_self _).trans ((Finset.single_le_sum
    (fun j _ => abs_nonneg (f i j)) (Finset.mem_univ j)).trans ((Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (f i j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)))
  refine ⟨A,A⁻¹,ap,inv_pos.mpr ap,?_,?_,?_⟩ <;> intro i j
  · unfold f at w
    linarith [(S i).kp j,(S i).big j,(S i).pp j,w i j]
  · rw [← div_eq_mul_inv,div_le_iff₀ ap,one_mul]
    unfold f at w
    linarith [(S i).kp j,(S i).big j,w i j]
  unfold f at w
  linarith [(S i).kp j,(S i).pp j,w i j]

theorem sampleAlgebra {Z L C Q J η R A B P D G : ℝ} (zp : 0 ≤ Z) (jp : 0 ≤ J)
    (qp : 0 ≤ Q) (e : η = 1/(4*(1+Z)))
    (budget : R ≤ A + Z*(L*J + η*Q)) (slope : B+A+P ≤ D)
    (bound : G ≤ C*J-(1-1/4)*Q-D) :
    G ≤ |C+Z*L| *J-(1/2)*Q-R-P-B := by
  have t : Z*η ≤ 1/4 := by
    rw [e,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith only [budget,slope,bound,mul_le_mul_of_nonneg_right t qp,
    mul_le_mul_of_nonneg_right (le_abs_self (C+Z*L)) jp]

end SpatialBarrier.Frame

end


/-! ### SampleBudget (Part18) -/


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
theorem PatchData.sampleBudget [Nonempty (Fin n)] {M₀ : ℝ} {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun x (k : F) => x ∈ k.val) j (Y j))
    (h : N.Balanced q) (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (pick : ∀ k : F, N.Picks A k.val (p k)) (g : ValidPrice G L X H M₀)
    (I : Finset (Fin n)) (κ W B₀ : ℝ) (R : ℕ) (rp : 0 < ρ) (cp : 0 ≤ C)
    (pay : ∀ y i, γ*d.length y i ≤ 1) :
    d.SamplePayment e p r kp big pp G I q κ L X H ρ W B₀ R C γ := by
  classical
  unfold PatchData.SamplePayment
  extract_lets D
  obtain ⟨A₀,β₀,ap,bp,cov,small,cover⟩ := outputConstants D.T
  let Z := N.outputMax A F M m
  let η := 1/(4*(1+Z))
  have zp : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ep : 0 < η := by unfold η; positivity
  let U₀ := ((R:ℝ)*√(2*(4*(∑ i, (D.T i).curveMax X)+400)/ρ)*B₀)^2/(4*(1/4))
  let V := outletRate A₀ (refCeiling D.T L H) 2 C (pathCeiling D.T A₀ β₀ L X R) ρ η
  refine ⟨|U₀+Z*(n*V)|,abs_nonneg _,?_⟩
  intro reg u z s δ a₀ T dp b hu up free off sel src law
  let J := joint N q z u
  have jp : 0 ≤ J := Finset.sum_nonneg fun i _ => add_nonneg (N.entropyPositive h.1 (up i))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have qp : 0 ≤ law.avg (D.commonCost u 0 δ G I) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (law.pos l)
      (Finset.sum_nonneg fun k _ => (b.lines k l).2.2.1)
  have ub (i j) (_ : j ∉ A) : u i j ≤ M j := (b.box i).upper j
  have tu (l) : (D.raw l u).total ≤ 1 := by linarith [(b.act l).tp,(b.act l).small]
  have paid := D.slotPaid u G I δ reg hu up pick fam rp dp (by norm_num : (0:ℝ) < 1/4)
    b.lines q z B₀ b.speed h.1 g (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => Filter.EventuallyEq.rfl) b.act
  have budget := d.singletonBudget e p r kp big pp (fun _ => 1) u c g I T γ δ η (V*J) pay
    up ub hu (T := D) rfl reg (fun l => reg.positive l hu up) tu off ap bp dp rp ep cp
    (by norm_num : (0:ℝ) ≤ 2) jp cov small cover b.lines b.scale sel b.wt src rfl
  rw [← mul_assoc (n:ℝ) V] at budget
  refine sampleAlgebra (L := n*V) (C := U₀) zp jp qp (show η = _ from rfl) budget ?_ paid
  rw [← law.add,← law.add]
  apply law.mono
  intro l
  rw [← d.slotCorrection e p r kp big pp (fun _ => 1) u l reg hu up g I δ a₀ (b.act l).tp,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have w := D.slotAllocation u G I δ k l (reg.positive l hu up) h fam cut T free (up k) (ub k)
    (pick (e k)) (reg.share k _ (hu k) _).1 dp (b.lines k l)
  change _ ≤ D.slotField u G I δ k l (reg.positive l hu up) + D.slotExtra u G I δ k l
  rw [add_right_comm _ (D.slotExtra u G I δ k l),add_right_comm _ (D.slotExtra u G I δ k l)]
  exact add_le_add w le_rfl

end SpatialBarrier.Network

end


/-! ### ProxyInputs (Part18) -/


section

open SpatialBarrier.Frame Real
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    {N : Network S E} {P : ScaleData n ι} {A : Finset S} {u : Fin n → S → ℝ}
    {i : Fin n → S} {p : Fin n → ℝ} {o : ι → S}

theorem highSmall {x : S → ℝ} {a : S → ℕ} {T : ℝ}
    (hu : ∀ j, 0 < x j) (tp : 0 < T) (tu : T ≤ 1) (tube : ∀ j ∈ A, x j ≤ T)
    (high : 2 ≤ ∑ j ∈ A, a j) : monomial (missingPart A x) a ≤ T^2 := by
  obtain ⟨j,hj,p⟩ : ∃ j ∈ A, 0 < a j := by
    by_contra! h
    have z := Finset.sum_eq_zero (s := A) (f := a) (fun j hj => Nat.eq_zero_of_le_zero (h j hj))
    omega
  rw [sq]
  exact (spareFactor hu (fun k h => (tube k h).trans tu) tube high hj p).trans
    (mul_le_mul_of_nonneg_right (tube j hj) tp.le)

theorem proxyInputs {e : E} {K J T M ε t q ρ B C : ℝ} {z y : Fin n → ℝ}
    (tp : 0 < T) (tu : T ≤ 1) (qp : 0 < q) (kp : 0 ≤ K) (jp : 0 ≤ J)
    (mp : 0 ≤ M) (ep : 0 ≤ ε) (time : 0 < t) (small : t ≤ 1)
    (hu : ∀ k j, 0 < u k j) (tube : ∀ k j, j ∈ A → u k j ≤ T)
    (high : 2 ≤ ∑ j ∈ A, N.src e j)
    (maximum : ∀ k, monomial (missingPart A (u k)) (N.src e) ≤ M)
    (mem : ∀ k, i k ∈ A) (pp : ∀ k, 0 < p k) (pu : ∀ k, p k ≤ 1)
    (member : ∀ k, P.x k = u k (i k)/p k)
    (don : ∀ j, o j ∈ A) (amount : ∀ j, P.b j = u (P.slot j) (o j))
    (xt : ∀ k, P.x k ≤ t) (zp : ∀ k, 0 < z k)
    (root : ∀ k, (√(P.x k)-√(y k))^2 ≤ K*J)
    (osc : ∀ k, (√(z k)-√(y k))^2 ≤ K*J)
    (size : 2*(8*K+4) ≤ C) (bp : 0 ≤ B)
    (donor : ∀ j, P.b j ≤ P.K j*t*P.x (P.slot j)/2+B*J/2)
    (cap : ∀ j, q*T^2 ≤ P.B j*t^2) (shift : ∀ j, q*T ≤ ε*(P.P j*t))
    (near : ∀ k, 2*t+(z k+J+ε*M/T) ≤ ρ)
    (du : ∀ k, z k+J+ε*M/T ≤ 1) :
    P.WithinProxy (N.sampledArrow P A u i p o e (fun k => z k+J+ε*M/T) (2*C*(T*J+ε*M)))
      C B t q ρ := by
  let m := fun k => monomial (missingPart A (u k)) (N.src e)
  let d := fun k => z k+J+ε*M/T
  have mm (k) : 0 < m k := monomialPos (fun j => by
    by_cases h : j ∈ A <;> simp [missingPart,h,hu k j]) _
  have dc (k) : 0 < d k := by unfold d; have := zp k; positivity
  have jd (k) : J ≤ d k := (le_add_of_nonneg_left (zp k).le).trans
    (le_add_of_nonneg_right (by positivity))
  have field (k) : 0 < N.flux (residentPart A (u k)) e :=
    mul_pos (N.positive e) (monomialPos (residentPos A (fun j _ => hu k j)) _)
  have cp : 0 ≤ C := by linarith
  have cmp (k) := groupProxy (P.pos k).le (zp k).le jp (mul_nonneg ep mp) tp kp (root k) (osc k)
  refine ⟨fun k => (mm k).le,dc,du,by simp only [sampledArrow]; positivity,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun k j => (add_le_add (mul_le_mul_of_nonneg_left (xt j) (by norm_num : (0:ℝ) ≤ 2))
      le_rfl).trans (near k)
  · exact fun k => (cmp k).2.trans (mul_le_mul_of_nonneg_right (by linarith) (dc k).le)
  · intro k j
    exact (donor j).trans (add_le_add le_rfl (by gcongr; exact jd k))
  · exact fun j => (mul_le_mul_of_nonneg_left
      (highSmall (hu _) tp tu (tube _) high) qp.le).trans (cap j)
  · intro j
    let k := P.slot j
    have le : ε*M/T ≤ d k := le_add_of_nonneg_left (add_nonneg (zp k).le jp)
    have r : q*M ≤ ε*M/T*(P.P j*t) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ tp]
      linarith only [mul_le_mul_of_nonneg_right (shift j) mp]
    exact (mul_le_mul_of_nonneg_left (maximum k) qp.le).trans
      (r.trans (mul_le_mul_of_nonneg_right le (mul_pos (P.pp j) time).le))
  · intro k
    simp only [sampledArrow]
    have := field k
    have := pp k
    constructor <;> positivity
  · intro j
    simp only [sampledArrow]
    have := field (P.slot j)
    constructor <;> positivity
  · intro k nz
    have a : 0 < N.src e (i k) := Nat.pos_of_ne_zero fun h => nz (by simp [sampledArrow,h])
    have sp := spareFactor (hu k) (fun j h => (tube k j h).trans tu) (tube k) high (mem k) a
    have l : u k (i k) ≤ P.x k := by
      rw [member]
      exact le_div_self (hu _ _).le (pp k) (pu k)
    refine spareCharge tp (mm k).le cp jp (mul_nonneg ep mp)
      (sp.trans (mul_le_mul_of_nonneg_right (by linarith [P.pos k]) tp.le)) ?_
    exact (cmp k).1.trans (mul_le_mul_of_nonneg_right (by linarith) (by have := P.pos k; positivity))
  intro j nz
  let k := P.slot j
  have a : 0 < N.src e (o j) := Nat.pos_of_ne_zero fun h => nz (by simp [sampledArrow,h])
  let v := (P.x k+P.b j)/2
  have xp := P.pos k
  have b := P.bp j
  have l : P.b j ≤ T := (amount j).trans_le (tube k _ (don j))
  have vp : 0 < v := by unfold v; positivity
  refine ⟨v,vp,by unfold v; linarith [xt k],le_rfl,?_⟩
  have sp := spareFactor (hu k) (fun r h => (tube k r h).trans tu) (tube k) high (don j) a
  rw [← show P.b j = u k (o j) from amount j] at sp
  refine spareCharge tp (mm k).le cp jp (mul_nonneg ep mp)
    (sp.trans (mul_le_mul_of_nonneg_right (by unfold v; linarith) tp.le)) ?_
  refine (cmp k).1.trans ?_
  have w : P.x k+J+ε*M/T ≤ 2*(v+J+ε*M/T) := by
    unfold v
    linarith [div_nonneg (mul_nonneg ep mp) tp.le]
  exact (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 8*K+4)).trans
    (by rw [← mul_assoc,mul_comm _ (2:ℝ)]; exact mul_le_mul_of_nonneg_right size (by positivity))

end SpatialBarrier.Network

end


/-! ### PhysicalMax (Part18) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {r a : S → ℕ} {s J : ℝ} {u v : S → ℝ}

theorem twoSampleProduct (up : ∀ i, 0 < u i) (vp : ∀ i, 0 < v i)
    (tube : ∀ i ∈ A, u i ≤ s) (sp : 0 ≤ s) (su : s ≤ 1) (jp : 0 ≤ J)
    (osc : ∀ i ∈ A, |√(u i)-√(v i)| ≤ √J) (supp : ∀ i, i ∉ A → a i = 0)
    (high : 2 ≤ ∑ i ∈ A, a i) :
    monomial (missingPart A u) a ≤ productFactor a 2*(monomial (missingPart A v) a+s*J) := by
  have p (x : S → ℝ) (xp : ∀ i, 0 < x i) (i) : 0 < missingPart A x i := by
    unfold missingPart
    split
    · exact xp _
    exact one_pos
  have m (i) (h : 0 < a i) : i ∈ A := by by_contra t; exact h.ne' (supp i t)
  refine spareProduct a (by norm_num) jp sp (p u up) (p v vp) ?_ ?_
  · intro i b
    rw [show missingPart A u i = u i by simp [missingPart,m i b]]
    exact spareFactor up (fun j w => (tube j w).trans su) tube high (m i b) b
  intro i b
  have sq := pow_le_pow_left₀ (abs_nonneg _) (osc i (m i b)) 2
  rw [sq_abs,sq_sqrt jp] at sq
  simp only [missingPart,ite_eq_left (m i b)]
  nlinarith only [sq,sq_sqrt (up i).le,sq_sqrt (vp i).le,sq_nonneg (√(u i)-2*√(v i))]

theorem linkageTransfer (N : Network S E) (A : Finset S) (r : S → ℕ)
    (support : ∀ i, i ∉ A → r i = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s J : ℝ) (u v : S → ℝ),
    (∀ i, 0 < u i) → (∀ i, 0 < v i) → (∀ i ∈ A, u i ≤ s) → 0 ≤ s → s ≤ 1 → 0 ≤ J →
    (∀ i ∈ A, |√(u i)-√(v i)| ≤ √J) →
    ∀ a, N.linked A r a → 2 ≤ ∑ i ∈ A, a i →
      monomial (missingPart A u) a ≤ C*(monomial (missingPart A v) a+s*J) := by
  classical
  have p (a : S → ℕ) (_ : a ∈ N.linkage A r) := productFactorPos a (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨1+∑ a ∈ N.linkage A r, productFactor a 2,
    le_add_of_nonneg_right (Finset.sum_nonneg p),?_⟩
  intro s J u v up vp tube sp su jp osc a l h
  have pos (i) : 0 < missingPart A v i := by
    unfold missingPart
    split
    · exact vp _
    exact one_pos
  exact (twoSampleProduct up vp tube sp su jp osc (l.support support) h).trans
    (mul_le_mul_of_nonneg_right ((Finset.single_le_sum p (memLinkage.mpr l)).trans
      (le_add_of_nonneg_left zero_le_one)) (add_nonneg (monomialPos pos _).le (mul_nonneg sp jp)))

end SpatialBarrier.Network

end


/-! ### ExactSplit (Part18) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {r : S → ℕ} {δ L : ℝ}

theorem exactSplit (N : Network S E) (A : Finset S) (r : S → ℕ)
    (support : ∀ i, i ∉ A → r i = 0) (dp : 0 < δ) (du : δ ≤ 1) (lp : 0 ≤ L) :
    ∃ H k : ℝ, 1 ≤ H ∧ 0 ≤ k ∧ ∀ (u : X → S → ℝ) (s J b : ℝ) (m : (S → ℕ) → ℝ),
    (∀ x i, 0 < u x i) → (∀ x i, i ∈ A → u x i ≤ s) → 0 ≤ s → s ≤ 1 → 0 ≤ J →
    (∀ x y, ∀ i ∈ A, |√(u x i)-√(u y i)| ≤ √J) →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      (∀ x, monomial (missingPart A (u x)) y ≤ m y) ∧ m y ≤ b ∧
      ∃ x, m y ≤ monomial (missingPart A (u x)) y) →
    (k*s*J < b → ∃ a, N.linked A r a ∧ 2 ≤ ∑ i ∈ A, a i ∧ m a < δ*b) ∨
    (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → ∀ x,
      L*J*s < monomial (missingPart A (u x)) a ∧ monomial (missingPart A (u x)) a ≤ b ∧
      b ≤ H*monomial (missingPart A (u x)) a) := by
  classical
  obtain ⟨C,cp,g⟩ := N.linkageTransfer A r support
  let H := 2*C/δ
  have hp : 1 ≤ H := (le_div_iff₀ dp).mpr (by linarith only [cp,du])
  have ph := one_pos.trans_le hp
  refine ⟨H,H*(L+1),hp,by positivity,?_⟩
  intro u s J b m up tube sp su jp osc mass
  by_cases t : H*(L+1)*s*J < b
  · by_cases z : ∃ a, N.linked A r a ∧ 2 ≤ ∑ i ∈ A, a i ∧ m a < δ*b
    · exact .inl (fun _ => z)
    right
    intro a l high x
    have y := memLinkage.mp l
    obtain ⟨all,mb,w,mw⟩ := mass a y high
    have d : δ*b ≤ m a := le_of_not_gt fun h => z ⟨a,y,high,h⟩
    have q := mw.trans (g s J _ _ (up w) (up x) (tube w) sp su jp (osc w x) a y high)
    have h : H*(s*J) < b := by linarith only [t,mul_nonneg (mul_nonneg ph.le lp) (mul_nonneg sp jp)]
    have e : H*δ = 2*C := div_mul_cancel₀ _ dp.ne'
    have f : b ≤ H*monomial (missingPart A (u x)) a := by
      apply (mul_le_mul_iff_right₀ dp).mp
      linarith only [d,q,mul_lt_mul_of_pos_left h dp,congrArg (fun v => v*(s*J)) e,
        congrArg (fun v => v*monomial (missingPart A (u x)) a) e]
    refine ⟨(mul_lt_mul_iff_right₀ ph).mp ?_,(all x).trans mb,f⟩
    linarith only [t,f,mul_nonneg ph.le (mul_nonneg sp jp)]
  exact .inl (fun h => (t h).elim)

end SpatialBarrier.Network

end


/-! ### LinkPeak (Part18) -/


section

namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X] [Nonempty X]
    {N : Network S E} {q : S → ℝ} {A : Finset S} {r : S → ℕ}

theorem Balanced.linkPeak (g : N.Balanced q) (high : 2 ≤ ∑ j ∈ A, r j)
    (u : X → S → ℝ) {s : ℝ} (up : ∀ x i, 0 < u x i) (sp : 0 < s) (su : s ≤ 1)
    (tube : ∀ x, ∀ i ∈ A, u x i ≤ s) :
    ∃ (m : (S → ℕ) → ℝ) (y : S → ℕ), (∀ a, 0 ≤ m a) ∧ m 0 = 0 ∧
      y ∈ N.linkage A r ∧ 2 ≤ ∑ i ∈ A, y i ∧ N.linkage A y = N.linkage A r ∧
      N.linkHigh A y = N.linkHigh A r ∧ 0 < m y ∧ m y ≤ s^2 ∧
      (∀ z, N.linked A y z → 2 ≤ ∑ i ∈ A, z i →
        (∀ x, monomial (missingPart A (u x)) z ≤ m z) ∧ m z ≤ m y ∧
        ∃ x, m z ≤ monomial (missingPart A (u x)) z) ∧
      ∀ e ∈ N.linkHigh A r, ∀ x, monomial (missingPart A (u x)) (N.src e) ≤ m y := by
  classical
  let a := fun z x => monomial (missingPart A (u x)) z
  choose x _ hx using fun z => Finset.exists_max_image Finset.univ (a z) Finset.univ_nonempty
  let m := fun z : S → ℕ => if 2 ≤ ∑ i ∈ A, z i then a z (x z) else 0
  let T := (N.linkage A r).filter fun z => 2 ≤ ∑ i ∈ A, z i
  obtain ⟨y,mem,peak⟩ := Finset.exists_max_image T m
    ⟨r,Finset.mem_filter.mpr ⟨memLinkage.mpr .refl,high⟩⟩
  obtain ⟨l,h⟩ := Finset.mem_filter.mp mem
  have pos (z) : 0 < a z (x z) := by
    apply monomialPos
    intro i
    unfold missingPart
    split
    · exact up _ _
    exact one_pos
  have eq : N.linkage A y = N.linkage A r := by
    ext z
    rw [memLinkage,memLinkage]
    exact ⟨fun t => (memLinkage.mp l).trans t,fun t => (g.linkSymm (memLinkage.mp l)).trans t⟩
  have bound (z) (t : z ∈ N.linkage A r) (hz : 2 ≤ ∑ i ∈ A, z i) :
      (∀ i, a z i ≤ m z) ∧ m z ≤ m y ∧ ∃ i, m z ≤ a z i := by
    refine ⟨?_,peak _ (Finset.mem_filter.mpr ⟨t,hz⟩),x z,?_⟩
    · simpa only [m,ite_eq_left hz] using! fun i => hx z i (Finset.mem_univ _)
    simp only [m,ite_eq_left hz,le_refl]
  refine ⟨m,y,?_,?_,l,h,eq,by simp only [linkHigh,eq],?_,?_,?_,?_⟩
  · intro z
    unfold m
    split
    · exact (pos z).le
    exact le_rfl
  · simp [m]
  · simpa only [m,ite_eq_left h] using! pos y
  · simpa only [m,ite_eq_left h,a] using! highSmall (up (x y)) sp su (tube (x y)) h
  · intro z lz hz
    exact bound z (eq ▸ memLinkage.mpr lz) hz
  intro e he i
  obtain ⟨t,w⟩ := (Finset.mem_filter.mp he).2
  have p := bound _ t (by rwa [projectedDegree])
  rw [← projectMass A (u i) (N.src e)]
  exact (p.1 i).trans p.2.1

end SpatialBarrier.Network

end


/-! ### TraceHighPrimaryTrim (Part18) -/


section

open Real
namespace SpatialBarrier.Network.Selection

variable {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {A : Finset S} {n : ℕ}
    {q L : S → ℝ} {T J : ℝ} {u : Fin n → S → ℝ}

structure Primary (N : Network S E) (A : Finset S) (q L M : S → ℝ)
    (u : Fin n → S → ℝ) (W Z₀ T J : ℝ) : Prop where
  lo : ∀ i j, j ∉ A → L j ≤ u i j
  ub : ∀ i j, j ∉ A → u i j < M j
  hi : ∀ i, u i ≤ M
  tube : ∀ i, ∀ j ∈ A, W*u i j ≤ T
  full : ∃ i, ∃ j ∈ A, T ≤ Z₀*W*u i j
  tp : 0 < T
  tu : T ≤ 1
  jp : 0 ≤ J
  paid : ∀ i, N.dissipation (u i) q ≤ J
  dist : ∀ i j k, |√(u i k)-√(u j k)| ≤ √J

variable {M : S → ℝ} {W W' Z₀ : ℝ}

theorem Primary.slim (b : Primary N A q L M u (W*W') Z₀ T J)
    (w' : 1 ≤ W') :
    Primary N A q L M u W Z₀ (T/W') J := by
  have p := one_pos.trans_le w'
  refine ⟨b.lo,b.ub,b.hi,?_,?_,div_pos b.tp p,(div_le_iff₀ p).mpr ?_,b.jp,b.paid,b.dist⟩
  · intro i j a
    rw [le_div_iff₀ p,mul_right_comm]
    exact b.tube i j a
  · obtain ⟨i,j,a,h⟩ := b.full
    refine ⟨i,j,a,(div_le_iff₀ p).mpr ?_⟩
    exact h.trans_eq (by ring)
  rw [one_mul]
  exact b.tu.trans w'

theorem Primary.localBound (b : Primary N A q L M u W Z₀ T J)
    (wp : 1 ≤ W) (up : ∀ i j, 0 < u i j) (i j) (a : j ∈ A) : u i j ≤ T :=
  (le_mul_of_one_le_left (up i j).le wp).trans (b.tube i j a)

end SpatialBarrier.Network.Selection

end


/-! ### EntryPrimaryRegion (Part18) -/


section

open Real Filter Topology Set
open SpatialBarrier.Network SpatialBarrier.Network.Selection
namespace SpatialBarrier.Entry

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
  {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
  {M q : S → ℝ} {κ s W Z H T J : ℝ} {n : ℕ} {u : Fin n → S → ℝ}

omit [DecidableEq S] in
theorem jointDistance (h : N.Balanced q) (z : S → ℝ) (up : ∀ i j, 0 < u i j)
    (i k : Fin n) (j : S) :
    |√(u i j)-√(u k j)| ≤ √(4*joint N q z u) := by
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  nlinarith only [jointPoint h z up i j,jointPoint h z up k j,
    sq_nonneg (√(u i j)+√(u k j)-2*√(z j))]

omit [DecidableEq S] in
theorem primaryRegion (h : N.Balanced q) (ne : A.Nonempty)
    (wp : 1 ≤ W) (zp : 1 ≤ Z) (hp : 1 ≤ H) (sp : 0 < s) :
    ∃ Y ≥ (0:ℝ), ∃ ε > (0:ℝ), ε ≤ s ∧ ∀ z (u : Fin n → S → ℝ),
      (∀ i j, 0 < u i j) → Plateau A M κ ε u →
      (∃ i, Y*joint N q z u < missing A (u i)) →
      ∃ T > (0:ℝ), T ≤ s ∧ H*(4*joint N q z u) ≤ T ∧
        Primary N A q (fun _ => κ) (fun i => M i+2) u W Z T (4*joint N q z u) := by
  classical
  have wp₀ := zero_lt_one.trans_le wp
  have hp₀ := zero_lt_one.trans_le hp
  let Y : ℝ := A.card*H*4
  let ε := min s ((min s 1)/W)
  have ep : 0 < ε := lt_min sp (div_pos (lt_min sp one_pos) wp₀)
  refine ⟨Y,by unfold Y; positivity,ε,ep,min_le_left _ _,?_⟩
  rintro z u up pl ⟨i,hit⟩
  let R : Finset (Fin n × S) := Finset.univ ×ˢ A
  have r : R.Nonempty := ⟨(i,ne.choose),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,ne.choose_spec⟩⟩
  obtain ⟨⟨k,j⟩,mem,peak⟩ := R.exists_max_image (fun x => u x.1 x.2) r
  have aj : j ∈ A := (Finset.mem_product.mp mem).2
  have top (i) (l) (a : l ∈ A) : u i l ≤ u k j :=
    peak (i,l) (Finset.mem_product.mpr ⟨Finset.mem_univ _,a⟩)
  let T := W*u k j
  have tp := mul_pos wp₀ (up k j)
  have jp := (N.entropyPositive h.1 (up i)).trans (jointCoordinate h z u up i)
  have max₀ : u k j ≤ T := le_mul_of_one_le_left (up k j).le wp
  have lo : H*(4*joint N q z u) ≤ T := by
    have b : missing A (u i) ≤ (A.card:ℝ)*T := by
      refine (Finset.sum_le_sum fun l a => (top i l a).trans max₀).trans_eq ?_
      rw [Finset.sum_const,nsmul_eq_mul]
    by_contra! w
    have y := mul_le_mul_of_nonneg_left w.le (Nat.cast_nonneg (α := ℝ) A.card)
    unfold Y at hit
    linarith only [hit,b,y]
  have tu : T ≤ min s 1 := by
    have b : u k j ≤ missing A (u k) := Finset.single_le_sum (fun i _ => (up k i).le) aj
    have l : u k j ≤ ε := b.trans ((pl k).1.le.trans (half_lt_self ep).le)
    exact (mul_comm _ _).trans_le ((le_div_iff₀ wp₀).mp (l.trans (min_le_right _ _)))
  refine ⟨T,tp,tu.trans (min_le_left _ _),lo,fun i l a => ((pl i).2.1 l a).le,
    fun i l _ => ((pl i).2.2 l).trans (lt_add_of_pos_right _ (by norm_num)),
    fun i l => (((pl i).2.2 l).trans (lt_add_of_pos_right _ (by norm_num))).le,
    fun i l a => mul_le_mul_of_nonneg_left (top i l a) wp₀.le,⟨k,j,aj,?_⟩,
    tp,tu.trans (min_le_right _ _),by positivity,
    fun i => (jointCoordinate h z u up i).trans (le_mul_of_one_le_left jp (by norm_num)),
    jointDistance h z up⟩
  rw [mul_assoc]
  exact le_mul_of_one_le_left tp.le zp

end SpatialBarrier.Entry

end


/-! ### EntryScaled (Part18) -/


section

open Filter Topology Set Real MeasureTheory
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame Correction Network

universe us uo
variable {S : Type us} {E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q d : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)


def ScaledPlan (a : Fin n → ℝ) (q : S → ℝ) (L X H : ℝ) : Prop :=
  let D := C.selection e p r kp big pp (fun _ => 1)
  let b := N.localDonor A F (fun i => M i+2) m J (fun _ => 1)
  ∀ ρ > (0:ℝ), ∀ W ≥ (1:ℝ), ∀ B₀ ≥ (0:ℝ), ∀ R : ℕ,
    ∃ W' ≥ (1:ℝ), ∃ Z ≥ (1:ℝ), ∃ H' ≥ (1:ℝ),
    ∃ C₀ ≥ (0:ℝ), ∃ s > (0:ℝ), s ≤ 1 ∧
    ∀ δ > (0:ℝ), δ ≤ s → ∀ (z : S → ℝ) (u : Fin n → S → ℝ),
    (∀ i j, 0 < u i j) → Plateau A M κ s u →
    ∀ T J₀, J₀ = 4*joint N q z u →
    Selection.Primary N A q (fun _ => κ) (fun i => M i+2) u W' Z T J₀ →
    H'*J₀ ≤ T → T ≤ s →
    (∀ σ : Equiv.Perm (Fin n), D.PlateauData (residentBox A M κ) q (fun i => M i+2)
      κ s G I L X H ρ W B₀ R δ (u ∘ σ)) →
    orbit (drift N a (fun l v => (D.raw l v).kernel D.T G I δ) b) u ≤ C₀*J₀

theorem ScaledPlan.primary {a : Fin n → ℝ} {L X H : ℝ}
    (h : N.Balanced q) (ne : A.Nonempty)
    (plan : ScaledPlan C e p r kp big pp G I J a q L X H) :
    PrimaryPlan C e p r kp big pp G I J a q L X H := by
  unfold PrimaryPlan
  intro D b ρ rp W wp B₀ bp R
  obtain ⟨W',wp',Z,zp,H',hp,C₀,cp,s,sp,one,bound⟩ := plan ρ rp W wp B₀ bp R
  obtain ⟨Y,yp,ε,ep,es,region⟩ := primaryRegion (M := M) (κ := κ) (n := n) h ne wp' zp hp sp
  refine ⟨Y,yp,C₀*4,by positivity,s,sp,one,ε,ep,es,?_⟩
  intro δ dp du z _ _ _ u up cut _ data peak
  obtain ⟨T,_,ts,lo,x⟩ := region z u up cut peak
  exact (bound δ dp du z u up (cut.mono es) T _ rfl x lo ts data).trans_eq (mul_assoc _ _ _).symm

end SpatialBarrier.Entry

end


/-! ### EntryScaledAttractor (Part18) -/


section

open Filter MeasureTheory Set Topology
open SpatialBarrier.Network SpatialBarrier.Frame
namespace SpatialBarrier.Entry

universe us ue uo
variable {S : Type us} {E : Type ue} [Fintype S] [DecidableEq S] [Fintype E]
  {N : Network S E} {q d r : S → ℝ}
variable {Ω : Type uo} {K₀ : Type*} [Fintype K₀] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {w : ℝ → Ω → K₀ → S → ℝ} {u₀ : Ω → S → ℝ}
    {R₀ : ℝ → ℝ} {Z₀ : ℝ}

/-- The residual inequality is entirely local to the primary event. Neither
inward shifts, cutoff parameters nor exterior estimates are required. -/
def ScaledPlans (N : Network S E) : Prop :=
  ∀ q, N.Balanced q →
    ∀ A : Finset S, A.Nonempty → (∀ t, touches A (N.src t) ↔ touches A (N.dst t)) →
    ∀ κ > (0:ℝ), ∀ M : S → ℝ, (∀ i, 0 < M i) →
    ∀ F : Finset (Finset A), F.Nonempty → terminalFamily (departureSupport (N.departure A)) F →
    ∀ Y : A → F → ℕ, (∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a)) →
    (∀ a (k : F), a ∈ k.val → Y a = Pi.single k 1) → (∀ a, ∃ k, 0 < Y a k) →
    ∀ p : ∀ k : F, E → k.val, (∀ k : F, N.Picks A k.val (p k)) →
    ∀ (r : ∀ k : F, k.val) (n : ℕ) (e : Fin n ≃ ↥F), 0 < n →
    ∃ m : ℕ, ∀ (β : Type us) (_ : Fintype β) (_ : Nonempty β)
      (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β),
    ∃ᶠ J : ℝ in atTop,
      ∃ (K B P : ℝ) (kp : 0 < K) (big : K < B) (pp : 0 < P)
        (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L R H Z : ℝ),
        ValidPrice G L R H Z ∧ G 0 = 0 ∧ 0 ≤ H ∧
        ScaledPlan C e p r kp big pp G I J (fun _ => (n:ℝ)⁻¹) q L R H




theorem nonemptyPatches {A : Finset S} {F : Finset (Finset A)} {Y : A → F → ℕ}
    {M : S → ℝ} {κ : ℝ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (mp : ∀ i, 0 < M i) (kp : 0 < κ) (m : ℕ) :
    ∃ (β : Type us) (_ : Fintype β) (_ : Nonempty β),
      Nonempty (PatchData N A F (fun i => M i+2) m (residentBox A M κ) β) := by
  classical
  obtain ⟨b,⟨C⟩⟩ := residentPatches c mp kp m
  by_cases h : Nonempty ↥b
  · exact ⟨↥b,inferInstance,h,⟨C⟩⟩
  have : IsEmpty ↥b := not_nonempty_iff.mp h
  have void (v) (hv : v ∈ residentBox A M κ) : False := by
    have one := (C.partition v hv).2.self_of_nhds
    simp at one
  refine ⟨ULift.{us} Unit,inferInstance,inferInstance,⟨{
    length := fun _ _ => 1
    weight := fun _ _ => 0
    ceiling := 1
    lp := fun _ _ => one_pos
    wp := fun _ _ => le_rfl
    partition := fun v hv => (void v hv).elim
    paid := fun _ _ w => (w rfl).elim
    cp := zero_le_one
    bound := fun _ _ _ v hv => (void v hv).elim
  }⟩⟩

end SpatialBarrier.Entry
end

/-! ### UniformSplit (Part18) -/


section

open Real
namespace SpatialBarrier.Network
variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {δ : ℝ}

theorem uniformSplit (N : Network S E) (A : Finset S) (r : S → ℕ)
    (support : ∀ i, i ∉ A → r i = 0) (dp : 0 < δ) (du : δ ≤ 1)  :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ L : ℝ, 0 ≤ L → ∃ k : ℝ, 0 ≤ k ∧ ∀ (u : X → S → ℝ) (s J b : ℝ) (m : (S → ℕ) → ℝ),
    (∀ x i, 0 < u x i) → (∀ x i, i ∈ A → u x i ≤ s) → 0 ≤ s → s ≤ 1 → 0 ≤ J →
    (∀ x y, ∀ i ∈ A, |√(u x i)-√(u y i)| ≤ √J) →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      (∀ x, monomial (missingPart A (u x)) y ≤ m y) ∧ m y ≤ b ∧
      ∃ x, m y ≤ monomial (missingPart A (u x)) y) →
    (k*s*J < b → ∃ a, N.linked A r a ∧ 2 ≤ ∑ i ∈ A, a i ∧ m a < δ*b) ∨
    (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → ∀ x,
      L*J*s < monomial (missingPart A (u x)) a ∧ monomial (missingPart A (u x)) a ≤ b ∧
      b ≤ H*monomial (missingPart A (u x)) a) := by
  obtain ⟨H,k,hp,kp,w⟩ := N.exactSplit (X := X) A r support dp du (le_refl (0:ℝ))
  refine ⟨H,hp,?_⟩
  intro L lp
  have hh := one_pos.trans_le hp
  refine ⟨max k (H*L),kp.trans (le_max_left _ _),?_⟩
  intro u s J b m up tube sp su jp osc mass
  have le (z) (a : z ≤ max k (H*L)) : z*s*J ≤ max k (H*L)*s*J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a sp) jp
  by_cases t : max k (H*L)*s*J < b
  · rcases w u s J b m up tube sp su jp osc mass with bad|good
    · exact .inl (fun _ => bad ((le k (le_max_left _ _)).trans_lt t))
    right
    intro a m hi i
    have z := (good a m hi i).2
    refine ⟨lt_of_mul_lt_mul_left ?_ hh.le,z⟩
    linarith only [le _ (le_max_right _ _),t,z.2]
  exact .inl (fun a => (t a).elim)

end SpatialBarrier.Network

end


/-! ### HighSegment (Part18) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] {N : Network S E}
    {A D : Finset S} {r a : S → ℕ}

def highSegment (N : Network S E) (A D : Finset S) (r x y : S → ℕ) :=
  N.linked A r x ∧ 2 ≤ ∑ i ∈ A, x i ∧
  ∃ e, projection A (N.src e) = x ∧
    ((projection A (N.dst e) = y ∧ 2 ≤ ∑ i ∈ A, y i) ∨
     ∃ i j, projection A (N.dst e) = unitCount i ∧
       ReflTransGen (N.route A D) i j ∧ j ∈ A ∧ N.linked A r (unitCount j) ∧
       ((j ∉ D ∧ y = 0) ∨ (N.fullStep A D j y ∧ 2 ≤ ∑ k ∈ A, y k)))

theorem segmentPath (D : Finset S) (p : N.linked A r a)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (high : 2 ≤ ∑ i ∈ A, r i) (last : 2 ≤ ∑ i ∈ A, a i) :
    ReflTransGen (N.highSegment A D r) r a ∨ ReflTransGen (N.highSegment A D r) r 0 := by
  let done := ReflTransGen (N.highSegment A D r) r
  have hit : touches A r := by
    by_contra z
    have zero : ∑ i ∈ A, r i = 0 := Finset.sum_eq_zero fun i m =>
      Classical.byContradiction fun b => z ⟨i,m,b⟩
    omega
  have walk (x) (t : N.linked A r x) :
      done 0 ∨ (done x ∧ 2 ≤ ∑ i ∈ A, x i) ∨
      ∃ b e i j, done b ∧ N.linked A r b ∧ 2 ≤ ∑ l ∈ A, b l ∧
        projection A (N.src e) = b ∧ projection A (N.dst e) = unitCount i ∧
        ReflTransGen (N.route A D) i j ∧ j ∈ A ∧ x = unitCount j := by
    induction t with
    | refl => exact .inr (.inl ⟨.refl,high⟩)
    | @tail x y t edge ih =>
      obtain ⟨e,s,rfl⟩ := edge
      let y := projection A (N.dst e)
      have low (h : ¬ 2 ≤ ∑ i ∈ A, y i) : ∃ i ∈ A, y = unitCount i := by
        have w : N.linked A r y := t.tail ⟨e,s,rfl⟩
        obtain ⟨i,m,b⟩ := w.hit hit cut
        exact ⟨i,m,lowUnit (fun k q => ite_eq_right q) h (Nat.pos_of_ne_zero b)⟩
      rcases ih with stop|⟨d,h⟩|⟨b,f,i,j,d,l,h,src,dst,w,mj,eq⟩
      · exact .inl stop
      · by_cases big : 2 ≤ ∑ i ∈ A, y i
        · exact .inr (.inl ⟨d.tail ⟨t,h,e,s,.inl ⟨rfl,big⟩⟩,big⟩)
        obtain ⟨i,m,eq⟩ := low big
        exact .inr (.inr ⟨x,e,i,i,d,t,h,s,eq,.refl,m,eq⟩)
      by_cases md : j ∈ D
      · by_cases big : 2 ≤ ∑ i ∈ A, y i
        · exact .inr (.inl ⟨d.tail ⟨l,h,f,src,.inr ⟨i,j,dst,w,mj,eq ▸ t,
            .inr ⟨⟨md,e,s.trans eq,rfl⟩,big⟩⟩⟩,big⟩)
        obtain ⟨k,m,eq'⟩ := low big
        have v : N.route A D j k := .inr ⟨md,e,s.trans eq,by
          change 0 < y k
          simp [eq',unitCount]⟩
        exact .inr (.inr ⟨b,f,i,k,d,l,h,src,dst,w.tail v,m,eq'⟩)
      exact .inl (d.tail ⟨l,h,f,src,.inr ⟨i,j,dst,w,mj,eq ▸ t,.inl ⟨md,rfl⟩⟩⟩)
  rcases walk a p with d|⟨d,_⟩|⟨_,_,_,j,_,_,_,_,_,_,m,eq⟩
  · exact .inr d
  · exact .inl d
  simp [eq,unitCount,Pi.single_apply,m] at last

end SpatialBarrier.Network

end


/-! ### SegmentPayment (Part18) -/


section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A D : Finset S} {r a b : S → ℕ} {V u : S → ℝ} {R h C ρ K : ℝ}

theorem highSegment.paid (path : N.highSegment A D r a b)
    (z : N.ShareBaseline A D (N.linkPrice A r u R h) V ρ C)
    (pos : 0 ≤ ρ) (ru : ρ ≤ 1) (kp : 0 ≤ K)
    (g : (S → ℕ) → ℝ) (gpos : ∀ x, 0 ≤ g x)
    (hi : ∀ e, projection A (N.dst e) = b → N.linked A r b → 2 ≤ ∑ k ∈ A, b k →
      -log R + g b ≤ charge b (N.linkPrice A r u R h) + K)
    (endp : ∀ j ∈ A, j ∉ D → N.linked A r (unitCount j) → -log R + g 0 ≤ V j + K) :
    ∃ e, projection A (N.src e) = a ∧
      -log R + ρ*g b ≤ charge (projection A (N.dst e)) V +
        ((∑ k, (projection A (N.dst e) k : ℝ))*C + K) := by
  obtain ⟨l,_,e,s,t⟩ := path
  refine ⟨e,s,?_⟩
  let P := N.linkPrice A r u R h
  rcases t with ⟨y,d⟩|⟨i,j,y,w,m,v,t⟩
  · rw [y]
    have q := (z.payment b).1
    have u' := hi e y (l.tail ⟨e,s,y⟩) d
    have gn : 0 ≤ g b := by exact gpos b
    linarith only [q,u',mul_le_of_le_one_left gn ru]
  have mj : P j = -log R := by simp [P,linkPrice,missingPart,m,linkMass,v]
  have mi : i ∈ A := by
    by_contra hn
    have t' := congrFun y i
    simp [projection,hn,unitCount] at t'
  have f : N.linked A r (unitCount i) := l.tail ⟨e,s,y⟩
  have eq : charge (unitCount i) P = -log R := by
    simp [charge,unitCount,Pi.single_apply,ite_mul,P,linkPrice,missingPart,mi,linkMass,f]
  rw [y]
  have claim (x : ℝ) (p : -log R + g b ≤ x+K)
      (hx : x = V j ∨ ∃ y, N.fullStep A D j y ∧ charge y P = x) :
      -log R + ρ*g b ≤ charge (unitCount i) V + ((∑ k, (unitCount i k : ℝ))*C+K) := by
    have q := (z.payment (unitCount i)).2 i (by simp [unitCount]) j w x hx
    change charge (unitCount i) P + ρ*(x-P j) ≤ _ at q
    rw [eq,mj] at q
    linarith only [q,mul_le_mul_of_nonneg_left p pos,mul_le_of_le_one_left kp ru]
  rcases t with ⟨off,rfl⟩|⟨step,high⟩
  · exact claim _ (endp j m off v) (.inl rfl)
  obtain ⟨md,k,src,d⟩ := step
  exact claim _ (hi k d.symm (v.tail ⟨k,src,d.symm⟩) high) (.inr ⟨b,⟨md,k,src,d⟩,rfl⟩)

end SpatialBarrier.Network

end


/-! ### TargetPayment (Part18) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S]
    {A : Finset S} {a : S → ℕ} {u : S → ℝ} {R h T t m : ℝ}

theorem targetPayment (N : Network S E) (r : S → ℕ)
    (up : ∀ i, 0 < u i) (rp : 0 < R) (rh : R ≤ h)
    (xt : ∀ i ∈ A, u i+h ≤ T) (tp : 0 ≤ T) (tu : T ≤ 1)
    (supp : ∀ i, i ∉ A → a i = 0) (high : 2 ≤ ∑ i ∈ A, a i)
    (th : T*h ≤ 3*R) (th' : T*h ≤ t)
    (mass : monomial (missingPart A u) a ≤ m) (mr : m ≤ R) :
    -log R + max 0 (log (R/(m+t))) ≤ charge a (N.linkPrice A r u R h) +
      (log 4 + log (productFactor a 1)) := by
  have p (i) : 0 < missingPart A u i := by
    unfold missingPart
    split
    · exact up i
    exact one_pos
  have b := add_pos_of_pos_of_nonneg (monomialPos p a) (mul_nonneg tp (rp.le.trans rh))
  have small := add_le_add mass th'
  have z := N.linkFloor r a up rp rh xt tp tu supp high
  have l := log_le_log b (show monomial (missingPart A u) a + T*h ≤ 4*R by
    linarith only [th,mass,mr])
  rw [log_mul (by norm_num : (4:ℝ) ≠ 0) rp.ne'] at l
  rw [log_div rp.ne' (b.trans_le small).ne', add_max]
  unfold linkPrice
  exact max_le (by linarith only [z,l]) (by
    linarith only [z,log_le_log b small,log_nonneg (by norm_num : (1:ℝ) ≤ 4)])

end SpatialBarrier.Network

end


/-! ### HighPathGain (Part18) -/


section

open Real
namespace SpatialBarrier

theorem highPathGain (N : ℕ) {A : ℝ}  :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : ℕ → ℝ) (r : ℝ) (n : ℕ), n ≤ N →
      (∀ i, 0 ≤ q i) → 0 < r → r ≤ δ → 1 ≤ q 0 → q n < δ →
      ∃ i < n, A < q i * max 0 (-log (q (i+1)+r)) := by
  induction N with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro q r n hn _ _ _ h l
    have e : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact (l.not_ge h).elim
  | succ N ih =>
    obtain ⟨d,dp,step⟩ := ih
    let t := exp (-(A/d))/2
    have tp : 0 < t := half_pos (exp_pos _)
    refine ⟨min d t,lt_min dp tp,?_⟩
    intro q r n hn qp rp small first last
    rcases le_or_gt d (q N) with big | low
    · rcases Nat.eq_or_lt_of_le hn with e | h
      · subst n
        have z : q (N+1)+r < exp (-(A/d)) := by
          have a := last.trans_le (min_le_right _ _)
          have b := small.trans (min_le_right _ _)
          unfold t at a b
          linarith
        have l := log_lt_log (add_pos_of_nonneg_of_pos (qp _) rp) z
        rw [log_exp] at l
        have b : A/d < max 0 (-log (q (N+1)+r)) :=
          lt_of_lt_of_le (by linarith) (le_max_right _ _)
        refine ⟨N,Nat.lt_succ_self _,?_⟩
        rw [div_lt_iff₀ dp,mul_comm] at b
        exact b.trans_le (mul_le_mul_of_nonneg_right big (le_max_left _ _))
      exact step q r n (Nat.le_of_lt_succ h) qp rp (small.trans (min_le_left _ _)) first
        (last.trans_le (min_le_left _ _))
    by_cases h : n ≤ N
    · exact step q r n h qp rp (small.trans (min_le_left _ _)) first (last.trans_le (min_le_left _ _))
    obtain ⟨i,hi,z⟩ := step q r N le_rfl qp rp (small.trans (min_le_left _ _)) first low
    exact ⟨i,hi.trans (lt_of_not_ge h),z⟩

end SpatialBarrier

end


/-! ### PathSurplus (Part18) -/


section

open Real
namespace SpatialBarrier

theorem pathSurplus (N : ℕ) (A : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ → ℝ) (M r R : ℝ) (n : ℕ), n ≤ N →
      (∀ i, 0 ≤ m i) → 0 < M → M ≤ R → 0 < r → r ≤ δ*M → M ≤ m 0 → m n < δ*M →
      ∃ i < n, A*M < m i * max 0 (log (R/(m (i+1)+r))) := by
  obtain ⟨δ,dp,h⟩ := highPathGain N (A := A)
  refine ⟨δ,dp,?_⟩
  intro m M r R n hn pos mp mr rp small start last
  obtain ⟨i,hi,z⟩ := h (fun j => m j/M) (r/M) n hn (fun j => div_nonneg (pos j) mp.le)
    (div_pos rp mp) ((div_le_iff₀ mp).mpr small) ((one_le_div mp).mpr start)
    ((div_lt_iff₀ mp).mpr last)
  refine ⟨i,hi,?_⟩
  have den := add_pos_of_nonneg_of_pos (pos (i+1)) rp
  rw [← add_div,← log_inv,inv_div] at z
  have a := mul_lt_mul_of_pos_right z mp
  rw [mul_right_comm (m i/M),div_mul_cancel₀ _ mp.ne'] at a
  exact a.trans_le (mul_le_mul_of_nonneg_left (max_le_max le_rfl
    (log_le_log (div_pos mp den) (div_le_div_of_nonneg_right mr den.le))) (pos i))

end SpatialBarrier

end


/-! ### RelationGain (Part18) -/


section

open Real Relation
namespace SpatialBarrier

variable {X : Type*} {r : X → X → Prop} {a b : X}

theorem relationGain (p : ReflTransGen r a b) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : X → ℝ) (M t R : ℝ), (∀ x, 0 ≤ m x) →
      0 < M → M ≤ R → 0 < t → t ≤ δ*M → M ≤ m a → m b < δ*M →
      ∃ x y, r x y ∧ B*M < m x * max 0 (log (R/(m y+t))) := by
  have seq : ∃ (n : ℕ) (v : ℕ → X), v 0 = a ∧ v n = b ∧ ∀ i < n, r (v i) (v (i+1)) := by
    induction p with
    | refl => exact ⟨0,fun _ => a,rfl,rfl,by simp⟩
    | @tail x y _ e ih =>
      obtain ⟨n,v,s,l,w⟩ := ih
      refine ⟨n+1,fun i => if i ≤ n then v i else y,by simp [s],by simp,?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · subst i
        simpa [l] using! e
      simpa [h.le,Nat.succ_le_of_lt h] using! w i h
  obtain ⟨n,v,s,l,w⟩ := seq
  obtain ⟨δ,dp,z⟩ := pathSurplus n B
  refine ⟨δ,dp,?_⟩
  intro m M t R pos mp mr tp small first last
  obtain ⟨i,d,u⟩ := z (m ∘ v) M t R n le_rfl (fun j => pos _) mp mr tp small
    (by simpa [s] using! first) (by simpa [l] using! last)
  exact ⟨_,_,w i d,u⟩

end SpatialBarrier

end


/-! ### SegmentGain (Part18) -/


section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [DecidableEq S] {N : Network S E}
    {A D : Finset S} {r a : S → ℕ}

theorem segmentGain (D : Finset S) (p : N.linked A r a)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (high : 2 ≤ ∑ i ∈ A, r i) (last : 2 ≤ ∑ i ∈ A, a i) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : (S → ℕ) → ℝ) (M t R : ℝ), (∀ x, 0 ≤ m x) →
      m 0 = 0 → 0 < M → M ≤ R → 0 < t → t ≤ δ*M → M ≤ m r → m a < δ*M →
      ∃ x y, N.highSegment A D r x y ∧ B*M < m x * max 0 (log (R/(m y+t))) := by
  rcases segmentPath D p cut high last with h|h
  · obtain ⟨δ,dp,z⟩ := relationGain h B
    exact ⟨δ,dp,fun m M t R pos _ => z m M t R pos⟩
  obtain ⟨δ,dp,z⟩ := relationGain h B
  refine ⟨δ,dp,?_⟩
  intro m M t R pos zero mp mr tp small first _
  exact z m M t R pos mp mr tp small first (zero.trans_lt (mul_pos dp mp))

end SpatialBarrier.Network

end


/-! ### SegmentRevenue (Part18) -/


section

open Real Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [DecidableEq S] {N : Network S E}
    {A D : Finset S} {r a b : S → ℕ} {V u : S → ℝ} {R h C ρ K T t : ℝ}

theorem highSegment.revenue (path : N.highSegment A D r a b)
    (z : N.ShareBaseline A D (N.linkPrice A r u R h) V ρ C)
    (up : ∀ i, 0 < u i) (rp : 0 < R) (rh : R ≤ h)
    (xt : ∀ i ∈ A, u i+h ≤ T) (tp : 0 ≤ T) (tu : T ≤ 1)
    (th : T*h ≤ 3*R) (th' : T*h ≤ t) (pt : 0 < t) (small : t ≤ R)
    (pos : 0 ≤ ρ) (ru : ρ ≤ 1) (kp : 0 ≤ K)
    (m : (S → ℕ) → ℝ) (zero : m 0 = 0)
    (mass : ∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      monomial (missingPart A u) y ≤ m y ∧ m y ≤ R)
    (kb : ∀ e, log 4 + log (productFactor (projection A (N.dst e)) 1) ≤ K)
    (endp : ∀ j ∈ A, j ∉ D → N.linked A r (unitCount j) → -log t ≤ V j + K) :
    ∃ e, projection A (N.src e) = a ∧
      -log R + ρ*max 0 (log (R/(m b+t))) ≤ charge (projection A (N.dst e)) V +
        ((∑ k, (projection A (N.dst e) k : ℝ))*C + K) := by
  refine path.paid z pos ru kp (fun y => max 0 (log (R/(m y+t)))) (fun _ => le_max_left _ _) ?_ ?_
  · intro e eq linked high
    have s (i) (h : i ∉ A) : b i = 0 := by rw [← eq]; exact ite_eq_right h
    have p := mass b linked high
    exact (N.targetPayment r up rp rh xt tp tu s high th th' p.1 p.2).trans
      (add_le_add le_rfl (eq ▸ kb e))
  intro j mj off l

  rw [zero,zero_add,max_eq_right (log_nonneg ((one_le_div pt).mpr small)),log_div rp.ne' pt.ne']
  linarith only [endp j mj off l]

end SpatialBarrier.Network

end


/-! ### SegmentProfit (Part18) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {A : Finset S} {r a : S → ℕ}

theorem segmentProfit (D : Finset S) (p : N.linked A r a)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (high : 2 ≤ ∑ i ∈ A, r i) (last : 2 ≤ ∑ i ∈ A, a i) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : (S → ℕ) → ℝ) (M t R h T ρ K C : ℝ) (u V : X → S → ℝ),
    (∀ x, 0 ≤ m x) → m 0 = 0 → 0 < M → M ≤ R → 0 < t → t ≤ δ*M → M ≤ m r → m a < δ*M →
    (∀ x, N.ShareBaseline A D (N.linkPrice A r (u x) R h) (V x) ρ C) →
    (∀ x i, 0 < u x i) → R ≤ h → (∀ x i, i ∈ A → u x i+h ≤ T) → 0 ≤ T → T ≤ 1 →
    T*h ≤ t → t ≤ R → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ K →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      (∀ x, monomial (missingPart A (u x)) y ≤ m y) ∧ m y ≤ R ∧
      ∃ x, m y ≤ monomial (missingPart A (u x)) y) →
    (∀ e, log 4 + log (productFactor (projection A (N.dst e)) 1) ≤ K) →
    (∀ x, ∀ j ∈ A, j ∉ D → N.linked A r (unitCount j) → -log t ≤ V x j + K) →
    ∃ x, ∃ e ∈ N.linkHigh A r, ∃ G : ℝ, 0 ≤ G ∧
      B*M < monomial (missingPart A (u x)) (N.src e)*G ∧
      -log R + ρ*G ≤ charge (projection A (N.dst e)) (V x) +
        ((∑ k, (projection A (N.dst e) k : ℝ))*C + K) := by
  classical
  obtain ⟨δ,dp,g⟩ := segmentGain D p cut high last B
  refine ⟨δ,dp,?_⟩
  intro m M t R h T ρ K C u V pos zero mp mr tp small first low z up rh tube nt tu
    sh tr rp ru kp mass kb endp
  obtain ⟨y,b,path,step⟩ := g m M t R pos zero mp mr tp small first low
  obtain ⟨x,mx⟩ := (mass y path.1 path.2.1).2.2
  have pr := mp.trans_le mr
  obtain ⟨e,s,v⟩ := path.revenue (z x) (up x) pr rh (tube x) nt tu
    (by linarith only [pr,sh,tr]) sh tp tr rp ru kp m zero
    (fun i j k => ⟨(mass i j k).1 x,(mass i j k).2.1⟩) kb (endp x)
  have t' : e ∈ N.linkHigh A r := by
    unfold linkHigh
    rw [Finset.mem_filter,s,← projectedDegree A (N.src e),s]
    exact ⟨Finset.mem_univ _,memLinkage.mpr path.1,path.2.1⟩
  refine ⟨x,e,t',max 0 (log (R/(m b+t))),le_max_left _ _,?_,v⟩
  rw [← projectMass A (u x) (N.src e),s]
  exact step.trans_le (mul_le_mul_of_nonneg_right mx (le_max_left _ _))

end SpatialBarrier.Network

end


/-! ### HighTarget (Part18) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {A D : Finset S} {r : S → ℕ} {u V : S → ℝ} {R h T K ρ C : ℝ}

theorem highTarget (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (z : N.ShareBaseline A D (N.linkPrice A r u R h) V ρ C)
    (up : ∀ i, 0 < u i) (rp : 0 < R) (rh : R ≤ h) (pos : 0 ≤ ρ)
    (xt : ∀ i ∈ A, u i+h ≤ T) (tp : 0 ≤ T) (tu : T ≤ 1) (th : T*h ≤ 3*R)
    (mass : ∀ a, N.linked A r a → 2 ≤ ∑ i ∈ A, a i → monomial (missingPart A u) a ≤ R)
    (kb : ∀ e, log 4 + log (productFactor (projection A (N.dst e)) 1) ≤ K)
    (e : E) (m : e ∈ N.linkHigh A r) :
    -log R ≤ charge (projection A (N.dst e)) V +
      ((∑ k, (projection A (N.dst e) k : ℝ))*C+K) := by
  classical
  have hit : touches A (N.src e) := by
    by_contra t
    have b := (Finset.mem_filter.mp m).2.2
    have zero : ∑ i ∈ A, N.src e i = 0 := Finset.sum_eq_zero fun i w =>
      Classical.byContradiction fun a => t ⟨i,w,a⟩
    omega
  obtain ⟨j,mj,p⟩ := (cut e).mp hit
  have path : N.linked A r (projection A (N.dst e)) :=
    (memLinkage.mp (Finset.mem_filter.mp m).2.1).tail ⟨e,rfl,rfl⟩
  have b := (linkPayment z up rp rh pos path xt tp tu (fun i t => ite_eq_right t)
    ⟨j,by simpa [projection,mj] using! Nat.pos_of_ne_zero p⟩ th (mass _ path)).1
  rw [add_assoc _ (log 4)] at b
  exact b.trans (add_le_add le_rfl (add_le_add le_rfl (kb e)))

end SpatialBarrier.Network

end


/-! ### LinkProfit (Part18) -/


section

open Real SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype X] [Nonempty X] [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {A : Finset S} {r a : S → ℕ}

theorem linkProfit (D : Finset S) (p : N.linked A r a)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (high : 2 ≤ ∑ i ∈ A, r i) (last : 2 ≤ ∑ i ∈ A, a i) (B γ : ℝ) (gp : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : (S → ℕ) → ℝ) (M t R h T ρ K C : ℝ) (u V : X → S → ℝ),
    (∀ x, 0 ≤ m x) → m 0 = 0 → 0 < M → M ≤ R → 0 < t → t ≤ δ*M → M ≤ m r → m a < δ*M →
    (∀ x, N.ShareBaseline A D (N.linkPrice A r (u x) R h) (V x) ρ C) →
    (∀ x i, 0 < u x i) → R ≤ h → (∀ x i, i ∈ A → u x i+h ≤ T) → 0 ≤ T → T ≤ 1 →
    T*h ≤ t → t ≤ R → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ K →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      (∀ x, monomial (missingPart A (u x)) y ≤ m y) ∧ m y ≤ R ∧
      ∃ x, m y ≤ monomial (missingPart A (u x)) y) →
    (∀ e, log 4 + log (productFactor (projection A (N.dst e)) 1) ≤ K) →
    (∀ x, ∀ j ∈ A, j ∉ D → N.linked A r (unitCount j) → -log t ≤ V x j + K) →
    ∀ H I : X → E → ℝ,
    (∀ x, ∀ e ∈ N.linkHigh A r, ∀ G : ℝ, 0 ≤ G →
      -log R + ρ*G ≤ charge (projection A (N.dst e)) (V x) +
        ((∑ k, (projection A (N.dst e) k : ℝ))*C + K) →
      γ*(monomial (missingPart A (u x)) (N.src e)*G+I x e) ≤
        N.priceChange A (u x) (V x) e + H x e) →
    B*M + γ*(uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, I x e) ≤
      (uniform X).avg (fun x => N.linkPair A r (u x) (V x)) +
      (uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, H x e) := by
  obtain ⟨δ,dp,g⟩ := segmentProfit (X := X) D p cut high last (Fintype.card X*B/γ)
  refine ⟨δ,dp,?_⟩
  intro m M t R h T ρ K C u V pos zero mp mr tp small first low z up rh tube nt tu
    sh tr rp ru kp mass kb endp H I step
  refine linkRevenue u V H I γ (B*M) ?_ (.inr ?_)
  · intro x e a
    have b := highTarget cut (z x) (up x) (mp.trans_le mr) rh rp (tube x) nt tu
      (by linarith only [sh,tr,mp,mr])
      (fun y l w => ((mass y l w).1 x).trans (mass y l w).2.1) kb e a
    simpa using! step x e a 0 le_rfl (by simpa using! b)
  obtain ⟨x,e,he,G,gn,large,pay⟩ := g m M t R h T ρ K C u V pos zero mp mr tp small first low
    z up rh tube nt tu sh tr rp ru kp mass kb endp
  refine ⟨x,e,he,le_trans ?_ (step x e he G gn pay)⟩
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  have d := mul_le_mul_of_nonneg_left large.le gp.le
  rwa [← mul_assoc,mul_div_cancel₀ _ gp.ne',mul_assoc] at d

end SpatialBarrier.Network

end


/-! ### LinkBase (Part18) -/


section

open Real SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype X] [Nonempty X] [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {A : Finset S} {r : S → ℕ}

theorem linkBase {D : Finset S}
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    {R h T ρ K C γ : ℝ} (u V : X → S → ℝ)
    (z : ∀ x, N.ShareBaseline A D (N.linkPrice A r (u x) R h) (V x) ρ C)
    (up : ∀ x i, 0 < u x i) (pr : 0 < R) (rh : R ≤ h)
    (tube : ∀ x i, i ∈ A → u x i+h ≤ T) (nt : 0 ≤ T) (tu : T ≤ 1)
    (sh : T*h ≤ 3*R) (rp : 0 ≤ ρ)
    (mass : ∀ x y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i → monomial (missingPart A (u x)) y ≤ R)
    (kb : ∀ e, log 4 + log (productFactor (projection A (N.dst e)) 1) ≤ K)
    (H I : X → E → ℝ)
    (step : ∀ x, ∀ e ∈ N.linkHigh A r, ∀ G : ℝ, 0 ≤ G →
      -log R + ρ*G ≤ charge (projection A (N.dst e)) (V x) +
        ((∑ k, (projection A (N.dst e) k : ℝ))*C + K) →
      γ*(monomial (missingPart A (u x)) (N.src e)*G+I x e) ≤
        N.priceChange A (u x) (V x) e + H x e) :
    γ*(uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, I x e) ≤
      (uniform X).avg (fun x => N.linkPair A r (u x) (V x)) +
      (uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, H x e) := by
  rw [← zero_add (γ*_)]
  refine linkRevenue u V H I γ 0 ?_ (.inl le_rfl)
  intro x e a
  have b := highTarget cut (z x) (up x) pr rh rp (tube x) nt tu sh (mass x) kb e a
  simpa using! step x e a 0 le_rfl (by simpa using! b)

end SpatialBarrier.Network

end


/-! ### ProxyDichotomy (Part18) -/


section

open Real SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype X] [Nonempty X] [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {A : Finset S} {r : S → ℕ}

theorem proxyDichotomy (D : Finset S)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (high : 2 ≤ ∑ i ∈ A, r i) (B γ : ℝ) (bp : 0 ≤ B) (gp : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (m : (S → ℕ) → ℝ) (M t R h J T ρ K C : ℝ) (u V : X → S → ℝ),
    (∀ x, 0 ≤ m x) → m 0 = 0 → 0 < M → M ≤ R → 0 < t → 0 ≤ J → t ≤ 3*J+δ*M/2 → M ≤ m r →
    (t ≤ δ*M → ∃ a, N.linked A r a ∧ 2 ≤ ∑ i ∈ A, a i ∧ m a < δ*M) →
    (∀ x, N.ShareBaseline A D (N.linkPrice A r (u x) R h) (V x) ρ C) →
    (∀ x i, 0 < u x i) → R ≤ h → (∀ x i, i ∈ A → u x i+h ≤ T) → 0 ≤ T → T ≤ 1 →
    T*h ≤ t → T*h ≤ 3*R → 0 ≤ ρ → ρ ≤ 1 → 0 ≤ K →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      (∀ x, monomial (missingPart A (u x)) y ≤ m y) ∧ m y ≤ R ∧
      ∃ x, m y ≤ monomial (missingPart A (u x)) y) →
    (∀ e, log 4 + log (productFactor (projection A (N.dst e)) 1) ≤ K) →
    (∀ x, ∀ j ∈ A, j ∉ D → N.linked A r (unitCount j) → -log t ≤ V x j + K) →
    ∀ H I : X → E → ℝ,
    (∀ x, ∀ e ∈ N.linkHigh A r, ∀ G : ℝ, 0 ≤ G →
      -log R + ρ*G ≤ charge (projection A (N.dst e)) (V x) +
        ((∑ k, (projection A (N.dst e) k : ℝ))*C + K) →
      γ*(monomial (missingPart A (u x)) (N.src e)*G+I x e) ≤
        N.priceChange A (u x) (V x) e + H x e) →
    B*M + γ*(uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, I x e) ≤
      (uniform X).avg (fun x => N.linkPair A r (u x) (V x)) +
      (uniform X).avg (fun x => ∑ e ∈ N.linkHigh A r, H x e) + (6*B/δ)*J := by
  classical
  let W := {y : N.linkage A r // 2 ≤ ∑ i ∈ A, y.val i}
  choose d dp paid using fun y : W =>
    linkProfit (X := X) D (memLinkage.mp y.val.property) cut high y.property B γ gp
  obtain ⟨l,lp,w⟩ := Frame.commonSmall d dp
  let δ := min l 1
  have pt : 0 < δ := lt_min lp one_pos
  refine ⟨δ,pt,min_le_right _ _,?_⟩
  intro m M t R h J T ρ K C u V pos zero mp mr tp jp size first bad z up rh tube nt tu
    sh tr rp ru kp mass kb endp H I step
  by_cases a : t ≤ δ*M
  · obtain ⟨y,q,k,b⟩ := bad a
    let v : W := ⟨⟨y,memLinkage.mpr q⟩,k⟩
    have bound : δ*M ≤ d v*M :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (w v).le) mp.le
    have small := a.trans ((mul_le_of_le_one_left mp.le (min_le_right l 1)).trans mr)
    exact (paid v m M t R h T ρ K C u V pos zero mp mr tp (a.trans bound)
      first (b.trans_le bound) z up rh tube nt tu sh small rp ru kp mass kb endp H I step).trans
        (le_add_of_nonneg_right (by positivity))
  have base := linkBase cut u V z up (mp.trans_le mr) rh tube nt tu tr rp
    (fun x y l k => ((mass y l k).1 x).trans (mass y l k).2.1) kb H I step
  have cost : B*M ≤ 6*B/δ*J := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pt]
    have small : δ*M ≤ 6*J := by linarith only [size,lt_of_not_ge a]
    linarith only [mul_le_mul_of_nonneg_left small bp]
  exact (add_le_add cost base).trans_eq (add_comm _ _)

end SpatialBarrier.Network

end


/-! ### RevenueScale (Part18) -/


section

namespace SpatialBarrier.Network

variable {δ ε T J M K h R t : ℝ}

theorem revenueScale (du : δ ≤ 1) (tp : 0 < T) (te : T ≤ ε)
    (small : 6*ε ≤ δ) (kp : 0 ≤ K) (jp : 0 ≤ J) (jt : J ≤ T)
    (mp : 0 < M) (mt : M ≤ T^2)
    (he : h = J+ε*M/T) (re : R = M+T*J) (eq : t = 3*((K+1)*T*J)+3*ε*M) :
    M ≤ R ∧ R ≤ h ∧ h ≤ 2*T ∧ T*h ≤ R ∧ 0 < t ∧
    3*T*h ≤ t ∧ t ≤ 3*((K+1)*T*J)+δ*M/2 ∧ (t ≤ δ*M → K*T*J < M) := by
  have ep := tp.trans_le te
  have eu : ε ≤ 1 := by linarith only [small,du]
  have id : T*h = T*J+ε*M := by rw [he,mul_add,mul_div_cancel₀ _ tp.ne']
  have a := mul_nonneg tp.le jp
  have b := mul_nonneg kp a
  have f := mul_le_of_le_one_left jp (te.trans eu)
  have g := mul_le_of_le_one_left mp.le eu
  have d : M ≤ ε*M/T := (le_div_iff₀ tp).mpr (by
    linarith only [mul_le_mul_of_nonneg_right te mp.le])
  have z : ε*M/T ≤ T := (div_le_iff₀ tp).mpr (by linarith only [mt,g])
  refine ⟨by linarith only [re,a],by linarith only [re,he,f,d],
    by linarith only [he,jt,z],by linarith only [id,re,g],
    by linarith only [eq,a,b,mul_pos ep mp],by linarith only [eq,id,b],
    by linarith only [eq,mul_le_mul_of_nonneg_right small mp.le],?_⟩
  intro test
  linarith only [test,eq,a,b,mul_pos ep mp,mul_le_of_le_one_left mp.le du]

end SpatialBarrier.Network

end


/-! ### RevenueBound (Part18) -/


section

open Real SpatialBarrier.Correction
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {A : Finset S}
    {M : S → ℝ}

noncomputable def revenueCost (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (X : F → ℝ) (T U J R C H B D K ρ P : ℝ) (i : E) :=
  N.flux (residentPart A M) i*(R*N.targetCost A D K i+
    N.sourceCost A F u M n X T U J R C H B i+ρ*(P*R))

theorem revenueBound (N : Network S E) (F : Finset (Finset A))
    (mp : ∀ i, i ∉ A → 0 < M i) {C H D K ρ P : ℝ}
    (cp : 0 ≤ C) (hp : 0 ≤ H) (dp : 0 ≤ D) (kp : 0 ≤ K) (rp : 0 ≤ ρ) (pp : 0 ≤ P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (u : S → ℝ) (X : F → ℝ) (r : S → ℕ) (T U J R B : ℝ),
      (∀ i, 0 < u i) → 0 ≤ U → 0 ≤ J → 0 ≤ R → 0 ≤ B →
      ∑ i ∈ N.linkHigh A r, N.revenueCost A F u M n X T U J R C H B D K ρ P i ≤
        L*(R+J*U*B+U*N.feeTotal A F u M n X T) := by
  let d := fun i => ∑ k, (projection A (N.src i) k : ℝ)
  let v := fun i => N.flux (residentPart A M) i *
    (N.targetCost A D K i+d i*(H+C+1)+1+ρ*P)
  have f (i) := (N.fluxPos (residentPos A mp) i).le
  have a (i) : 0 ≤ d i := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have b (i) : 0 ≤ N.targetCost A D K i := add_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) dp) kp
  have vp (i) : 0 ≤ v i := mul_nonneg (f i) (add_nonneg
    (add_nonneg (add_nonneg (b i) (mul_nonneg (a i) (by positivity))) zero_le_one) (mul_nonneg rp pp))
  refine ⟨∑ i, v i,Finset.sum_nonneg fun i _ => vp i,?_⟩
  intro n u X r T U J R B up tp jp pr bp
  let z := R+J*U*B+U*N.feeTotal A F u M n X T
  have fn : 0 ≤ N.feeTotal A F u M n X T :=
    Finset.sum_nonneg fun j _ => mul_nonneg (up _).le (rampRange _).1
  have w := mul_nonneg (mul_nonneg jp tp) bp
  have t := mul_nonneg tp fn
  have rz : R ≤ z := by unfold z; linarith only [w,t]
  have jz : J*U*B ≤ z := by unfold z; linarith only [pr,t]
  have tz : U*N.feeTotal A F u M n X T ≤ z := le_add_of_nonneg_left (add_nonneg pr w)
  refine le_trans (b := (∑ i ∈ N.linkHigh A r, v i)*z) ?_
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => vp i)) (pr.trans rz))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold revenueCost v
  rw [mul_assoc (N.flux _ i)]
  apply mul_le_mul_of_nonneg_left _ (f i)
  have cost : R*H+C*J*U*B+U*N.feeTotal A F u M n X T ≤ (H+C+1)*z := by
    linarith only [mul_le_mul_of_nonneg_left rz hp,mul_le_mul_of_nonneg_left jz cp,tz]
  unfold sourceCost
  have y := mul_le_mul_of_nonneg_left cost (a i)
  unfold d at y ⊢
  linarith only [y,mul_le_mul_of_nonneg_left rz (b i),rz,mul_le_mul_of_nonneg_left rz (mul_nonneg rp pp)]

end SpatialBarrier.Network

end


/-! ### RevenueConstants (Part18) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {L M : S → ℝ} {U : Set (S → ℝ)}

theorem revenueConstants {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (compact : IsCompact U) (p : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (n : ℕ) {ρ W : ℝ} (rp : 0 < ρ) (wp : 1 ≤ W) :
    ∃ γ P K : ℝ, 0 < γ ∧ 0 ≤ P ∧ 0 ≤ K ∧ log W ≤ K ∧
    (∀ i, γ*(1+(Fintype.card (donors A F) : ℝ)^2) ≤ N.flux (residentPart A L) i * ρ) ∧
    (∀ x ∈ U, ∀ i ∈ donors A F, (∑ k, N.faceYield A F x M n i k) ≤ P) ∧
    (∀ i, log 4 + log (productFactor (projection A (N.dst i)) 1) ≤ K) := by
  classical
  obtain ⟨H,hp,b⟩ := selectionCeiling c compact p ub mp n
  let D := 1+(Fintype.card (donors A F) : ℝ)^2
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨γ,gp,f⟩ := commonSmall (fun i => N.flux (residentPart A L) i * ρ / D)
    (fun i => div_pos (mul_pos (N.fluxPos (residentPos A lp) i) rp) dp)
  let v := fun i => log 4 + log (productFactor (projection A (N.dst i)) 1)
  let K := log W + ∑ i, |v i|
  have y : log W ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨γ,(Fintype.card F : ℝ)*H,K,gp,by positivity,(log_nonneg wp).trans y,y,
    fun i => ((lt_div_iff₀ dp).mp (f i)).le,?_,?_⟩
  · intro x m i d
    refine le_trans (b := ∑ _ : F, H) (Finset.sum_le_sum fun k _ => ?_) (by simp)
    by_cases t : N.reachesGroup A F i k
    · exact (b k i (Finset.mem_filter.mpr ⟨d,t⟩) x m).2
    rw [(yieldSupport c (p x m) (ub x m) n d k (N := N)).2 t]
    exact hp
  intro i
  exact (le_abs_self (v i)).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (v j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (log_nonneg wp)))

end SpatialBarrier.Network

end


/-! ### LinkPrices (Part18) -/


section

open Real Set Filter SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {d : ℕ}

def RevenueData (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u M : S → ℝ) (n : ℕ) (r : S → ℕ) (V : S → ℝ) (T U J R h s B ρ D K γ O : ℝ) :=
  N.ShareBaseline A (donors A F) (N.linkPrice A r u R h) V ρ D ∧
  (∀ t, s*h ≤ t → ∀ j ∈ A, j ∉ donors A F → N.linked A r (unitCount j) →
    -log t ≤ V j + K) ∧
  ∃ H : E → ℝ, (∑ i ∈ N.linkHigh A r, H i) ≤
      O*(R+J*U*B+U*N.feeTotal A F u M n (totals A F u) T) ∧
    ∀ i ∈ N.linkHigh A r, ∀ G : ℝ, 0 ≤ G →
      -log R + ρ*G ≤ charge (projection A (N.dst i)) V + N.targetCost A D K i →
      γ*(monomial (missingPart A u) (N.src i)*G + N.inlet A F u M n (totals A F u) T i) ≤
        N.priceChange A u V i + H i

theorem Balanced.linkPrices {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (cut : ∀ j, touches A (N.src j) ↔ touches A (N.dst j))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {Q : Set (S → ℝ)} (compact : IsCompact Q) (p : ∀ u ∈ Q, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ Q, ∀ i, i ∉ A → u i ≤ M i)
    (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I) :
    ∀ᶠ n : ℕ in atTop, ∃ ε ρ D K γ O W P V : ℝ,
    0 < ε ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ K ∧ 0 < γ ∧ 0 ≤ O ∧ 1 ≤ W ∧ 0 ≤ P ∧ 1 ≤ V ∧
    (∀ i, log 4 + log (productFactor (projection A (N.dst i)) 1) ≤ K) ∧
    ∀ u ∈ Q, ∀ (r : S → ℕ) (Z : F → ℝ) (R h U s J T B : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) →
      0 < R → R ≤ h → (∀ i ∈ A, u i+h ≤ U) → 0 ≤ U → U ≤ 1 → U ≤ ε →
      N.dissipation u q ≤ J → J ≤ h → U*h ≤ 3*R → 0 < s → s ≤ 1 → s*h ≤ R →
      2 ≤ ∑ j ∈ A, r j →
      (∀ a, N.linked A r a → 2 ≤ ∑ j ∈ A, a j → monomial (missingPart A u) a ≤ R) →
      (∀ k, totals A F u k ≤ Z k) → (∀ k, Z k+h ≤ 1) →
      (∀ k : F, ∃ v : S → ℝ, Z k = totals A F v k ∧
        (∀ j, 0 < v j) ∧ (∀ j, j ∉ A → L j ≤ v j) ∧ (∀ j, j ∉ A → v j ≤ M j) ∧
        (∀ j ∈ A, v j ≤ ε) ∧ N.dissipation v q ≤ h ∧ (∀ j ∈ A, |√(v j)-√(u j)| ≤ √h)) →
      4*(-log s) ≤ B → T+1+P*(log (1+V)+4*(-log s)) ≤ B → P*(log W-log s) ≤ T →
      N.RevenueData A F u M n r (N.billPrice A F u M n e I Z h s) T U J R h s B ρ D K γ O := by
  obtain ⟨η,C,H,V,ep,cp,hp,vp,src⟩ := g.physicalRevenue fam c e I (fun k => (mark k).mpr) lp mp
  filter_upwards [g.proxyEstimates fam c cut lp mp compact p ub e I (fun k => (mark k).mp)] with n f
  obtain ⟨δ,ρ,D,W,dp,rp,ru,nd,wp,z⟩ := f
  obtain ⟨γ,P,K,gp,pp,kp,kw,low,size,kb⟩ := revenueConstants c compact p ub lp mp n rp wp
  obtain ⟨O,op,bill⟩ := N.revenueBound F mp (zero_le_one.trans cp) hp nd kp rp.le pp
  refine ⟨min η δ,ρ,D,K,γ,O,W,P,V,lt_min ep dp,rp,ru,nd,kp,gp,op,wp,pp,vp,kb,?_⟩
  intro u cu r Z R h U s J T B up l pr rh tube tp tu small paid jh th sp su sh high mass xz
    sz rep big late delay
  have xp (k : F) : 0 < totals A F u k := by
    obtain ⟨i,b⟩ := (fam.1 _ k.property).1.1
    exact (up _).trans_le (memberTotal up k i b)
  obtain ⟨share,bound,ends⟩ := z u cu r Z R h U s up l pr rh tube tp tu (paid.trans jh) th
    sp su sh high mass (fun k => (xp k).le.trans (xz k)) sz (fun k => by
      obtain ⟨v,a,b,y,w,t,d,j⟩ := rep k
      exact ⟨v,a,b,y,w,fun i m => (t i m).trans (min_le_right _ _),d,j⟩)
  have ln := log_nonpos sp.le su
  have bp := (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (neg_nonneg.mpr ln)).trans big
  have pn : 0 ≤ log (1+V)+4*(-log s) :=
    add_nonneg (log_nonneg (by linarith only [vp])) (by linarith only [ln])
  have wn := sub_nonneg.mpr (ln.trans (log_nonneg wp))
  refine ⟨share,fun t a i b d w => (ends t a i b d w).trans (add_le_add le_rfl kw),
    _,bill n u (totals A F u) r T U J R B up tp ((N.entropyPositive g.1 up).trans paid) pr.le bp,?_⟩
  intro i mi
  exact src u n (totals A F u) Z r T U J s h R B up l (ub _ cu) tube
    (small.trans (min_le_left _ _)) tp paid jh (pr.trans_le rh) sp su xp xz
    (fun k j b => (memberTotal up k j b).trans (xz k)) big
    (fun j b => (add_le_add le_rfl (mul_le_mul_of_nonneg_right (size u cu j b) pn)).trans late)
    W ρ D K P γ (one_pos.trans_le wp) rp.le nd kp pp pr rh sh tu th bound
    (fun j => (mul_le_mul_of_nonneg_right (size u cu _ j.property) wn).trans delay)
    (fun j => size u cu _ j.property) mass share i mi (low i) (kb i)

end SpatialBarrier.Network

end


/-! ### NonexactLink (Part18) -/


section

open Real SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X] [Nonempty X]
    {N : Network S E} {A : Finset S} {r : S → ℕ}

theorem nonexactLink (F : Finset (Finset A))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (high : 2 ≤ ∑ i ∈ A, r i) (B γ : ℝ) (bp : 0 ≤ B) (gp : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (m : (S → ℕ) → ℝ) (M : S → ℝ) (n : ℕ) (u V : X → S → ℝ) (T : X → ℝ)
      (b J R h s ε k D K ρ O L : ℝ),
    (∀ x, 0 ≤ m x) → m 0 = 0 → 0 < b → b ≤ s^2 → b ≤ m r →
    0 < s → 3*s ≤ 1 → s ≤ ε → 6*ε ≤ δ → 0 ≤ k → 0 ≤ J → J ≤ s →
    h = J+ε*b/s → R = b+s*J →
    (k*s*J < b → ∃ a, N.linked A r a ∧ 2 ≤ ∑ i ∈ A, a i ∧ m a < δ*b) →
    (∀ x i, 0 < u x i) → (∀ x i, i ∈ A → u x i ≤ s) →
    0 ≤ ρ → ρ ≤ 1 → 0 ≤ K →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      (∀ x, monomial (missingPart A (u x)) y ≤ m y) ∧ m y ≤ b ∧
      ∃ x, m y ≤ monomial (missingPart A (u x)) y) →
    (∀ e, log 4 + log (productFactor (projection A (N.dst e)) 1) ≤ K) →
    (∀ x, N.RevenueData A F (u x) M n r (V x) (T x) (3*s) J R h s L ρ D K γ O) →
    B*b + γ*(uniform X).avg (fun x => ∑ i ∈ N.linkHigh A r,
      N.inlet A F (u x) M n (totals A F (u x)) (T x) i) ≤
      (uniform X).avg (fun x => N.linkPair A r (u x) (V x)) +
      O*(R+J*(3*s)*L+3*s*(uniform X).avg (fun x =>
        N.feeTotal A F (u x) M n (totals A F (u x)) (T x))) + (6*B/δ)*((k+1)*s*J) := by
  obtain ⟨δ,dp,du,g⟩ := proxyDichotomy (X := X) (donors A F) cut high B γ bp gp
  refine ⟨δ,dp,du,?_⟩
  intro m M n u V T b J R h s ε k D K ρ O L pos zero pb bs first sp su se small kp jp js
    he re bad up tube rp ru kn mass kb data
  let t := 3*((k+1)*s*J)+3*ε*b
  obtain ⟨br,rh,hs,sr,tp,th,ts,big⟩ :=
    revenueScale du sp se small kp jp js pb bs he re (t := t) rfl
  choose H cost step using fun x => (data x).2.2
  have sh : s*h ≤ t := by linarith only [th,mul_pos sp (pb.trans_le (br.trans rh))]
  have a := g m b t R h ((k+1)*s*J) (3*s) ρ K D u V pos zero pb br tp (by positivity) ts
    first (fun y => bad (big y)) (fun x => (data x).1) up rh
    (fun x i w => by linarith only [tube x i w,hs]) (by positivity) su
    (by linarith only [th]) (by linarith only [sr]) rp ru kn
    (fun y p d => ⟨(mass y p d).1,(mass y p d).2.1.trans br,(mass y p d).2.2⟩) kb
    (fun x => (data x).2.1 t sh) H
    (fun x => N.inlet A F (u x) M n (totals A F (u x)) (T x)) step
  refine a.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  have c := (uniform X).mono cost
  rw [FinLaw.mul,FinLaw.add,FinLaw.const,FinLaw.mul] at c
  exact c

end SpatialBarrier.Network

end


/-! ### JointPrices (Part18) -/


section

open Real Set Filter SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X] [Nonempty X]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {d : ℕ}

theorem Balanced.jointPrices {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (cut : ∀ j, touches A (N.src j) ↔ touches A (N.dst j))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {Q : Set (S → ℝ)} (compact : IsCompact Q) (p : ∀ u ∈ Q, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ Q, ∀ i, i ∉ A → u i ≤ M i)
    (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I) :
    ∀ᶠ n : ℕ in atTop, ∃ η γ O W P V : ℝ,
    0 < η ∧ 0 < γ ∧ 0 ≤ O ∧ 1 ≤ W ∧ 0 ≤ P ∧ 1 ≤ V ∧
    ∀ r : S → ℕ, 2 ≤ ∑ i ∈ A, r i → ∀ B : ℝ, 0 ≤ B →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (m : (S → ℕ) → ℝ) (u : X → S → ℝ) (T : X → ℝ) (Z : F → ℝ)
      (b J h s ε k H : ℝ),
    (∀ x, 0 ≤ m x) → m 0 = 0 → 0 < b → b ≤ s^2 → b ≤ m r →
    0 < s → 3*s ≤ 1 → 3*s ≤ η → s ≤ ε → 6*ε ≤ δ → 0 ≤ k → 0 ≤ J → J ≤ s →
    h = J+ε*b/s →
    (k*s*J < b → ∃ a, N.linked A r a ∧ 2 ≤ ∑ i ∈ A, a i ∧ m a < δ*b) →
    (∀ x, u x ∈ Q) → (∀ x i, 0 < u x i) → (∀ x i, i ∉ A → L i ≤ u x i) →
    (∀ x i, i ∈ A → u x i ≤ s) → (∀ x, N.dissipation (u x) q ≤ J) →
    (∀ x y, ∀ i ∈ A, |√(u x i)-√(u y i)| ≤ √J) →
    (∀ y, N.linked A r y → 2 ≤ ∑ i ∈ A, y i →
      (∀ x, monomial (missingPart A (u x)) y ≤ m y) ∧ m y ≤ b ∧
      ∃ x, m y ≤ monomial (missingPart A (u x)) y) →
    (∀ x j, totals A F (u x) j ≤ Z j) → (∀ j, ∃ x, Z j = totals A F (u x) j) →
    (∀ j, Z j+h ≤ 1) → 4*(-log s) ≤ H →
    (∀ x, T x+1+P*(log (1+V)+4*(-log s)) ≤ H) →
    (∀ x, P*(log W-log s) ≤ T x) →
    B*b + γ*(uniform X).avg (fun x => ∑ i ∈ N.linkHigh A r,
      N.inlet A F (u x) M n (totals A F (u x)) (T x) i) ≤
      (uniform X).avg (fun x => N.linkPair A r (u x) (N.billPrice A F (u x) M n e I Z h s)) +
      3*O*s*(uniform X).avg (fun x => N.feeTotal A F (u x) M n (totals A F (u x)) (T x)) +
      (O*(1+3*H)+6*(B+O)/δ*(k+1))*s*J := by
  filter_upwards [g.linkPrices fam c cut lp mp compact p ub e I mark] with n f
  obtain ⟨η,ρ,D,K,γ,O,W,P,V,ep,rp,ru,nd,kp,gp,op,wp,pp,vp,kb,z⟩ := f
  refine ⟨η,γ,O,W,P,V,ep,gp,op,wp,pp,vp,?_⟩
  intro r high B bp
  obtain ⟨δ,dp,du,profit⟩ := nonexactLink (X := X) F cut high (B+O) γ (add_nonneg bp op) gp
  refine ⟨δ,dp,du,?_⟩
  intro m u T Z b J h s ε k H pos zero pb bs first sp su se te small kn jp js he bad
    loc up lo tube paid osc mass xz rep sz big late delay
  obtain ⟨br,rh,hs,sh,_⟩ := revenueScale du sp te small kn jp js pb bs he
    (R := b+s*J) rfl (t := 3*((k+1)*s*J)+3*ε*b) rfl
  have jh : J ≤ h := by
    have pe := sp.trans_le te
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have data (x : X) := z (u x) (loc x) r Z (b+s*J) h (3*s) s J (T x) H (up x) (lo x)
    (pb.trans_le br) rh (fun i a => by linarith only [tube x i a,hs]) (by positivity) su se
    (paid x) jh (by linarith only [sh]) sp (by linarith only [sp,su]) sh high
    (fun y l w => ((mass y l w).1 x).trans ((mass y l w).2.1.trans br)) (xz x) sz
    (fun j => by
      obtain ⟨v,vj⟩ := rep j
      exact ⟨u v,vj,up v,lo v,ub _ (loc v),fun i a => (tube v i a).trans
        (by linarith only [sp,se]),(paid v).trans jh,
        fun i a => (osc v x i a).trans (Real.sqrt_le_sqrt jh)⟩)
    big (late x) (delay x)
  have g' := profit m M n u (fun x => N.billPrice A F (u x) M n e I Z h s) T b J
    (b+s*J) h s ε k D K ρ O H pos zero pb bs first sp su te small kn jp js he rfl bad up
    tube rp.le ru kp mass kb data
  linarith only [g']

end SpatialBarrier.Network

end


/-! ### PhysicalDichotomy (Part18) -/


section

open Real Set Filter SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X] [Nonempty X]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {d : ℕ}

set_option maxHeartbeats 600000 in
theorem Balanced.physicalDichotomy {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (cut : ∀ j, touches A (N.src j) ↔ touches A (N.dst j))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {Q : Set (S → ℝ)} (compact : IsCompact Q) (p : ∀ u ∈ Q, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ Q, ∀ i, i ∉ A → u i ≤ M i)
    (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I) :
    ∀ᶠ n : ℕ in atTop, ∃ η γ O W P V : ℝ,
    0 < η ∧ 0 < γ ∧ 0 ≤ O ∧ 1 ≤ W ∧ 0 ≤ P ∧ 1 ≤ V ∧
    ∀ r : S → ℕ, (∀ i, i ∉ A → r i = 0) → 2 ≤ ∑ i ∈ A, r i → ∀ B : ℝ, 0 ≤ B →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ D : ℝ, 0 ≤ D → ∃ k : ℝ, 0 ≤ k ∧
    ∀ (u : X → S → ℝ) (T : X → ℝ) (Z : F → ℝ) (J s ε H : ℝ),
    0 < s → 3*s ≤ 1 → 3*s ≤ η → s ≤ ε → 6*ε ≤ δ → 0 ≤ J → J ≤ s →
    (∀ x, u x ∈ Q) → (∀ x i, 0 < u x i) → (∀ x i, i ∉ A → L i ≤ u x i) →
    (∀ x i, i ∈ A → u x i ≤ s) → (∀ x, N.dissipation (u x) q ≤ J) →
    (∀ x y, ∀ i ∈ A, |√(u x i)-√(u y i)| ≤ √J) →
    (∀ x j, totals A F (u x) j ≤ Z j) → (∀ j, ∃ x, Z j = totals A F (u x) j) →
    (∀ j, Z j+(J+ε*s) ≤ 1) → 4*(-log s) ≤ H →
    (∀ x, T x+1+P*(log (1+V)+4*(-log s)) ≤ H) →
    (∀ x, P*(log W-log s) ≤ T x) →
    ∃ b : ℝ, 0 < b ∧ b ≤ s^2 ∧
      (∀ e ∈ N.linkHigh A r, ∀ x, monomial (missingPart A (u x)) (N.src e) ≤ b) ∧
      ((∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → ∀ x,
        D*J*s < monomial (missingPart A (u x)) a ∧ monomial (missingPart A (u x)) a ≤ b ∧
        b ≤ H₀*monomial (missingPart A (u x)) a) ∨
    B*b + γ*(uniform X).avg (fun x => ∑ i ∈ N.linkHigh A r,
      N.inlet A F (u x) M n (totals A F (u x)) (T x) i) ≤
      (uniform X).avg (fun x => N.linkPair A r (u x) (N.billPrice A F (u x) M n e I Z (J+ε*b/s) s)) +
      3*O*s*(uniform X).avg (fun x => N.feeTotal A F (u x) M n (totals A F (u x)) (T x)) +
      (O*(1+3*H)+6*(B+O)/δ*(k+1))*s*J) := by
  classical
  filter_upwards [g.jointPrices (X := X) fam c cut lp mp compact p ub e I mark] with n z
  obtain ⟨η,γ,O,W,P,V,ep,gp,op,wp,pp,vp,cost⟩ := z
  refine ⟨η,γ,O,W,P,V,ep,gp,op,wp,pp,vp,?_⟩
  intro r support high B bp
  choose! δ dp du pay using fun y h => cost y h B bp
  let roots := (N.linkage A r).filter fun y => 2 ≤ ∑ i ∈ A, y i
  obtain ⟨w,mem,least⟩ := Finset.exists_min_image roots δ
    ⟨r,Finset.mem_filter.mpr ⟨memLinkage.mpr .refl,high⟩⟩
  have wh := (Finset.mem_filter.mp mem).2
  refine ⟨δ w,dp w wh,du w wh,?_⟩
  obtain ⟨H₀,hp,a⟩ := N.uniformSplit (X := X) A r support (dp w wh) (du w wh)
  refine ⟨H₀,hp,?_⟩
  intro D dn
  obtain ⟨k,kn,split⟩ := a D dn
  refine ⟨k,kn,?_⟩
  intro u T Z J s ε H sp su se te small jp js loc up lo tube paid osc xz rep sz big late delay
  have one : s ≤ 1 := by linarith only [sp,su]
  obtain ⟨m,y,mn,mz,ly,hy,eq,ar,mp',ms,mass,arrows⟩ := g.linkPeak high u up sp one tube
  refine ⟨m y,mp',ms,arrows,?_⟩
  have same (a) : N.linked A y a ↔ N.linked A r a := by rw [← memLinkage,eq,memLinkage]
  rcases split u s J (m y) m up tube sp.le one jp osc
    (fun a h => mass a ((same a).mpr h)) with bad|good
  · right
    have le := least y (Finset.mem_filter.mpr ⟨ly,hy⟩)
    have hh : ε*m y/s ≤ ε*s := by
      rw [div_le_iff₀ sp,mul_assoc,← sq]
      exact mul_le_mul_of_nonneg_left ms (sp.trans_le te).le
    have t := pay y hy m u T Z (m y) J (J+ε*m y/s) s ε k H mn mz mp' ms le_rfl sp su se te
      (small.trans le) kn jp js rfl (fun h => by
        obtain ⟨a,la,ha,ma⟩ := bad h
        exact ⟨a,(same a).mpr la,ha,ma.trans_le (mul_le_mul_of_nonneg_right le mp'.le)⟩)
      loc up lo tube paid osc mass xz rep
      (fun j => by linarith only [sz j,hh]) big late delay
    simp only [linkPair,ar] at t ⊢
    refine t.trans ?_
    have z := div_le_div_of_nonneg_left (by positivity : 0 ≤ 6*(B+O)) (dp w wh) le
    have kl : 0 ≤ k+1 := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right z kl)) sp.le) jp)
  exact .inl good

end SpatialBarrier.Network

end


/-! ### PeakFloor (Part18) -/


section

open Real Set
namespace SpatialBarrier.Network

variable {S E X : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X] [Nonempty X]
    {N : Network S E} {A : Finset S} {q L M : S → ℝ}

theorem Balanced.peakFloor (g : N.Balanced q)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (r : S → ℕ) (high : 2 ≤ ∑ i ∈ A, r i) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ D : ℝ, 0 ≤ D → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (u : X → S → ℝ) (J s : ℝ), 0 < s → s ≤ 1 → 0 ≤ J →
    (∀ x i, 0 < u x i) → (∀ x i, i ∉ A → L i ≤ u x i) →
    (∀ x i, i ∉ A → u x i ≤ M i) → (∀ x i, i ∈ A → u x i ≤ s) →
    (∀ x, N.dissipation (u x) q ≤ J) →
    (∀ x y, ∀ i ∈ A, |√(u x i)-√(u y i)| ≤ √J) →
    (∀ i ∈ A, unitCount i ∈ N.linkage A r → ∀ x, u x i ≤ K*J) ∨
    ∃ b : ℝ, 0 < b ∧ b ≤ s^2 ∧
      (∀ e ∈ N.linkHigh A r, ∀ x, monomial (missingPart A (u x)) (N.src e) ≤ b) ∧
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → ∀ x,
        D*J*s < monomial (missingPart A (u x)) a ∧ monomial (missingPart A (u x)) a ≤ b ∧
        b ≤ H*monomial (missingPart A (u x)) a) := by
  classical
  obtain ⟨C,cp,p⟩ := g.sampleLink lp mp r high
  have cn := zero_le_one.trans cp
  refine ⟨2*C*C+C,by nlinarith,?_⟩
  intro D dp
  let B := C*(D+2)
  refine ⟨C*(B+1),by unfold B; positivity,?_⟩
  intro u J s sp su jp up lo ub tube paid osc
  let i := Classical.arbitrary X
  let R := monomial (missingPart A (u i)) r
  have link (a) (m : a ∈ N.linkage A r) (x : X) :
      TwoWay C J R (monomial (missingPart A (u x)) a) :=
    p _ _ J (up i) (up x) (lo x) (ub x) (fun j t => (tube i j t).trans su)
      (fun j t => (tube x j t).trans su) (paid x) (osc i x) _ (memLinkage.mp m)
  by_cases z : R ≤ B*J
  · left
    intro j b t x
    have h := (link _ t x).2
    rw [missingUnit _ b] at h
    exact h.trans (by rw [mul_assoc,add_mul,one_mul]; gcongr)
  right
  obtain ⟨m,y,_,_,ly,hy,eq,_,mp',ms,mass,arrows⟩ := g.linkPeak high u up sp su tube
  refine ⟨m y,mp',ms,arrows,?_⟩
  obtain ⟨x,hx⟩ := (mass y .refl hy).2.2
  have z' := hx.trans (link y ly x).2
  intro a la ha t
  have b := (link a la t).1
  have small : (D+2)*J < monomial (missingPart A (u t)) a + J := by
    apply lt_of_mul_lt_mul_left _ cn
    rw [← mul_assoc]
    exact (lt_of_not_ge z).trans_le b
  have w := (mass a (memLinkage.mp (by rwa [eq])) ha)
  refine ⟨?_,(w.1 t).trans w.2.1,?_⟩
  · linarith only [small,jp,mul_le_mul_of_nonneg_left su (mul_nonneg dp jp)]
  have j : J ≤ monomial (missingPart A (u t)) a := by linarith [mul_nonneg dp jp]
  apply z'.trans
  rw [show 2*C*C+C = C*(2*C+1) by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cn
  linarith only [j,b,mul_le_mul_of_nonneg_left j cn]

end SpatialBarrier.Network

end


/-! ### PhysicalWindow (Part18) -/


section

open Real Set Filter Topology
namespace SpatialBarrier.Network.Selection

variable {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {A : Finset S} {n : ℕ} {u : Fin n → S → ℝ}
    {q L M : S → ℝ} {T W Z J : ℝ}

theorem Primary.sigmaBounds (p : Primary N A q L M u W Z T J)
    (wp : 1 ≤ W) (zp : 1 ≤ Z) (up : ∀ i j, 0 < u i j) (j : 4*Z*W*J ≤ T) (i : Fin n) :
    T ≤ 4*Z*W*missing A (u i) ∧ missing A (u i) ≤ (A.card+1:ℝ)*T := by
  obtain ⟨k,l,b,t⟩ := p.full
  have r := pow_le_pow_left₀ (abs_nonneg _) (p.dist k i l) 2
  rw [sq_abs,sq_sqrt p.jp] at r
  have a : u k l ≤ 2*(u i l+J) := by
    nlinarith only [r,sq_sqrt (up k l).le,sq_sqrt (up i l).le,sq_nonneg (√(u k l)-2*√(u i l))]
  have v : u i l ≤ missing A (u i) :=
    Finset.single_le_sum (f := u i) (fun j _ => (up i j).le) b
  have w := zero_le_one.trans wp
  have z := zero_le_one.trans zp
  constructor
  · linarith only [t,j,mul_le_mul_of_nonneg_left a (mul_nonneg z w),
      mul_le_mul_of_nonneg_left v (mul_nonneg z w)]
  refine (Finset.sum_le_sum (s := A) fun l m => p.localBound wp up i l m).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [p.tp]

omit [Fintype S] in
theorem windowLog {P V V' H : ℝ} (pp : 0 ≤ P) (hp : 1 ≤ H) (big : 4*P ≤ H)
    (W Z D : ℝ) (wp : 1 ≤ W) (zp : 1 ≤ Z) (A : Finset S) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ -log t ∧ 4*(-log t) ≤ (2*H+2+5*P)*(-log t) ∧
    ∀ x : S → ℝ, t ≤ 4*Z*W*missing A x → missing A x ≤ (A.card+1:ℝ)*t →
      D ≤ feeLevel A H x ∧ P*(log V-log t) ≤ feeLevel A H x ∧
      feeLevel A H x+1+P*(log (1+V')+4*(-log t)) ≤ (2*H+2+5*P)*(-log t) := by
  have l (x : ℝ) := logDominates (fun _ => x) continuousAt_const
  filter_upwards [self_mem_nhdsWithin,l 1,l (2*D),l (2*log (A.card+1:ℝ)),l (log V),
    l (log (1+V')),l (log (4*Z*W))] with t t0 a b c d e f
  have tp : 0 < t := t0
  have h := one_pos.trans_le hp
  refine ⟨a,by nlinarith,?_⟩
  intro x low high
  have w := one_pos.trans_le wp
  have z := one_pos.trans_le zp
  have u : 0 < 4*Z*W := by positivity
  have xp := pos_of_mul_pos_right (tp.trans_le low) u.le
  have g := log_le_log tp low
  have y := log_le_log xp high
  rw [log_mul u.ne' xp.ne'] at g
  rw [log_mul (by positivity) tp.ne'] at y
  have l₀ : -log t/2 ≤ -log (missing A x) := by linarith
  have l₁ : -log (missing A x) ≤ 2*(-log t) := by linarith
  unfold feeLevel
  refine ⟨?_,?_,?_⟩
  · exact (show D ≤ -log (missing A x) by linarith).trans
      (le_mul_of_one_le_left (by linarith) hp)
  · linarith only [mul_le_mul_of_nonneg_left d pp,mul_le_mul_of_nonneg_right big
      (show 0 ≤ -log t by linarith),mul_le_mul_of_nonneg_left l₀ h.le]
  · linarith only [a,mul_le_mul_of_nonneg_left l₁ h.le,mul_le_mul_of_nonneg_left e pp]

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighActiveDraw (Part18) -/


section

open Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {m n : ℕ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)}

theorem Balanced.activeDraw (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (t T J : ℝ),
    N.LinkDraw e o p r U q L M n u P t T J → 0 ≤ T → T ≤ ε → 0 ≤ J →
    (∀ i, C*T ≤ P.K i*t) → ∀ i, P.K i*P.x (P.slot i)*t ≤ P.b i → P.b i ≤ C*J := by
  classical
  let X := Σ k : F, ↥k.val × {i : S // i ∈ donors A F ∧ N.reachesGroup A F i k}
  choose a B ep bp f using fun v : X => h.memberSmall lp mp fam v.1 v.2.2.property.1
    v.2.1 v.2.2.property.2
  obtain ⟨ε,w,z⟩ := Frame.commonSmall a ep
  let C := ∑ v, B v
  have cp : 0 ≤ C := Finset.sum_nonneg fun v _ => bp v
  refine ⟨ε,2*C,w,by positivity,?_⟩
  intro u P t T J d tp sm jp cap i on
  obtain ⟨j,b,l⟩ := d.base fam pick (P.slot i)
  let v : X := ⟨e (P.slot i),⟨j,b⟩,⟨o i,d.row i⟩⟩
  have bound : B v ≤ C := Finset.single_le_sum (fun x _ => bp x) (Finset.mem_univ v)
  have q' : u (P.slot i) (o i) ≤ B v *
      (T*(u (P.slot i) j.val/1) + N.dissipation (u (P.slot i)) q) :=
    f v _ T 1 (d.pos _) (d.lower _) (fun k _ => d.upper _ k) (d.tube _)
      (sm.trans (z v).le) one_pos le_rfl
  rw [div_one] at q'
  have a' : P.b i ≤ C*(T*P.x (P.slot i)+J) := by
    rw [d.amount]
    exact q'.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left l tp) (d.paid _)) (bp v)).trans
      (mul_le_mul_of_nonneg_right bound (add_nonneg (mul_nonneg tp (P.pos _).le) jp)))
  linarith only [a',on,mul_le_mul_of_nonneg_right (cap i) (P.pos (P.slot i)).le]

end SpatialBarrier.Network

end


/-! ### TraceHighStepBand (Part18) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype ι]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {m n : ℕ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {Y : A → F → ℕ}

theorem Balanced.stepBand (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (I : Finset (Fin m)) (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {X : ℝ} (xp : 0 ≤ X) :
    ∃ ε C B : ℝ, 0 < ε ∧ 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (t T J R a : ℝ),
      N.LinkDraw e o p r U q L M n u P t T J → 0 ≤ T → T ≤ ε → 0 ≤ J →
      t ≤ 1 → 1 ≤ -log t → (∀ i, 0 < P.K i) → (∀ i, C*T ≤ P.K i*t) →
      0 ≤ R → (∀ i, P.K i ≤ R*P.P i) → 0 < a → a ≤ 1 →
      (∀ i, a*P.P i ≤ P.B i-P.K i) →
      Selection.StepBand P I t X R C J (X+3-log a) B := by
  obtain ⟨ε,H,ep,hp,w⟩ := h.activeDraw (ι := ι) (U := U) (n := n) (r := r) (o := o)
    fam pick lp mp
  obtain ⟨δ,K,dp,kp,v⟩ := h.markedDraw (ι := ι) (n := n) (r := r) (o := o)
    fam pick lp mp compact pos
  obtain ⟨B,bp,f⟩ := drawMass (e := e) (o := o) (p := p) (r := r) (q := q) (L := L)
    c compact pos ub mp n
  let C := H + (m+B)*K
  have a' : H ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨min ε δ,C,B,lt_min ep dp,hp.trans a',bp,?_⟩
  intro u P t T J R a d tp sm jp tu late low high rp amp ap one size
  have bound := f u P t T J d
  have z := v u P t T J d (sm.trans (min_le_right _ _)) jp
  have cr := drawCredit (ν := doubleLaw) (t := t) P I (mul_nonneg kp jp) bound
    (fun i b => z i (mark i b))
  have h' := log_nonpos ap.le one
  refine ⟨d.scale,tu,late,d.short,low,rp,amp,hp.trans a',jp,?_,⟨cr.1,?_⟩,bound,
    by linarith only [xp,h'],a*t,mul_pos ap d.scale,(mul_le_of_le_one_left d.scale.le one).trans tu,?_,?_⟩
  · intro i on
    exact (w u P t T J d tp (sm.trans (min_le_left _ _)) jp
      (fun x => (mul_le_mul_of_nonneg_right a' tp).trans (high x)) i on).trans
      (mul_le_mul_of_nonneg_right a' jp)
  · refine cr.2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) jp
  · intro i
    rw [le_div_iff₀ (P.pp i),mul_right_comm]
    exact mul_le_mul_of_nonneg_right (size i) d.scale.le
  rw [log_mul ap.ne' d.scale.ne']
  linarith only [mul_le_mul_of_nonneg_left late (show 0 ≤ X+2-log a by linarith only [xp,h'])]

end SpatialBarrier.Network

end

/-! ### TraceHighPhysicalBand (Part19) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {m n : ℕ} [NeZero m]
    {e : Fin m ≃ ↥F} {p : ∀ i : F, E → ↥i.val} {r : ∀ i : F, ↥i.val}
    {U : Set (S → ℝ)} {Y : A → F → ℕ}

def PatchData.PhysicalBand (d : PatchData N A F M n U β) (q L : S → ℝ)
    (e : Fin m ≃ ↥F) (p : ∀ i : F, E → ↥i.val) (r : ∀ i : F, ↥i.val)
    (χ : (S → ℝ) → ℝ) (I : Finset (Fin m)) (X R : ℝ) :=
    ∃ ε C W K₀ : ℝ, 0 < ε ∧ 0 ≤ C ∧ 0 ≤ W ∧ 0 < K₀ ∧
    ∀ (K B P : ℝ) (kp : 0 < K) (big : K < B) (pp : 0 < P), K₀ ≤ K →
    let D := d.selection e p r kp big pp χ
    ∀ (reg : D.Regular U) (u : Fin m → S → ℝ) (T J : ℝ)
      (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
      (∀ i j, j ∉ A → L j ≤ u i j) → (∀ i, u i ≤ M) →
      (∀ i j, j ∈ A → u i j ≤ T) → (∀ i, N.dissipation (u i) q ≤ J) →
      0 ≤ T → T ≤ ε → 0 ≤ J →
      ∀ l : ∀ j, ↥(e j).val,
        (D.raw l u).total ≤ 1 → 1 ≤ -log (D.raw l u).total → T ≤ R*(D.raw l u).total →
        ∀ i, Selection.StepBand ((D.raw l u).atPoint D.T (reg.positive l hu up) i)
          I (D.raw l u).total X (K/P) C J (X+3-log (min 1 ((B-K)/P))) W

theorem PatchData.physicalBand (d : PatchData N A F M n U β) (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pick : ∀ i, N.Picks A i.val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (ub : ∀ v ∈ U, ∀ i, i ∉ A → v i ≤ M i)
    (I : Finset (Fin m)) (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {X R : ℝ} (xp : 0 ≤ X) (rp : 0 ≤ R) (χ : (S → ℝ) → ℝ) :
    d.PhysicalBand q L e p r χ I X R := by
  let o := fun i : PatchColumns N A F e => i.2.val
  obtain ⟨ε,C,W,ep,cp,wp,g⟩ := h.stepBand (e := e) (o := o) (n := n)
    (p := fun i => p (e i)) (r := fun i => r (e i)) fam c (fun i => pick (e i)) lp mp
    compact pos ub I mark xp
  obtain ⟨K₀,k₀,b⟩ := d.tune (mul_nonneg cp rp)
  refine ⟨ε,C,W,K₀,ep,cp,wp,k₀,?_⟩
  intro K B P kp big pp kle D reg u T J hu up lo hi tube paid tp sm jp l tu late primary i
  obtain ⟨A',_,bounds⟩ := b K B P kle big pp
  have sample := D.sampleData reg l u hu up i (3/2) (by norm_num [scaleWindow])
    o (fun j => j.1) (fun _ => rfl) (fun _ => rfl) (fun j => j.2.property) lo hi tube paid
    (R := C*R) (A' := A') (fun a j => (bounds (a j.1) j.2.val).1)
    (fun a j => (bounds (a j.1) j.2.val).2.1) (fun a j => (bounds (a j.1) j.2.val).2.2)
  have draw := sample.data i
  refine g _ _ _ _ _ _ _ draw tp sm jp tu late (d.kpos e kp big pp i) ?_
    (div_nonneg kp.le pp.le) ?_ (lt_min one_pos (div_pos (sub_pos.mpr big) pp))
    (min_le_left _ _) ?_
  · intro j
    refine (mul_le_mul_of_nonneg_left primary cp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sample.tuning i j) draw.scale.le
  · intro j
    change K*d.length (i j.1) j.2.val ≤ K/P*(P*d.length (i j.1) j.2.val)
    rw [← mul_assoc,div_mul_cancel₀ _ pp.ne']
  intro j
  change min 1 ((B-K)/P)*(P*d.length (i j.1) j.2.val) ≤ B*d.length (i j.1) j.2.val-K*d.length (i j.1) j.2.val
  rw [← mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ pp).mp (min_le_right _ _)) (d.lp _ _).le

end SpatialBarrier.Network

end


/-! ### TraceHighPrepared (Part19) -/


section

open Real Set Equiv SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {m n : ℕ}
    {e : Fin m ≃ ↥F} {p : ∀ i : F, E → ↥i.val} {r : ∀ i : F, ↥i.val}
    {U : Set (S → ℝ)} {Y : A → F → ℕ}

structure Selection.Prepared (D : Selection N A F e (fun _ : Fin m → β => PatchColumns N A F e))
    (reg : D.Regular U) (u : Fin m → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (q L : S → ℝ) (I : Finset (Fin m)) (T J R H A' X P C E' B : ℝ) : Prop where
  lower : ∀ l, T ≤ H*(D.raw l u).total
  upper : ∀ l, (D.raw l u).total ≤ H*T
  size : ∀ l i, 2*(D.raw l u).x i ≤ T
  pos : ∀ l, 0 < (D.raw l u).total
  small : ∀ l, (D.raw l u).total ≤ 1
  late : ∀ l, 1 ≤ -log (D.raw l u).total
  band : ∀ l a x, x ∈ scaleWindow →
    N.InBand e (fun i : PatchColumns N A F e => i.2.val)
      (fun i => D.pick (e i)) (fun i => D.root (e i)) U q L D.cap D.level u
      (D.sample u a x reg hu up l) T J R H A' (fun i => i.1)
  step : ∀ l i, Selection.StepBand ((D.raw l u).atPoint D.T (reg.positive l hu up) i)
    I (D.raw l u).total X P C J E' B

theorem Selection.Prepared.reduce {D : Selection N A F e (fun _ : Fin m → β => PatchColumns N A F e)}
    {reg : D.Regular U} {u : Fin m → S → ℝ} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}
    {I : Finset (Fin m)} {T J R H A' X P C E' B R₀ : ℝ}
    (z : D.Prepared reg u hu up q L I T J R H A' X P C E' B) (rp : R₀ ≤ R) (hp : 0 ≤ H) :
    D.Prepared reg u hu up q L I T J R₀ H A' X P C E' B :=
  { z with band := fun l a x hx => (z.band l a x hx).weaken rp hp }

end SpatialBarrier.Network

end


/-! ### TraceHighResample (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    (u : Fin n → S → ℝ) {U : Set (S → ℝ)} (d : D.Regular U) (hu : ∀ i, u i ∈ U)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)

theorem resampleSigned (k : Fin n) (v : S → ℝ) (R B C : (∀ i, ↥(e i).val) → ℝ)
    (η : ℝ) (h : ∀ l : ∀ i, ↥(e i).val,
      (D.shares u d hu k).avg (fun j => R (Function.update l k j)) ≤
      (D.shares u d hu k).avg (fun j => D.memberSlope u k l G I δ j *
        (v j.val.val/(D.shares u d hu k).w j)+B (Function.update l k j)) +
        (η*D.exchange u 0 k l G I δ+C l)) :
    (independent (D.shares u d hu)).avg R ≤
      (independent (D.shares u d hu)).avg (fun l => D.slopeAt u G I 0 δ k l *
        (v (l k).val.val/D.prob k (u k) (l k))+B l) +
      (η*(independent (D.shares u d hu)).avg (fun l => D.exchange u 0 k l G I δ)+
        (independent (D.shares u d hu)).avg C) := by
  let p := independent (D.shares u d hu)
  let f := fun l : ∀ i, ↥(e i).val => D.slopeAt u G I 0 δ k l *
    (v (l k).val.val/D.prob k (u k) (l k))+B l
  have a (l : ∀ i, ↥(e i).val) :
      (D.shares u d hu k).avg (fun j => R (Function.update l k j)) ≤
      (D.shares u d hu k).avg (fun j => f (Function.update l k j)) +
        (η*D.exchange u 0 k l G I δ+C l) := by
    apply (h l).trans
    refine add_le_add ((D.shares u d hu k).mono fun j => ?_) le_rfl
    simp only [f,slopeAt,Function.update_self]
    rw [D.responseFixed u 0 k (Function.update l k j) G I l
      (fun i b => Function.update_of_ne b _ _)]
    exact le_rfl
  have t := p.mono a
  unfold p at t
  rw [resample,FinLaw.add,resample,FinLaw.add _ _ C,FinLaw.mul] at t
  exact t

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighFee (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

theorem feeBound {v w H X Y η K B a b c d J : ℝ}
    (hp : 0 ≤ H) (xp : 0 ≤ X) (xy : X ≤ Y) (ep : 0 < η)
    (dp : 0 ≤ d) (dj : d ≤ J)
    (h : v ≤ w + (η*c + signedFee K B H X η*d)+a*b*J) :
    v ≤ w + (η*c+(signedFee K B H Y η+a*b)*J) := by
  have yp := xp.trans xy
  have f : signedFee K B H X η ≤ signedFee K B H Y η := by
    unfold signedFee
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [mul_pow (K*_ : ℝ),mul_pow K,sq_sqrt (by positivity : 0 ≤ 2*(4*X+1600)*H),
      sq_sqrt (by positivity : 0 ≤ 2*(4*Y+1600)*H)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith only [xy]) hp) (sq_nonneg _)) (sq_nonneg _)
  have p : 0 ≤ signedFee K B H Y η := by unfold signedFee; positivity
  linarith only [h,mul_le_mul f dj dp p]


variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    (u : Fin n → S → ℝ) (k : Fin n) (l : ∀ j, ↥(e j).val)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))

theorem averageSigned {U : Set (S → ℝ)} (d : D.Regular U) (hu : ∀ i, u i ∈ U)
    (δ η K J : ℝ) (v : S → ℝ) (R B : (∀ i, ↥(e i).val) → ℝ)
    (h : ∀ l : ∀ i, ↥(e i).val,
      (D.shares u d hu k).avg (fun j => R (Function.update l k j)) ≤
      (D.shares u d hu k).avg (fun j => D.memberSlope u k l G I δ j *
        (v j.val.val/(D.shares u d hu k).w j)+B (Function.update l k j)) +
        (η*D.exchange u 0 k l G I δ+K*J)) :
    (independent (D.shares u d hu)).avg R ≤
      (independent (D.shares u d hu)).avg (fun l => D.slopeAt u G I 0 δ k l *
        (v (l k).val.val/D.prob k (u k) (l k))+B l) +
      (η*(independent (D.shares u d hu)).avg (fun l => D.exchange u 0 k l G I δ)+K*J) := by
  have z := D.resampleSigned u d hu G I δ k v R B (fun _ => K*J) η h
  rwa [FinLaw.const] at z

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighSmallField (Part19) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

noncomputable def highDrift (N : Network S E) (A : Finset S) (r : S → ℕ)
    (u : S → ℝ) (i : S) :=
  ∑ e ∈ N.linkHigh A r, N.flux u e * ((N.dst e i : ℝ) - N.src e i)

noncomputable def highDonor (N : Network S E) (A : Finset S) (r : S → ℕ)
    (F : Finset (Finset A)) (u M : S → ℝ) (n : ℕ) (k : F) :=
  ∑ i : N.capableRow A F k, N.faceYield A F u M n i.val k * N.highDrift A r u i.val

theorem highField
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i) (r : S → ℕ) (n : ℕ) (k : F) :
    (∑ j : k.val, N.highDrift A r u j.val.val) + N.highDonor A r F u M n k =
      N.linkField A r F u M n k := by
  classical
  rw [highDonor,← rowPriceSum c p ub n k _,linkFieldPhysical]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ out
  have w : i ∉ donors A F := fun b => out (Finset.mem_filter.mp b).1
  rw [linkCoeff,ite_eq_right w,tag,ite_eq_right,zero_mul]
  rintro ⟨j,_,rfl⟩
  exact out j.property

noncomputable def highLimit (N : Network S E) (A : Finset S) (r : S → ℕ)
    (M : S → ℝ) (i : S) :=
  ∑ e ∈ N.linkHigh A r, N.flux (residentPart A M) e * |(N.dst e i : ℝ) - N.src e i|

theorem highDriftSize (N : Network S E)
    (up : ∀ i, 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    {m : ℝ} (max : ∀ x ∈ N.linkage A r, 2 ≤ ∑ j ∈ A, x j → monomial (missingPart A u) x ≤ m)
    (i : S) : |N.highDrift A r u i| ≤ N.highLimit A r M i*m := by
  classical
  have pos (j) : 0 < missingPart A u j := by
    by_cases h : j ∈ A <;> simp [missingPart,h,up j]
  have f := N.fluxPos (residentPos A (fun i _ => up i))
  rw [highLimit,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨a,d⟩ := (Finset.mem_filter.mp he).2
  have x := max _ a (d.trans_eq (projectedDegree A (N.src e)).symm)
  rw [projectMass] at x
  have b := N.residentMono e (A := A) (fun j _ => up j) ub
  rw [abs_mul,abs_of_pos (N.fluxPos up e),← N.factorFlux A e u,mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right b (abs_nonneg _)) x (monomialPos pos _).le
    (mul_nonneg ((f e).le.trans b) (abs_nonneg _))

end SpatialBarrier.Network

end


/-! ### TraceHighSmallFloor (Part19) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.highTerminal (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (k : F) (i : k.val) (nz : N.highDrift A r u i.val.val ≠ 0) :
    ∃ x ∈ N.linkage A r, 2 ≤ ∑ j ∈ A, x j ∧ 0 < x i.val.val := by
  classical
  by_contra! no
  have zero (a : S → ℕ) (b : projection A a ∈ N.linkage A r) : a i.val.val = 0 := by
    by_cases d : 2 ≤ ∑ j ∈ A, projection A a j
    · simpa [projection,i.val.property] using! no _ b d
    obtain ⟨j,m,_,e⟩ := h.lowDonor fam cut s high free (memLinkage.mp b) d
    have v := (Finset.mem_filter.mp m).2 k i.val i.property
    simpa [projection,i.val.property,unitCount,v] using! congrFun e i.val.val
  apply nz
  refine Finset.sum_eq_zero fun e he => ?_
  have w := (Finset.mem_filter.mp he).2.1
  simp [zero _ w,zero _ ((h.linkClosed A r e).mp w)]

theorem Balanced.highLineFloor (h : N.Balanced q) {L : S → ℝ}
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
      ∀ (k : F), (∃ i : k.val, N.highDrift A r u i.val.val ≠ 0) →
      ∀ j : k.val, ∀ x t R : ℝ, u j.val.val ≤ x → T ≤ R*t → Z ≤ (H*C*R)*(t*x) := by
  obtain ⟨K,kp,g⟩ := N.transferUniform h.1 lp mp
  refine ⟨2*K,by linarith only [kp],?_⟩
  intro u T J Z H up l ub tube tp small paid hp large k nz j x t R e b
  obtain ⟨i,v⟩ := nz
  obtain ⟨a,m,d,y⟩ := h.highTerminal fam cut s high free k i v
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


/-! ### TraceHighSmallAverage (Part19) -/


section

open Real
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem highUniform (N : Network S E) (r : S → ℕ)
    (mp : ∀ j, j ∉ A → 0 < M j) (k : F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : S → ℝ) (m : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → u i ≤ M i) → 0 ≤ m →
      (∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → monomial (missingPart A u) x ≤ m) →
      (∀ i : k.val, |N.highDrift A r u i.val.val| ≤ B*m) ∧
      |∑ i : k.val, N.highDrift A r u i.val.val| ≤ B*m := by
  let C := fun i : k.val => N.highLimit A r M i.val.val
  have cp (i : k.val) : 0 ≤ C i := Finset.sum_nonneg fun e _ =>
    mul_nonneg (N.fluxPos (residentPos A mp) e).le (abs_nonneg _)
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => cp i,?_⟩
  intro u m up ub mn max
  have b (i : k.val) : |N.highDrift A r u i.val.val| ≤ C i*m :=
    N.highDriftSize up ub max _
  refine ⟨fun i => (b i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => cp j) (Finset.mem_univ i)) mn),?_⟩
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => b i)

theorem highAverage {k : F} {n : ℕ} {law : FinLaw k.val}
    {P V y t : k.val → ℝ} {J C H K Z Q G W D η : ℝ}
    (field : (∑ j : k.val, N.highDrift A r u j.val.val) + N.highDonor A r F u M n k =
      N.linkField A r F u M n k)
    (cp : 0 ≤ C) (hp : 0 ≤ H) (zp : 0 < Z) (jp : 0 ≤ J) (qp : 0 ≤ Q) (ep : 0 < η)
    (dp : 0 ≤ D) (small : Z ≤ D*J)
    (pos : ∀ i, 0 < law.w i)
    (w : ∀ i, 1 ≤ W*law.w i)
    (each : ∀ i : k.val, |N.highDrift A r u i.val.val| ≤ C*Z)
    (size : |∑ j : k.val, N.highDrift A r u j.val.val| ≤ C*Z)
    (low : ∀ i, Z ≤ H*(t i*y i)) (gap : ∀ i, t i*y i * |P i-V i| ≤ K*J)
    (osc : ∀ i j, |P i-P j| * √Z ≤ G*√Q) :
    law.avg (fun i => V i*N.linkField A r F u M n k) ≤
      law.avg (fun i => P i*(N.highDrift A r u i.val.val/law.w i)+V i*N.highDonor A r F u M n k) +
      (η*Q + (G*(W*C*√D))^2/(4*η)*J)+C*H*K*J := by
  have rate (i : k.val) : |N.highDrift A r u i.val.val/law.w i| ≤ W*C*√D*√J*√Z := by
    have z : Z ≤ √D*√J*√Z := by
      rw [← sqrt_mul dp]
      exact (mul_self_sqrt zp.le).symm.trans_le
        (mul_le_mul_of_nonneg_right (sqrt_le_sqrt small) (sqrt_nonneg _))
    rw [abs_div,abs_of_pos (pos i),div_le_iff₀ (pos i)]
    have b := mul_le_mul_of_nonneg_left z cp
    refine ((each i).trans b).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (w i)
      (show 0 ≤ C*(√D*√J*√Z) by positivity)]
  have work := signedAverage law P V (fun i => N.highDrift A r u i.val.val) _ _ pos
    field zp qp jp ep osc rate
  let v := ∑ j : k.val, N.highDrift A r u j.val.val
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


/-! ### TraceHighSmallWork (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [Fintype β]
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    {q L : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ} {U : Set (S → ℝ)}

def SmallWork (U : Set (S → ℝ)) (q L : S → ℝ) (r : S → ℕ) (k : Fin n) :=
  ∃ C K B A' : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B ∧ 0 ≤ A' ∧
    ∀ (u : Fin n → S → ℝ) (T J Z H R δ η X κ W D' : ℝ) (m : ℕ) (l : ∀ i, ↥(e i).val)
      (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (law : FinLaw (e k).val) (V : (e k).val → ℝ),
      u k ∈ U → (∀ j, 0 < u k j) → (∀ j, j ∉ A → L j ≤ u k j) →
      (∀ j, j ∉ A → u k j ≤ D.cap j) → (∀ j ∈ A, u k j ≤ T) → 0 ≤ T → T ≤ 1 →
      0 < δ → 0 < η → 0 < Z → 0 < H → 0 < R → 0 ≤ W →
      N.dissipation (u k) q ≤ J → 0 ≤ D' → Z ≤ D'*J →
      (∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → C*J*T ≤ monomial (missingPart A (u k)) x ∧
        Z ≤ H*monomial (missingPart A (u k)) x ∧ monomial (missingPart A (u k)) x ≤ Z) →
      (∀ j : (e k).val, T ≤ R*(D.raw (Function.update l k j) u).total) →
      D.PaidLine u 0 δ G I X κ m k l → law.w = D.prob k (u k) →
      (∀ j, (D.raw (Function.update l k j) u).total * D.memberInput u 0 k j *
        |D.memberSlope u k l G I δ j - V j| ≤ W*J) →
      law.avg (fun i => V i*N.linkField A r F (u k) D.cap D.level (e k)) ≤
        law.avg (fun i => D.memberSlope u k l G I δ i*(N.highDrift A r (u k) i.val.val/law.w i)+
          V i*N.highDonor A r F (u k) D.cap D.level (e k)) +
          (η*D.exchange u 0 k l G I δ +
          signedFee K (B*A'*√D') (H*C*R) (ScaleData.mixCost D.T X (D.raw l u).p) η*J) +
          A'*(H*C*R)*W*J

theorem smallWork (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (d : D.Regular U) (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k))) :
    D.SmallWork U q L r k := by
  obtain ⟨C,cp,floor⟩ := h.highLineFloor fam cut s high free lp mp
  obtain ⟨J₀,B,strong,bp,f⟩ := pick.flowFloor (fam.1 _ (e k).property) lp U compact pos (D.root (e k))
  obtain ⟨K,kp,g⟩ := slopeGap strong
  obtain ⟨A',ap,a⟩ := N.highUniform r mp (e k)
  have bn := zero_le_one.trans bp
  refine ⟨C,K,B,A',cp,kp,bn,ap,?_⟩
  intro u T J Z H R δ η X κ W D' m l G I law V hu up lo ub tube tp ts dp ep zp hp rp wp
    paid dn small large primary line eq gap
  have sm (j) (b : j ∈ A) := (tube j b).trans ts
  have jp := (N.entropyPositive h.1 up).trans paid
  have cpos := zero_lt_one.trans_le cp
  obtain ⟨cost,_,ex,_,path,o,_,_,_,_,mem,ld⟩ := line
  by_cases nz : ∃ i : (e k).val, N.highDrift A r (u k) i.val.val ≠ 0
  · let t := (translate 0 1 (D.raw l u)).slotTime k
    let y := D.memberInput u 0 k
    have low (x) (hx : x ∈ Icc (y (path o)) (y (path 0))) : Z ≤ H*C*R*(t x*x) := by
      apply floor _ _ _ _ _ up lo ub tube tp ts paid hp.le
        (fun a b c => ⟨(large a b c).1,(large a b c).2.1⟩) (e k) nz (path o)
      · refine le_trans ?_ hx.1
        obtain ⟨p,w⟩ := d.share k _ hu (path o)
        unfold y memberInput
        rw [add_zero,le_div_iff₀ p]
        exact mul_le_of_le_one_right (up _).le w
      have z := primary (path o)
      rw [← D.rawTime u k l (path o)] at z
      exact z.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx.1) rp.le)
    have pp (i) : 0 < law.w i := by
      rw [eq]
      exact (f _ hu lo i).1
    have w (i) : 1 ≤ B*law.w i := by
      rw [eq]
      exact (f _ hu lo i).2.2.1
    have b := a _ Z up ub zp.le (fun x m' z => (large x m' z).2.2)
    have gap' := g (D.flow u k) (D.response u 0 k l G I) t _ δ _ _ Z (H*C*R) y
      ld cost dp mem (fun i j => (f _ hu lo i).2.2.2 j) zp (by positivity) low
    refine highAverage (t := fun i => t (y i)) (P := D.memberSlope u k l G I δ) (y := y)
      (highField c (fun i _ => up i) ub r D.level (e k))
      ap (by positivity) zp jp ex ep dn small pp w b.1 b.2 (fun i => low _ (mem i)) ?_ gap'
    intro i
    unfold t y

    rw [D.rawTime]
    exact gap i
  push Not at nz
  have e' := highField (N := N) c (fun i _ => up i) ub r D.level (e k)
  simp only [nz,Finset.sum_const_zero,zero_add] at e'
  simp only [nz,zero_div,mul_zero,zero_add,e']
  have z := N.entropyPositive h.1 up
  unfold signedFee
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighSmallCase (Part19) -/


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

structure SmallCase (d : D.Regular U) (q L : S → ℝ) (r : S → ℕ) (k : Fin n)
    (C L' X : ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (u : Fin n → S → ℝ) (T J Z H R δ η κ P A' E' B D' : ℝ) (m : ℕ)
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
  dn : 0 ≤ D'
  small : Z ≤ D'*J
  large : ∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → C*J*T ≤ monomial (missingPart A (u k)) x ∧
    Z ≤ H*monomial (missingPart A (u k)) x ∧ monomial (missingPart A (u k)) x ≤ Z
  primary : ∀ j : (e k).val, T ≤ R*(D.raw (Function.update l k j) u).total
  line : D.PaidLine u 0 δ G I X κ m k l
  prob : law.w = D.prob k (u k)
  band : ∀ (j : (e k).val) i, StepBand ((D.raw (Function.update l k j) u).atPoint D.T
    (d.positive (Function.update l k j) hu up) i) I (D.raw (Function.update l k j) u).total
    L' P A' J E' B

def SmallMember (d : D.Regular U) (q L : S → ℝ) (r : S → ℕ) (k : Fin n)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L' X : ℝ) :=
  ∃ C K B' A' : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B' ∧ 0 ≤ A' ∧
    ∀ (u : Fin n → S → ℝ) (T J Z H R δ η κ P A₀ E' B D' : ℝ) (m : ℕ)
      (l : ∀ i, ↥(e i).val) (law : FinLaw (e k).val),
      ∀ w : D.SmallCase d q L r k C L' X G I u T J Z H R δ η κ P A₀ E' B D' m l law,
      law.avg (fun j => D.rowCount d u w.hu w.up k (Function.update l k j) G I δ *
        N.linkField A r F (u k) D.cap D.level (e k)) ≤
        law.avg (fun j => D.memberSlope u k l G I δ j *
          (N.highDrift A r (u k) j.val.val/law.w j)+
          D.rawPrice u k (Function.update l k j) G I δ
            (d.positive (Function.update l k j) w.hu w.up) * N.highDonor A r F (u k) D.cap D.level (e k)) +
          (η*D.exchange u 0 k l G I δ +
          signedFee K (B'*A'*√D') (H*C*R) (ScaleData.mixCost D.T X (D.raw l u).p) η*J) +
          A'*(H*C*R)*(2*signedLoss X P E' A₀ B)*J

variable {D} {d : D.Regular U} {k : Fin n} {C T J Z H R δ η κ P A₀ E' B D' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ} {l : ∀ i, ↥(e i).val} {law : FinLaw (e k).val}

theorem SmallCase.drop (w : D.SmallCase d q L r k C L' X G I u T J Z H R δ η κ P A₀ E' B D' m l law)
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


/-! ### TraceHighSmallMember (Part19) -/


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

theorem smallMember (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (d : D.Regular U) (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k)))
    (g : ValidPrice G L' X Z' V) (mark : k ∈ I → ∃ j ∈ (e k).val, N.Marked A j.val) :
    D.SmallMember d q L r k G I L' X := by
  obtain ⟨C,K,B',A',cp,kp,bp,ap,f⟩ := D.smallWork h fam c cut s high free lp mp compact pos d k pick
  refine ⟨C,K,B',A',cp,kp,bp,ap,?_⟩
  intro u T J Z H R δ η κ P A₀ E' B D' m l law w
  let z := fun j => D.rawPrice u k (Function.update l k j) G I δ
    (d.positive (Function.update l k j) w.hu w.up)
  have dp := g.dp
  have pp := w.pp
  have t := w.ap
  have a := w.yp
  have b := w.bp
  have wp : 0 ≤ 2*signedLoss X P E' A₀ B := by unfold signedLoss; positivity
  have paid := f u T J Z H R δ η X κ _ D' m l G I law z (w.hu k) (w.up k)
    w.lo w.ub w.tube w.tp w.ts w.dp w.ep w.zp w.hp w.rp wp w.paid w.dn w.small
    w.large w.primary w.line w.prob (w.drop g)
  have count (j) : z j * N.linkField A r F (u k) D.cap D.level (e k) =
      D.rowCount d u w.hu w.up k (Function.update l k j) G I δ *
        N.linkField A r F (u k) D.cap D.level (e k) :=
    rawCount h fam c cut s high free d w.hu w.up w.ub _ δ mark
  simp_rw [count] at paid
  exact paid

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighRecipient (Part19) -/


section

open Relation
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

theorem Balanced.recipient (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (up : ∀ i, 0 < u i) (k : F) (i : N.capableRow A F k) (nz : 0 < N.highDrift A r u i.val) :
    ∃ x ∈ N.linkage A r, 2 ≤ ∑ j ∈ A, x j ∧
      ∃ z ∈ A, 0 < x z ∧ ∀ j ∈ k.val, ReflTransGen (N.Transfer A) z j.val := by
  classical
  have mem : i.val ∈ donors A F ∧ N.reachesGroup A F i.val k := Finset.mem_filter.mp i.property
  have hi := (Finset.mem_filter.mp mem.1).1
  obtain ⟨e,me,p⟩ : ∃ e ∈ N.linkHigh A r, 0 < N.dst e i.val := by
    by_contra! no
    apply nz.not_ge
    refine Finset.sum_nonpos fun e m => ?_
    rw [Nat.eq_zero_of_le_zero (no e m),Nat.cast_zero,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (N.fluxPos up e).le (neg_nonpos.mpr (by positivity))
  have a : N.linked A r (projection A (N.dst e)) :=
    memLinkage.mp ((h.linkClosed A r e).mp (Finset.mem_filter.mp me).2.1)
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
    | refl => exact step _ a _ (by simpa [projection,hi] using! p)
    | @tail j l _ t ih =>
      rcases ih with ⟨x,m,d,z,c,w,r'⟩|link
      · exact .inl ⟨x,m,d,z,c,w,r'.trans (routeTransfer (.single t))⟩
      rcases t with rfl|⟨_,e',u',v⟩
      · exact .inr link
      exact step _ (link.tail ⟨e',u',rfl⟩) _ v
  obtain ⟨j,b,path⟩ := mem.2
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


/-! ### TraceHighRecipientFloor (Part19) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {q u M : S → ℝ} {r : S → ℕ} {Y : A → F → ℕ}

def RecipientFloor (N : Network S E) (A : Finset S) (F : Finset (Finset A)) (q L M : S → ℝ)
    (r : S → ℕ) (C B : ℝ) : Prop :=
    1 ≤ C ∧ 0 ≤ B ∧ ∀ (u : S → ℝ) (T J Z H : ℝ),
      (∀ i, 0 < u i) → (∀ i, i ∉ A → L i ≤ u i) → (∀ i, i ∉ A → u i ≤ M i) →
      (∀ i ∈ A, u i ≤ T) → 0 ≤ T → T ≤ 1 → N.dissipation u q ≤ J → 0 ≤ H → 0 ≤ Z →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T ≤ monomial (missingPart A u) a ∧
        Z ≤ H*monomial (missingPart A u) a ∧ monomial (missingPart A u) a ≤ Z) →
      ∀ (k : F) (j : k.val) (x : ℝ), u j.val.val ≤ x →
      ∀ i : N.capableRow A F k, N.highDrift A r u i.val ≤ B*Z ∧
        (0 < N.highDrift A r u i.val → Z ≤ H*C*T*x)

theorem Balanced.recipientFloor (h : N.Balanced q) {L : S → ℝ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i) :
    ∃ C B : ℝ, N.RecipientFloor A F q L M r C B := by
  obtain ⟨K,kp,g⟩ := N.transferUniform h.1 lp mp
  let W := N.highLimit A r M
  have wp (i) : 0 ≤ W i := Finset.sum_nonneg fun e _ =>
    mul_nonneg (N.fluxPos (residentPos A mp) e).le (abs_nonneg _)
  refine ⟨2*K,∑ i, W i,by linarith only [kp],Finset.sum_nonneg fun i _ => wp i,?_⟩
  intro u T J Z H up l ub tube tp small paid hp zp large k j x e i
  refine ⟨(le_abs_self _).trans ((N.highDriftSize up ub (r := r)
    (fun a m b => (large a m b).2.2) i.val).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun v _ => wp v)
        (Finset.mem_univ _)) zp)),?_⟩
  intro v
  obtain ⟨a,m,d,z,c,y,path⟩ := h.recipient fam cut s high free up k i v
  have sm (i) (b : i ∈ A) := (tube i b).trans small
  have t := g u J up l ub sm paid _ c _ j.val.property (path j.val j.property)
  have f := spareFactor up sm tube d c y
  have w := large a m d
  have p := zero_le_one.trans kp
  have q' : monomial (missingPart A u) a ≤ 2*K*T*x := by
    linarith only [f,w.1,mul_le_mul_of_nonneg_right t tp,
      mul_le_mul_of_nonneg_left e (mul_nonneg p tp)]
  exact w.2.1.trans ((mul_le_mul_of_nonneg_left q' hp).trans_eq (by ring))

end SpatialBarrier.Network

end


/-! ### TraceHighRestore (Part19) -/


section

open Real MeasureTheory Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {n : ℕ}
    {t L D H M Q Z C v : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem flatDemand (P : ScaleData n ι) (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (tp : 0 < t) (i : ι) (short : P.x (P.slot i) ≤ t) :
    P.demand G I i t (P.initialCap t i) = unshiftedBase P G I (P.slot i) t := by
  have v : Integrable (fun r => P.meanPrice G (r*t) P.x P.b (P.slot i)) doubleLaw :=
    windowInt doubleSupport tp ((P.meanContinuous g.smooth g.ray _ id).mono
      (fun _ w => tp.trans_le w.1)) (mem_of_mem_nhds (bandMem tp))
  unfold unshiftedBase
  have e : (∫ _ : ℝ, 4*(-log t)*(if P.slot i ∈ I then (1:ℝ) else 0) ∂doubleLaw) =
      4*(-log t)*(if P.slot i ∈ I then (1:ℝ) else 0) := by simp
  refine Eq.trans ?_ (congrArg ((∫ r, P.meanPrice G (r*t) P.x P.b (P.slot i) ∂doubleLaw) + ·) e)

  unfold ScaleData.demand
  rw [← integral_add v (integrable_const (4*(-log t)*(if P.slot i ∈ I then (1:ℝ) else 0)))]
  apply integral_congr_ae
  filter_upwards [doubleSupport] with r hr
  exact P.demandFlat G I i tp short (windowScale tp hr (mem_of_mem_nhds (bandMem tp))).1.le

theorem donorRestore [DecidableEq ι] (P : ScaleData n ι) (g : ValidPrice G L D H M)
    (I : Finset (Fin n)) (tp : 0 < t) (tu : t ≤ 1) (i : ι) (short : P.x (P.slot i) ≤ t)
    (bp : 0 < P.b i) (qp : 0 < Q) (zp : 0 ≤ Z) (cp : 0 ≤ C)
    (size : v ≤ C*Z) (large : 0 < v → Q*Z ≤ P.initialCap t i) :
    unshiftedBase P G I (P.slot i) t*(P.w i*v) ≤ P.donorBase G I i t*v +
      C/Q*(P.w i*P.reserve G I i t) := by
  have z (x) : |G x| ≤ M := (abs_of_nonneg (g.bound x).1).trans_le (g.bound x).2
  have e : P.donorBase G I i t = P.w i*P.demand G I i t (P.b i) :=
    (P.donorNumerator tp i I bp g.support g.smooth g.ray z).deriv.symm.trans
      (P.donorDemand tp i I bp g.support g.smooth g.ray z).deriv
  have w := P.wp i
  have a := P.reserveNonnegative g tp tu I i
  have pos : 0 ≤ C/Q*(P.w i*P.reserve G I i t) := by positivity
  rcases le_total (P.b i) (P.initialCap t i) with low|high
  · rw [linearDonor P g I i tp short (by rw [mul_right_comm]; exact low)]
    exact le_add_of_le_of_nonneg (by exact le_of_eq (by ring)) pos
  rw [← flatDemand P g I tp i short,e]
  have anti := P.demandMono tp tu g.smooth g.ray g.support I i
  have drop := sub_nonneg.mpr (anti high)
  rcases le_or_gt v 0 with neg|plus
  · apply le_add_of_le_of_nonneg _ pos
    linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg w drop) neg]
  have h := P.incomingReserve I i tp tu g.smooth g.ray g.support (m := Z) qp
  have l := anti ((min_le_right (P.b i) _).trans (large plus))
  have y := mul_le_mul_of_nonneg_right size drop
  have b := mul_le_mul_of_nonneg_left l zp
  have bound : (P.demand G I i t (P.initialCap t i) - P.demand G I i t (P.b i))*v ≤
      C*(P.reserve G I i t/Q) := by
    linarith only [y,mul_le_mul_of_nonneg_left h cp,mul_le_mul_of_nonneg_left b cp]
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [mul_le_mul_of_nonneg_left bound w]

end SpatialBarrier.Network

end


/-! ### TraceHighRecipientWork (Part19) -/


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

noncomputable def restoredDonor (u : Fin n → S → ℝ) (k : Fin n) (l : ∀ j, ↥(e j).val)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (p : (D.raw l u).Positive) (r : S → ℕ) (c : ℝ) :=
  outerWeight δ ((D.raw l u).mean D.T G I) *
    ∑ i, (D.raw l u).p i * ∑ j : N.capableRow A F (e k),
      let P := (D.raw l u).atPoint D.T p i
      P.donorBase G I ⟨k,j⟩ (D.raw l u).total * N.highDrift A r (u k) j.val +
        c*(P.w ⟨k,j⟩ * P.reserve G I ⟨k,j⟩ (D.raw l u).total)

theorem restoreConditional {C B : ℝ} (floor : N.RecipientFloor A F q L D.cap r C B)
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (d : D.Regular U) (g : ValidPrice G L' X Z' V) (I : Finset (Fin n)) :
    ∀ (u : Fin n → S → ℝ) (k : Fin n) (l : ∀ j, ↥(e j).val)
      (T J Z H Q δ : ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
      (∀ j, j ∉ A → L j ≤ u k j) → (∀ j, j ∉ A → u k j ≤ D.cap j) →
      (∀ j ∈ A, u k j ≤ T) → 0 ≤ T → T ≤ 1 → N.dissipation (u k) q ≤ J → 0 ≤ H → 0 ≤ Z →
      (∀ a ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, a i → C*J*T ≤ monomial (missingPart A (u k)) a ∧
        Z ≤ H*monomial (missingPart A (u k)) a ∧ monomial (missingPart A (u k)) a ≤ Z) →
      0 < Q → (D.raw l u).total ≤ 1 →
      (∀ i j, Q*(H*C*T) ≤ (D.T i).K ⟨k,j⟩*(D.raw l u).total) →
      D.rawPrice u k l G I δ (d.positive l hu up) * N.highDonor A r F (u k) D.cap D.level (e k) ≤
        D.restoredDonor u k l G I δ (d.positive l hu up) r (B/Q) := by
  obtain ⟨_,bp,pay⟩ := floor
  intro u k l T J Z H Q δ hu up lo ub tube tp sm paid hp zp large qp tu tune
  let P := (D.raw l u).atPoint D.T (d.positive l hu up)
  have base : u k (l k).val.val ≤ (D.raw l u).x k := by
    obtain ⟨a,b⟩ := d.share k _ (hu k) (l k)
    exact (le_div_iff₀ a).mpr (mul_le_of_le_one_right (up _ _).le b)
  have f := pay _ _ _ _ _ (up k) lo ub tube tp sm paid hp zp large (e k) (l k) _ base
  have mean := (d.closed l hu (fun i j => (up i j).le)).prob
  have short (i) : (D.raw l u).x i ≤ (D.raw l u).total :=
    Finset.single_le_sum (f := (D.raw l u).x) (fun j _ => ((d.positive l hu up).xp j).le)
      (Finset.mem_univ i)
  have time := ((d.positive l hu up).xp k).trans_le (short k)
  rw [rawPrice,restoredDonor,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold outerWeight; positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mean i)
  rw [highDonor,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let x : PatchColumns N A F e := ⟨k,j⟩
  have a : (P i).slot x = k := slot i x
  have w : (P i).w x = N.faceYield A F (u k) D.cap D.level j.val (e k) := by
    change N.faceYield A F (u ((D.T i).slot x)) D.cap D.level (D.donor i x)
      (e ((D.T i).slot x)) = _
    rw [slot,donor]
  have t (z : 0 < N.highDrift A r (u k) j.val) : Q*Z ≤ (P i).initialCap (D.raw l u).total x := by
    refine (mul_le_mul_of_nonneg_left ((f j).2 z) qp.le).trans ?_
    rw [← mul_assoc]
    rw [ScaleData.initialCap,a]
    exact mul_le_mul_of_nonneg_right (tune i j) ((P i).pos k).le
  have e' := donorRestore (P i) g I time tu x (short _) ((d.positive l hu up).bp i x)
    qp zp bp (f j).1 t
  rw [a] at e'
  rw [← w]
  exact e'

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighRestored (Part19) -/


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

def RestoredMember (d : D.Regular U) (q L : S → ℝ) (r : S → ℕ) (k : Fin n)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L' X : ℝ) :=
  ∃ C K B' A' : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B' ∧ 0 ≤ A' ∧
    ∀ (C₀ U₀ : ℝ), N.RecipientFloor A F q L D.cap r C₀ U₀ →
    ∀ (u : Fin n → S → ℝ) (T J Z H R δ η κ P A₀ E' B D' : ℝ) (m : ℕ)
      (l : ∀ i, ↥(e i).val) (law : FinLaw (e k).val),
      ∀ w : D.SmallCase d q L r k C L' X G I u T J Z H R δ η κ P A₀ E' B D' m l law,
      (∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → C₀*J*T ≤ monomial (missingPart A (u k)) x) →
      (∀ j, (D.raw (Function.update l k j) u).total ≤ 1) →
      ∀ Q : ℝ, 0 < Q → (∀ i j, Q*H*C₀*R ≤ (D.T i).K ⟨k,j⟩) →
      law.avg (fun j => D.rowCount d u w.hu w.up k (Function.update l k j) G I δ *
        N.linkField A r F (u k) D.cap D.level (e k)) ≤
        law.avg (fun j => D.memberSlope u k l G I δ j *
          (N.highDrift A r (u k) j.val.val/law.w j)+
          D.restoredDonor u k (Function.update l k j) G I δ
            (d.positive (Function.update l k j) w.hu w.up) r (U₀/Q)) +
          (η*D.exchange u 0 k l G I δ +
          signedFee K (B'*A'*√D') (H*C*R) (ScaleData.mixCost D.T X (D.raw l u).p) η*J) +
          A'*(H*C*R)*(2*signedLoss X P E' A₀ B)*J

theorem restoredMember (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (d : D.Regular U) (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k)))
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (g : ValidPrice G L' X Z' V) (mark : k ∈ I → ∃ j ∈ (e k).val, N.Marked A j.val) :
    D.RestoredMember d q L r k G I L' X := by
  obtain ⟨C,K,B',A',cp,kp,bp,ap,f⟩ := D.smallMember h fam c cut s high free lp mp compact pos d k pick g mark
  refine ⟨C,K,B',A',cp,kp,bp,ap,?_⟩
  intro C₀ U₀ floor
  have b := D.restoreConditional floor slot donor d g I
  have c₀ := floor.1
  intro u T J Z H R δ η κ P A₀ E' B D' m l law w large tu Q qp tune
  have paid := f u T J Z H R δ η κ P A₀ E' B D' m l law w
  refine paid.trans (add_le_add (add_le_add (law.mono ?_) le_rfl) le_rfl)
  intro j
  refine add_le_add le_rfl (b u k (Function.update l k j) T J Z H Q δ w.hu w.up
    w.lo w.ub w.tube w.tp w.ts w.paid w.hp.le w.zp.le
    (fun x a t => ⟨large x a t,(w.large x a t).2⟩) qp (tu j) ?_)
  intro i x
  have a := w.primary j
  have t := (w.band j i).tp
  have p := w.hp
  have cn := zero_lt_one.trans_le c₀
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ Q*H*C₀ by positivity),
    mul_le_mul_of_nonneg_right (tune i x) t.le]

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighIndependent (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (δ : ℝ) (k : Fin n)

def IndependentRow (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (r : S → ℕ) (v : S → ℝ) (c η E' J : ℝ) : Prop :=
  let law := independent (D.shares u d hu)
  law.avg (fun l => D.rowCount d u hu up k l G I δ *
    N.linkField A r F (u k) D.cap D.level (e k)) ≤
  law.avg (fun l => D.slotDrift u G I δ k l (d.positive l hu up) v) +
    c*law.avg (fun l => D.slotReserve u G I δ k l (d.positive l hu up)) +
    (η*law.avg (fun l => D.exchange u 0 k l G I δ)+E'*J)

theorem slotRestored (l : ∀ i, ↥(e i).val) (p : (D.raw l u).Positive) (r : S → ℕ) (c : ℝ) :
    D.slopeAt u G I 0 δ k l * (N.highDrift A r (u k) (l k).val.val/D.prob k (u k) (l k)) +
    D.restoredDonor u k l G I δ p r c =
    D.slotDrift u G I δ k l p (N.upperDrift A r (u k)) + c*D.slotReserve u G I δ k l p := by
  simp only [restoredDonor,slotDrift,slotReserve,Finset.sum_add_distrib,mul_add,add_assoc]
  congr 1
  congr 1
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm c,← Finset.mul_sum]

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighUncappedWork (Part19) -/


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

theorem uncappedWork (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (d : D.Regular U) (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k)))
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (g : ValidPrice G L' X Z' V) (mark : k ∈ I → ∃ j ∈ (e k).val, N.Marked A j.val) :
    D.UncappedWork d q L r k G I L' X := by
  obtain ⟨C,K,B',A',cp,kp,bp,ap,f⟩ := D.paidWork h fam c cut s high free lp mp compact pos d k pick
  refine ⟨C,K,B',A',cp,kp,bp,ap,?_⟩
  intro u T J Z H R δ η κ P A₀ E' B m l law w
  let z := fun j => D.rawPrice u k (Function.update l k j) G I δ
    (d.positive (Function.update l k j) w.hu w.up)
  have dp := g.dp
  have pp := w.pp
  have t := w.ap
  have a := w.yp
  have b := w.bp
  have wp : 0 ≤ 2*signedLoss X P E' A₀ B := by unfold signedLoss; positivity
  have paid := f u T J Z H R δ η X κ _ m l G I law z (w.hu k) (w.up k)
    w.lo w.ub w.tube w.tp w.ts w.dp w.ep w.zp w.hp w.rp wp w.paid w.jz w.root
    w.large w.primary w.line w.prob (w.drop g)
  have count (j) : z j * N.linkField A r F (u k) D.cap D.level (e k) =
      D.rowCount d u w.hu w.up k (Function.update l k j) G I δ *
        N.linkField A r F (u k) D.cap D.level (e k) :=
    rawCount h fam c cut s high free d w.hu w.up w.ub _ δ mark
  have linear (j) : D.memberWork u k (Function.update l k j) G I δ
      (d.positive (Function.update l k j) w.hu w.up) r =
      z j * N.linkDonor A r F (u k) D.cap D.level (e k) :=
    rawLinear h g slot donor _ r (w.up k) (fun i a => (w.tube i a).trans w.ts)
      (w.band j) w.off
  simp_rw [count,← linear] at paid
  exact paid

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighIndependentFull (Part19) -/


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

def IndependentFull (d : D.Regular U) (q L : S → ℝ) (r : S → ℕ) (k : Fin n)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L' X : ℝ) :=
  ∃ C K B' A' : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B' ∧ 0 ≤ A' ∧
    ∀ (u : Fin n → S → ℝ) (T J Z H R δ η κ P A₀ E' B : ℝ) (m : ℕ)
      (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
      (∀ l, D.SignedCase d q L r k C L' X G I u T J Z H R δ η κ P A₀ E' B m l (D.shares u d hu k)) →
      D.IndependentRow u G I δ k d hu up r (N.linkDrift A r (u k)) 0 η
        (signedFee K B' (H*C*R) (∑ i, (D.T i).curveMax X) η +
         A'*(H*C*R)*(2*signedLoss X P E' A₀ B)) J

theorem independentFull (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (d : D.Regular U) (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k)))
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (g : ValidPrice G L' X Z' V) (mark : k ∈ I → ∃ j ∈ (e k).val, N.Marked A j.val) :
    D.IndependentFull d q L r k G I L' X := by
  obtain ⟨C,K,B',A',cp,kp,bp,ap,f⟩ := D.uncappedWork h fam c cut s high free lp mp
    compact pos d k pick slot donor g mark
  refine ⟨C,K,B',A',cp,kp,bp,ap,?_⟩
  intro u T J Z H R δ η κ P A₀ E' B m hu up w
  let B₀ := fun l => D.memberWork u k l G I δ (d.positive l hu up) r
  let R₀ := fun l => D.rowCount d u hu up k l G I δ * N.linkField A r F (u k) D.cap D.level (e k)
  let E₀ := signedFee K B' (H*C*R) (∑ i, (D.T i).curveMax X) η +
    A'*(H*C*R)*(2*signedLoss X P E' A₀ B)
  have b := D.averageSigned u k G I d hu δ η E₀ J (N.linkDrift A r (u k)) R₀ B₀
  have b' : _ := b (fun l => by
    have t := f u T J Z H R δ η κ P A₀ E' B m l _ (w l)
    have cp' := zero_le_one.trans cp
    have hp := (w l).hp
    have rp := (w l).rp
    have dp := N.entropyPositive h.1 (up k)
    exact feeBound (by positivity : 0 ≤ H*C*R) (w l).line.1 (w l).line.2.1 (w l).ep
      dp (w l).paid t)
  dsimp only [IndependentRow]
  rw [zero_mul,add_zero]
  exact b'

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighIndependentSmall (Part19) -/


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

def IndependentSmall (d : D.Regular U) (q L : S → ℝ) (r : S → ℕ) (k : Fin n)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L' X : ℝ) :=
  ∃ C K B' A' : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 ≤ B' ∧ 0 ≤ A' ∧
    ∀ (C₀ U₀ : ℝ), N.RecipientFloor A F q L D.cap r C₀ U₀ →
    ∀ (u : Fin n → S → ℝ) (T J Z H R δ η κ P A₀ E' B D' : ℝ) (m : ℕ)
      (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
      (∀ l, D.SmallCase d q L r k C L' X G I u T J Z H R δ η κ P A₀ E' B D' m l (D.shares u d hu k)) →
      (∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → C₀*J*T ≤ monomial (missingPart A (u k)) x) →
      (∀ l, (D.raw l u).total ≤ 1) →
      ∀ Q : ℝ, 0 < Q → (∀ i j, Q*H*C₀*R ≤ (D.T i).K ⟨k,j⟩) →
      D.IndependentRow u G I δ k d hu up r (N.upperDrift A r (u k)) (U₀/Q) η
        (signedFee K (B'*A'*√D') (H*C*R) (∑ i, (D.T i).curveMax X) η +
         A'*(H*C*R)*(2*signedLoss X P E' A₀ B)) J

theorem independentSmall (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (s : ∀ i, i ∉ A → r i = 0) (high : 2 ≤ ∑ i ∈ A, r i)
    (free : ∀ x, N.linked A r x → 2 ≤ ∑ k ∈ A, x k → ∀ j, 0 < x j → ¬ N.Marked A j)
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < D.cap i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i)
    (d : D.Regular U) (k : Fin n) (pick : N.Picks A (e k).val (D.pick (e k)))
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (g : ValidPrice G L' X Z' V) (mark : k ∈ I → ∃ j ∈ (e k).val, N.Marked A j.val) :
    D.IndependentSmall d q L r k G I L' X := by
  obtain ⟨C,K,B',A',cp,kp,bp,ap,f⟩ := D.restoredMember h fam c cut s high free lp mp
    compact pos d k pick slot donor g mark
  refine ⟨C,K,B',A',cp,kp,bp,ap,?_⟩
  intro C₀ U₀ floor u T J Z H R δ η κ P A₀ E' B D' m hu up w large tu Q qp tune
  let B₀ := fun l => D.restoredDonor u k l G I δ (d.positive l hu up) r (U₀/Q)
  let R₀ := fun l => D.rowCount d u hu up k l G I δ * N.linkField A r F (u k) D.cap D.level (e k)
  let E₀ := signedFee K (B'*A'*√D') (H*C*R) (∑ i, (D.T i).curveMax X) η +
    A'*(H*C*R)*(2*signedLoss X P E' A₀ B)
  have b := D.averageSigned u k G I d hu δ η E₀ J (N.highDrift A r (u k)) R₀ B₀
  have b' : _ := b (fun l => by
    have t := f C₀ U₀ floor u T J Z H R δ η κ P A₀ E' B D' m l _ (w l) large (fun j => tu (Function.update l k j)) Q qp tune
    have cp' := zero_le_one.trans cp
    have hp := (w l).hp
    have rp := (w l).rp
    have dp := N.entropyPositive h.1 (up k)
    exact feeBound (by positivity : 0 ≤ H*C*R) (w l).line.1 (w l).line.2.1 (w l).ep
      (dp.trans (w l).paid) le_rfl t)
  dsimp only [IndependentRow]
  dsimp only [B₀] at b'
  simp_rw [D.slotRestored] at b'
  rw [FinLaw.add,FinLaw.mul] at b'
  exact b'

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighPaidSample (Part19) -/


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

structure PaidSample (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (q L : S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (T J R H A' L' X P C E' B δ κ : ℝ) (m : ℕ) : Prop where
  lo : ∀ i j, j ∉ A → L j ≤ u i j
  ub : ∀ i j, j ∉ A → u i j < D.cap j
  tube : ∀ i j, j ∈ A → u i j ≤ T
  tp : 0 < T
  tu : T ≤ 1
  dp : 0 < δ
  jp : 0 ≤ J
  hp : 1 ≤ H
  pp : 0 ≤ P
  cp : 0 ≤ C
  ep : 0 ≤ E'
  bp : 0 ≤ B
  paid : ∀ i, N.dissipation (u i) q ≤ J
  regular : ∀ σ : Perm (Fin n), D.Prepared d (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i))
    q L I T J R H A' L' P C E' B
  line : ∀ σ : Perm (Fin n), ∀ k l, D.PaidLine (u ∘ σ) 0 δ G I X κ m k l

def Spread (N : Network S E) (A : Finset S) (r : S → ℕ) (u : Fin n → S → ℝ)
    (T J Z H C : ℝ) : Prop :=
  ∀ x ∈ N.linkage A r, 2 ≤ ∑ i ∈ A, x i → ∀ j, C*J*T < monomial (missingPart A (u j)) x ∧
    monomial (missingPart A (u j)) x ≤ Z ∧ Z ≤ H*monomial (missingPart A (u j)) x

theorem Spread.weaken {C' : ℝ} (z : Spread N A r u T J Z H C)
    (jp : 0 ≤ J) (tp : 0 ≤ T) (a : C' ≤ C) : Spread N A r u T J Z H C' := by
  intro x w b j
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a jp) tp).trans_lt
    (z x w b j).1,(z x w b j).2⟩

variable {M : S → ℝ} {W W' Z₀ : ℝ}

theorem Spread.trim (z : Spread N A r u T J Z H C) (cp : 0 ≤ C)
    (b : Primary N A q L M u (W*W') Z₀ T J)
    (wp : 1 ≤ W) (w' : 1 ≤ W') (up : ∀ i j, 0 < u i j) :
    Spread N A r u (T/W') J (min Z ((T/W')^2)) H C := by
  have t := b.slim w'
  have l : T/W' ≤ T := div_le_self b.tp.le w'
  intro x a h i
  obtain ⟨w,s,p⟩ := z x a h i
  refine ⟨(mul_le_mul_of_nonneg_left l (mul_nonneg cp b.jp)).trans_lt w,le_min s ?_,
    (min_le_left _ _).trans p⟩
  exact highSmall (up i) t.tp t.tu (t.localBound wp up i) h

end SpatialBarrier.Network.Selection

end


/-! ### ClassCorrection (Part19) -/


section

open Real Set SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n m : ℕ}
    {M q : S → ℝ} {J B D H : ℝ} [Nonempty (Fin n)]

noncomputable def feeMean (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u : Fin n → S → ℝ) (M : S → ℝ) (m : ℕ) (H : ℝ) :=
  (uniform (Fin n)).avg (fun i =>
    N.feeTotal A F (u i) M m (totals A F (u i)) (feeLevel A H (u i)))

noncomputable def inletMean (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (u : Fin n → S → ℝ) (M : S → ℝ) (m : ℕ) (H : ℝ) (C : N.highClasses A) :=
  (uniform (Fin n)).avg (fun i =>
    ∑ a ∈ N.linkHigh A (highRoot C), N.inlet A F (u i) M m (totals A F (u i))
      (feeLevel A H (u i)) a)

theorem Balanced.classCorrection (h : N.Balanced q) (u : Fin n → S → ℝ)
    (dp : 0 ≤ D) (paid : ∀ i, N.dissipation (u i) q ≤ J) :
    (uniform (Fin n)).avg (fun i => N.donorBill A F (u i) q M m H B D) ≤
      -N.feeMean A F u M m H + B*(∑ C, N.inletMean A F u M m H C) + D*J +
      (uniform (Fin n)).avg (fun i => N.extraCharge A F (u i) M m H) := by
  let p := uniform (Fin n)
  have v := p.mono paid
  rw [p.const] at v
  unfold donorBill feeMean inletMean
  simp only [h.highPartition A,← sumAvg]
  rw [p.add,p.add,p.add,p.mul,p.mul]
  have neg (f : Fin n → ℝ) : p.avg (fun i => -f i) = -p.avg f := by
    simp only [avg,mul_neg,Finset.sum_neg_distrib]
  rw [neg]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left v dp)) le_rfl

omit [DecidableEq S] in
theorem correctionOrbit {α : Type*} [Fintype α]
    (N : Network S E) (u : Fin n → S → ℝ) (f : α → (Fin n → S → ℝ) → ℝ)
    (b : (S → ℝ) → ℝ) (g : Fin n → ℝ)
    (bd : ∀ i, fderiv ℝ b (u i) (N.field (u i)) ≤ g i) :
    Entry.orbit (Entry.drift N Entry.uniform f b) u ≤
      (uniform (Perm (Fin n))).avg (fun σ =>
        ∑ l, fderiv ℝ (f l) (u ∘ σ) (N.field ∘ (u ∘ σ))) +
      (uniform (Fin n)).avg g := by
  let p := uniform (Perm (Fin n))
  rw [← p.const ((uniform (Fin n)).avg g),← p.add]
  apply p.mono
  intro σ
  unfold Entry.drift Entry.assemble
  apply add_le_add le_rfl
  exact le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (bd (σ i)) (Entry.uniformNonneg i))
    (le_of_eq (Equiv.sum_comp σ (fun i => Entry.uniform i * g i)))

end SpatialBarrier.Network

end


/-! ### ClassTrial (Part19) -/


section

open Real Set Filter Topology SpatialBarrier.FinLaw
namespace SpatialBarrier.Network
open Selection
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {d : ℕ}
    [Nonempty (Fin d)]

def ClassTrial (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (q L M : S → ℝ) (Q : Set (S → ℝ)) (n : ℕ) (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (γ O P H B δ H₀ : ℝ) (y : N.highClasses A) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ k K : ℝ, 0 ≤ k ∧ 0 ≤ K ∧
  ∀ W Z₀ ε R : ℝ, 1 ≤ W → 1 ≤ Z₀ → 0 < ε → ε ≤ δ →
  ∃ s > (0:ℝ), ∀ (u : Fin d → S → ℝ) (J T : ℝ) (Z : F → ℝ),
    (∀ i, u i ∈ Q) → (∀ i j, 0 < u i j) → Primary N A q L M u W Z₀ T J →
    T ≤ s → 4*Z₀*W*J ≤ T →
    (∀ i j, totals A F (u i) j ≤ Z j) → (∀ j, ∃ i, Z j = totals A F (u i) j) →
    (∀ j, Z j+(J+ε*T) ≤ 1) →
    let r := highRoot y
    (∀ i, R ≤ feeLevel A H (u i)) ∧
    ∃ b : ℝ, 0 < b ∧ b ≤ T^2 ∧
      (∀ f ∈ N.linkHigh A r, ∀ i, monomial (missingPart A (u i)) (N.src f) ≤ b) ∧
      (Spread N A r u T J b H₀ D ∨
      (∀ i ∈ A, unitCount i ∈ N.linkage A r → ∀ x, u x i ≤ K*J) ∧
      B*b + γ*N.inletMean A F u M n H y ≤
        (uniform (Fin d)).avg (fun i =>
          N.linkPair A r (u i) (N.billPrice A F (u i) M n e I Z (J+ε*b/T) T)) +
        3*O*T*N.feeMean A F u M n H +
        (O*(1+3*((2*H+2+5*P)*(-log T)))+k)*T*J)

set_option maxHeartbeats 1900000 in
theorem Balanced.classTrials {Y : A → F → ℕ} (g : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ i, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) i (Y i))
    (cut : ∀ j, touches A (N.src j) ↔ touches A (N.dst j))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    {Q : Set (S → ℝ)} (compact : IsCompact Q) (p : ∀ u ∈ Q, ∀ i, i ∉ A → 0 < u i)
    (ub : ∀ u ∈ Q, ∀ i, i ∉ A → u i ≤ M i)
    (e : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I) :
    ∀ᶠ n : ℕ in atTop, ∃ γ O P : ℝ, 0 < γ ∧ 0 ≤ O ∧ 0 ≤ P ∧
    ∀ H B : ℝ, 1 ≤ H → 4*P ≤ H → 0 ≤ B → ∀ y : N.highClasses A,
    ∃ δ H₀ : ℝ, 0 < δ ∧ 1 ≤ H₀ ∧ N.ClassTrial A F q L M Q n e I γ O P H B δ H₀ y := by
  classical
  filter_upwards [g.physicalDichotomy (X := Fin d) fam c cut lp mp compact p ub e I mark] with n h
  obtain ⟨η,γ,O,V,P,V',ep,gp,op,_,pp,_,pay⟩ := h
  refine ⟨γ,O,P,gp,op,pp,?_⟩
  intro H B hp big bp y
  let r := highRoot y
  obtain ⟨sup,hi,_⟩ := (highWitness y).choose_spec
  obtain ⟨δ,dp,_,H₀,hp₀,dich⟩ := pay r sup hi B bp
  obtain ⟨H₁,hp₁,peak⟩ := g.peakFloor (X := Fin d) lp mp r hi
  refine ⟨δ/6,max H₀ H₁,by positivity,hp₀.trans (le_max_left _ _),?_⟩
  intro D dn
  obtain ⟨k,kn,split⟩ := dich D dn
  obtain ⟨K,kp,flag⟩ := peak D dn
  refine ⟨6*(B+O)/δ*(k+1),K,by positivity,kp,?_⟩
  intro W Z₀ ε R wp zp sp se
  obtain ⟨τ,tp,window⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (windowLog (V := V) (V' := V') pp hp big W Z₀ R wp zp A)
  change 0 < τ at tp
  refine ⟨min (τ/2) (min ε (min (1/3) (η/3))),by positivity,?_⟩
  intro u J T Z hu up b small jt tz rep size
  have w := one_pos.trans_le wp
  have z := one_pos.trans_le zp
  have j : J ≤ T := (le_mul_of_one_le_left b.jp (by nlinarith : 1 ≤ 4*Z₀*W)).trans jt
  simp only [le_min_iff] at small
  obtain ⟨_,h₁,v⟩ := window (show T ∈ Ioo 0 τ from ⟨b.tp,by linarith [small.1]⟩)
  have a (i) := v (u i) (b.sigmaBounds wp zp up jt i).1 (b.sigmaBounds wp zp up jt i).2
  have osc (x y : Fin d) (i : S) (_ : i ∈ A) := b.dist x y i
  refine ⟨fun i => (a i).1,?_⟩
  have extend {H' m : ℝ} (le : H' ≤ max H₀ H₁) (t : Spread N A r u T J m H' D) :
      Spread N A r u T J m (max H₀ H₁) D := by
    intro l l₀ lh i
    obtain ⟨f,d,g⟩ := t l l₀ lh i
    exact ⟨f,d,g.trans (mul_le_mul_of_nonneg_right le
      ((mul_nonneg (mul_nonneg dn b.jp) b.tp.le).trans f.le))⟩
  rcases flag u J T b.tp b.tu b.jp up b.lo (fun i j _ => b.hi i j)
    (b.localBound wp up) b.paid osc with low|⟨m,m0,m1,t,cost⟩
  · obtain ⟨m,m0,m1,t,cost⟩ := split u (fun i => feeLevel A H (u i)) Z J T ε _
      b.tp (by linarith [small.2.2.1]) (by linarith [small.2.2.2]) small.2.1
      (by linarith) b.jp j hu up b.lo (b.localBound wp up) b.paid osc tz rep size h₁
      (fun i => (a i).2.2) (fun i => (a i).2.1)
    exact ⟨m,m0,m1,t,cost.imp (extend (le_max_left _ _)) (fun z => ⟨low,z⟩)⟩
  exact ⟨m,m0,m1,t,.inl (extend (le_max_right _ _) cost)⟩

end SpatialBarrier.Network

end


/-! ### ClassAbsorption (Part19) -/


section

namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {f b o e r x y g B γ D L J c η a K : ℝ}

theorem classAbsorption (m i : ι → ℝ) (rp : 0 ≤ r) (ep : 0 ≤ e) (gp : 0 ≤ g)
    (orbit : o ≤ f + b)
    (pay : f + (1/2)*e + γ*r + x + (∑ j, m j) ≤ L*J)
    (bill : b ≤ -g + B*(∑ j, i j) + D*J + y)
    (credit : y ≤ x)
    (small : Fintype.card ι*c ≤ γ) (thin : Fintype.card ι*η ≤ 1/2)
    (fee : Fintype.card ι*a ≤ 1)
    (each : ∀ j, B*i j ≤ m j + c*r + η*e + a*g + K*J) :
    o ≤ (L+D+Fintype.card ι*K)*J := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun j _ => each j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at t
  linarith only [t,orbit,pay,bill,credit,mul_le_mul_of_nonneg_right small rp,
    mul_le_mul_of_nonneg_right thin ep,mul_le_mul_of_nonneg_right fee gp]

theorem classFractions (ι : Type*) [Fintype ι] (p : 0 < γ) :
    ∃ c η a : ℝ, 0 < c ∧ 0 < η ∧ 0 < a ∧ Fintype.card ι*c ≤ γ ∧
    Fintype.card ι*η ≤ 1/2 ∧ Fintype.card ι*a ≤ 1 := by
  let n := (Fintype.card ι : ℝ)
  have np : 0 ≤ n := Nat.cast_nonneg _
  have t (z : ℝ) (zp : 0 < z) : n*(z/(n+1)) ≤ z := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact ⟨γ/(n+1),(1/2)/(n+1),1/(n+1),by positivity,by positivity,by positivity,
    t _ p,t _ (by norm_num),t _ one_pos⟩

end SpatialBarrier.Network

end


/-! ### PhysicalPlans (Part19) -/


section

open Filter Topology Set Real Equiv
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}

theorem PatchData.lengthRate (d : PatchData N A F M m U β) :
    ∃ γ > (0:ℝ), ∀ y i, γ*d.length y i ≤ 1 := by
  let z := ∑ y, ∑ i, d.length y i
  have p (y) : 0 ≤ ∑ i, d.length y i := Finset.sum_nonneg fun i _ => (d.lp y i).le
  have h : 0 ≤ z := Finset.sum_nonneg fun y _ => p y
  refine ⟨1/(1+z),by positivity,?_⟩
  intro y i
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
  exact (Finset.single_le_sum (f := d.length y) (fun i _ => (d.lp y i).le)
    (Finset.mem_univ i)).trans ((Finset.single_le_sum (fun y _ => p y)
      (Finset.mem_univ y)).trans (le_add_of_nonneg_left zero_le_one))

omit [Fintype E] in
theorem markedSlots (N : Network S E) (e : Fin n ≃ ↥F) :
    ∃ I : Finset (Fin n), (∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I) ∧
      (∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val) := by
  classical
  exact ⟨Finset.univ.filter (fun i => ∃ j ∈ (e i).val, N.Marked A j.val),
    fun k => by simp,fun i h => (Finset.mem_filter.mp h).2⟩

theorem highTests (N : Network S E) (A : Finset S) :
    ∃ P : Finset (S → ℕ), (∀ y ∈ P, ∀ i, i ∉ A → y i = 0) ∧
      (∀ y ∈ P, 2 ≤ ∑ i ∈ A, y i) ∧ ∀ y : N.highClasses A, highRoot y ∈ P := by
  classical
  refine ⟨Finset.univ.image (fun y : N.highClasses A => highRoot y),?_,?_,
    fun y => Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact (highWitness y).choose_spec.1
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact (highWitness y).choose_spec.2.1

end SpatialBarrier.Network

end


/-! ### TrialBounds (Part19) -/


section

open Real Set Filter Topology SpatialBarrier.FinLaw
namespace SpatialBarrier.Network
open Selection
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q L M : S → ℝ} {d : ℕ}
    [Nonempty (Fin d)] {Q : Set (S → ℝ)} {n : ℕ} {e : Fin d ≃ ↥F} {I : Finset (Fin d)}
    {γ O P H B : ℝ}

theorem trialBounds
    (p : ∀ y : N.highClasses A,
      ∃ δ H₀ : ℝ, 0 < δ ∧ 1 ≤ H₀ ∧ N.ClassTrial A F q L M Q n e I γ O P H B δ H₀ y) :
    ∃ δ H₀ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ H₀ ∧
      ∀ y : N.highClasses A, N.ClassTrial A F q L M Q n e I γ O P H B δ H₀ y := by
  classical
  choose a b ap bp g using p
  obtain ⟨s,sp,z⟩ := Frame.commonSmall a ap
  let Z := 1+∑ j, b j
  have np (j) := zero_le_one.trans (bp j)
  refine ⟨min s 1,Z,lt_min sp one_pos,min_le_right _ _,
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => np j),?_⟩
  intro y D dp
  obtain ⟨k,K,h,l,t⟩ := g y D dp
  refine ⟨k,K,h,l,?_⟩
  intro W Z₀ ε R wp zp ep es
  obtain ⟨s',p',f⟩ := t W Z₀ ε R wp zp ep (es.trans ((min_le_left _ _).trans (z y).le))
  refine ⟨s',p',?_⟩
  intro u J T x hu up prim st jt tz rep size
  obtain ⟨w,m,mp,mt,cap,v⟩ := f u J T x hu up prim st jt tz rep size
  refine ⟨w,m,mp,mt,cap,v.imp (fun q => ?_) id⟩
  intro r he hi i
  obtain ⟨c,d,t⟩ := q r he hi i
  have le : b y ≤ Z := (Finset.single_le_sum (fun j _ => np j) (Finset.mem_univ y)).trans
    (le_add_of_nonneg_left zero_le_one)
  exact ⟨c,d,t.trans (mul_le_mul_of_nonneg_right le
    ((mul_nonneg (mul_nonneg dp prim.jp) prim.tp.le).trans c.le))⟩

end SpatialBarrier.Network

end

