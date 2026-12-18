module

public import SpatialRelaxation.SelectorPrimary

/- The finite plan assembly adapts Spatial.Parts 17–18 of spatial-global-attractor
(Apache-2.0). The cutoff and correction thresholds are synchronized at a
single sufficiently large price. -/

@[expose] public section

open Filter Topology Set
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame SpatialBarrier.Network

universe us
variable {S : Type us} {E : Type*} [Fintype S] [DecidableEq S] [Fintype E]
    {N : Network S E} {q M : S → ℝ} {A : Finset S} {κ : ℝ}

/-- The upper cutoff has to clear only the local mean bound. The network
may have unbounded compatibility classes. -/
theorem ScaledPlans.faceRate (plans : ScaledPlans N) (h : N.Balanced q)
    (ne : A.Nonempty) (cut : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (kp : 0 < κ) (mp : ∀ i, 0 < M i) (ub : ∀ i, 1/(2*κ) < M i) :
    ∃ F : Finset (Finset A), terminalFamily (departureSupport (N.departure A)) F ∧
    ∃ Y : A → F → ℕ, (∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a)) ∧
    ∃ p : ∀ k : F, E → k.val, (∀ k : F, N.Picks A k.val (p k)) ∧
    ∃ (r : ∀ k : F, k.val) (n : ℕ) (e : Fin n ≃ ↥F), 0 < n ∧
    ∃ (m : ℕ) (β : Type us) (_ : Fintype β)
      (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β),
    ∃ (K B P : ℝ) (kp : 0 < K) (big : K < B) (pp : 0 < P)
      (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (L R H Z J : ℝ),
      ValidPrice G L R H Z ∧ G 0 = 0 ∧ 0 ≤ H ∧ 1 ≤ J ∧
      ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
        RatePlan C e p r kp big pp G I J a q := by
  classical
  obtain ⟨F,fn,fam,Y,c,leaf,ypos⟩ := N.facePacking A ne cut
  obtain ⟨p,pk,⟨r⟩⟩ := groupChoices fam
  let n := Fintype.card ↥F
  let e : Fin n ≃ ↥F := (Fintype.equivFin ↥F).symm
  have : Nonempty ↥F := by obtain ⟨k,hk⟩ := fn; exact ⟨⟨k,hk⟩⟩
  have np : 0 < n := Fintype.card_pos
  obtain ⟨m,offer⟩ := plans q h A ne cut κ kp M mp F fn fam Y c leaf ypos p pk r n e np
  obtain ⟨β,inst,non,⟨C⟩⟩ := nonemptyPatches c mp kp m
  have ev := (eventually_ge_atTop (1:ℝ)).and
    ((Network.physicalCorrection ne fam c cut h kp mp m).and
      (Network.plateauCorrection ne fam c cut h kp mp m))
  obtain ⟨J,⟨K,B,P,a,b,y,G,I,L,R,H,Z,g,gz,hp,plan⟩,jp,
    ⟨_,_,_,_,s,sp,ex⟩,_,_,_,_,V,pV,t,tp,px⟩ := ((offer β inst non C).and_eventually ev).exists
  let v := fun _ : Fin n => (n:ℝ)⁻¹
  have vp : ∀ i, 0 ≤ v i := fun _ => by unfold v; positivity
  have mass : ∑ i, v i = 1 := by
    unfold v
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  let k : Fin n := ⟨0,np⟩
  have : Nonempty (Fin n) := ⟨k⟩
  have reg := C.ready e p r a b y (fun _ => 1) fam c pk
    (fun _ h => residentBoxPos kp h) (fun _ h i _ => h.2 i)
    (fun _ _ => ⟨zero_le_one,le_rfl,contDiffAt_const⟩)
  refine ⟨F,fam,Y,c,p,pk,r,n,e,np,m,β,inst,C,K,B,P,a,b,y,G,I,L,R,H,Z,J,g,gz,hp,jp,v,vp,mass,
    PlateauPlan.toRatePlan C e p r a b y G I J v h vp mass fam c pk kp g k hp
      ⟨s,sp,fun t ts χ x => (ex t ts χ x).2⟩ ub ?_⟩
  refine PrimaryPlan.toPlateauPlan C e p r a b y G I J h ne fam pk kp g hp k
    (fun _ => Classical.choice non) vp mass reg ?_ ⟨V,pV,t,tp,fun u up pl i => (px n u up pl i).2⟩
    (ScaledPlan.primary C e p r a b y G I J h ne plan)
  intro ρ rp W _ B₀ _ T D dp
  exact C.sampleBudget e p r a b y c h fam cut pk g I κ W B₀ T rp dp (by simp)

end SpatialBarrier.Entry
