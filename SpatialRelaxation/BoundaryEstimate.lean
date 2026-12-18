module

public import SpatialRelaxation.SelectorReal
public import SpatialRelaxation.SelectorReduction
public import SpatialRelaxation.SelectorScaled
public import SpatialRelaxation.SelectorFaceRate

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Classical
open SpatialBarrier SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.Network

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {S E : Type*} [Fintype S] [Fintype E] {n : ℕ}
    {U : Set (Fin n → ℝ)} {N : SpatialRDAttractor.Network S E} {q : S → ℝ}
    {lo hi B κ : ℝ}

/-- The local boundary estimate with a prescribed mean ceiling. Neither
the family of caps nor its budget constant depends on an entropy cap.
Only the incidence condition on the zero set of the witness is used. -/
theorem boundary_estimate (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi)
    (A : Finset S) (ne : A.Nonempty) {z : S → ℝ}
    (zeros : ∀ i, i ∈ A ↔ z i = 0) (eq : N.EdgeEqual z q)
    (bp : 0 < B) (kp : 0 < κ) (le : 2*κ ≤ 1/(B+1)) :
    ∃ F : Finset (Finset A), terminalFamily (departureSupport (N.selector.departure A)) F ∧
    ∃ Y : A → F → ℕ, (∀ a, Completion (donorSteps (N.selector.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a)) ∧
    ∃ caps : RealCaps U N q lo hi B A κ, caps.k = F.card := by
  classical
  let _ := domainProbability op bd conn.nonempty
  have edges (e) : touches A (N.src e) ↔ touches A (N.dst e) := by
    rw [← zeroActivity q z hq.1 A zeros,← zeroActivity q z hq.1 A zeros]
    exact ⟨fun he => (eq e).symm.trans he,fun he => (eq e).trans he⟩
  have ceil : B ≤ 1/(2*κ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*κ)).mpr
    linarith only [(le_div_iff₀ (by positivity : 0 < B+1)).mp le,kp]
  let M := fun _ : S => 1/(2*κ)+1
  have mp (i) : 0 < M i := by unfold M; positivity
  have ub (i) : 1/(2*κ) < M i := lt_add_one _
  have high (i) : B < M i := ceil.trans_lt (ub i)
  obtain ⟨F,fam,Y,c,p,pk,r,k,e,np,m,β,inst,C,K,B₁,P,x,b,y,G,I,L,R,H,Z,J,
    g,gz,hp,jp,a,ap,mass,pl⟩ :=
    (scaledFaces N.selector).faceRate hq ne edges kp mp ub
  let j : Fin k := ⟨0,np⟩
  have reg := C.ready e p r x b y (fun _ => 1) fam c pk
    (fun _ h => residentBoxPos kp h) (fun _ h i _ => h.2 i)
    (fun _ _ => ⟨zero_le_one,le_rfl,contDiffAt_const⟩)
  obtain ⟨z,zp,env⟩ := reg.envelope fam pk isCompact_Icc (fun _ h => residentBoxPos kp h)
    g gz I j hp (C.kpos e x b y)
  obtain ⟨s,sp,sz,_,χ,cut,pr,t,tp,ε,ep,W,wp,pay⟩ :=
    RatePlan.tensorBudgetTube C e p r x b y G I J a hq ap mass ne fam c pk kp g gz j hp
      op bd conn lip hl hh ceil pl z zp
  have sub : selectionDomain (n := k) A (residentBox A M κ) s ⊆
      selectionDomain A (residentBox A M κ) z :=
    fun _ h i => ⟨(h i).1,(h i).2.1,(h i).2.2.trans sz⟩
  obtain ⟨caps,ck⟩ := pr.realCaps op bd conn hh cut hq edges fam c pk rfl high kp sp G gz I J jp
    (fun i => ⟨(env i).1.mono sub,fun v hv => (env i).2 v (sub hv)⟩)
    j a mass tp ep wp pay
  exact ⟨F,fam,Y,c,caps,ck.trans (by simpa using Fintype.card_congr e)⟩

end SpatialRDAttractor.Entry.SpatialFlow

