module

public import SpatialRelaxation.SelectorLocal
public import SpatialRelaxation.SelectorReduction
public import SpatialRelaxation.SelectorScaled
public import SpatialRelaxation.SelectorFaceRate

@[expose] public section

open MeasureTheory Filter Topology Set
open SpatialBarrier.Entry SpatialBarrier.Network

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {S E : Type*} [Fintype S] [Fintype E] {n : ℕ}
    {U : Set (Fin n → ℝ)} {N : SpatialRDAttractor.Network S E} {q : S → ℝ}
    {lo hi B γ : ℝ}

/-- The local barrier on a bounded entropy sublevel. The upper bound
on the means is fixed by that sublevel alone. -/
theorem spatial_barrier (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) :
    Barrier U N q lo hi B := by
  classical
  let _ := domainProbability op bd conn.nonempty
  apply barrier_of_small hq
  intro A ne edges κ kp ceil
  let M := fun _ : S => 1/(2*κ)+1
  have mp (i) : 0 < M i := by unfold M; positivity
  have ub (i) : 1/(2*κ) < M i := lt_add_one _
  have high (i) : meanCeiling q B < M i := ceil.trans_lt (ub i)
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
    RatePlan.tensorBudget C e p r x b y G I J a hq ap mass ne fam c pk kp g gz j hp
      op bd conn lip hl hh ceil pl z zp
  have sub : selectionDomain (n := k) A (residentBox A M κ) s ⊆
      selectionDomain A (residentBox A M κ) z :=
    fun _ h i => ⟨(h i).1,(h i).2.1,(h i).2.2.trans sz⟩
  exact pr.localCaps cut hq edges fam c pk rfl high kp sp G gz I J jp
    (fun i => ⟨(env i).1.mono sub,fun v hv => (env i).2 v (sub hv)⟩)
    j a mass tp ep wp pay

/-- Uniform relaxation on the common regular-time sets of the admitted
flows, without any additional barrier or compact-class hypothesis. -/
theorem uniform_regular (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ) :
    UniformAE U N q lo hi B γ :=
  uniform_of_barrier op bd conn lip hq hl hh hb hg (spatial_barrier op bd conn lip hq hl hh)

end SpatialRDAttractor.Entry.SpatialFlow
