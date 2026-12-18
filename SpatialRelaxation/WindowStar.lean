module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-! Finite star covers in Lipschitz graph charts. The finite subcover argument
is adapted from the Apache-2.0 companion Spatial.Part01. The local construction
uses a uniform interior cone instead of differentiating the graph. -/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- Lipschitz graph charts, with f equal to height minus graph height.
Translation by t times the transverse direction increases f by t. -/
def LipschitzBoundary (U : Set (Fin n → ℝ)) : Prop :=
  ∀ p ∈ frontier U, ∃ (u : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (K : ℝ≥0) (R : ℝ),
    0 < R ∧ LipschitzWith K f ∧ (∀ x t, f (x + t • u) = f x + t) ∧
    ∀ x ∈ ball p R, (x ∈ U ↔ 0 < f x)

namespace LipschitzBoundary

private theorem openJoin {B V : Set (Fin n → ℝ)} (hb : IsOpen B) (hv : IsOpen V) :
    IsOpen (convexJoin ℝ B V) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨x,hx,y,hy,a,b,ha,hb',sum,eq⟩ := mem_convexJoin.mp hz
  by_cases h : b = 0
  · have ha' : a = 1 := by simpa [h] using sum
    have e : x = z := by simpa [ha',h] using eq
    exact mem_of_superset (hb.mem_nhds (e ▸ hx : z ∈ B))
      (subset_convexJoin_left ⟨y,hy⟩)
  have ho : IsOpenMap (fun t : Fin n → ℝ => a • x + b • t) :=
    (isOpenMap_add_left _).comp (isOpenMap_smul₀ h)
  apply mem_of_superset ((ho V hv).mem_nhds ⟨y,hy,eq⟩)
  rintro _ ⟨t,ht,rfl⟩
  exact mem_convexJoin.mpr ⟨x,hx,t,ht,a,b,ha,hb',sum,rfl⟩

private theorem starJoin {B V : Set (Fin n → ℝ)} (hv : Convex ℝ V)
    (x) (hx : x ∈ convexJoin ℝ B V) (y) (hy : y ∈ V) :
    segment ℝ x y ⊆ convexJoin ℝ B V := by
  apply (segment_subset_convexJoin hx hy : segment ℝ x y ⊆ convexJoin ℝ (convexJoin ℝ B V) V).trans
  rw [convexJoin_assoc]
  exact convexJoin_mono_right (convexJoin_subset Subset.rfl Subset.rfl hv)

/-- For x near the graph and y near the displaced center, the error in
the segment's height relative to a pure translation is at most 2 K r t. -/
private theorem chartSegment {p u : Fin n → ℝ} {δ R r : ℝ} {K : ℝ≥0}
    {f : (Fin n → ℝ) → ℝ} (lip : LipschitzWith K f)
    (shift : ∀ x t, f (x + t • u) = f x + t)
    (chart : ∀ x ∈ ball p R, x ∈ U ↔ 0 < f x) (small : (K:ℝ) * (2*r) ≤ δ)
    {x y : Fin n → ℝ} (hx : x ∈ U ∩ ball p (min r R))
    (hy : y ∈ ball p R ∩ ball (p + δ • u) r) :
    segment ℝ x y ⊆ U := by
  intro z hz
  have xr : x ∈ ball p R := ball_subset_ball (min_le_right r R) hx.2
  apply (chart z ((convex_ball p R).segment_subset xr hy.1 hz)).mpr
  have hfx := (chart x xr).mp hx.1
  rw [segment_eq_image] at hz
  obtain ⟨t,⟨ht,_⟩,he⟩ := hz
  have dr : ‖(x-p) - (y-(p + δ • u))‖ ≤ 2*r := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith only [(mem_ball.mp hx.2).trans_le (min_le_left r R),mem_ball.mp hy.2]
  have diff : x + (t*δ) • u - z = t • ((x-p) - (y-(p + δ • u))) := by
    rw [← he]
    module
  have d := lip.dist_le_mul (x + (t*δ) • u) z
  rw [Real.dist_eq, dist_eq_norm, diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
    shift] at d
  have e := (le_abs_self _).trans d
  have b := mul_le_mul_of_nonneg_left dr (mul_nonneg K.coe_nonneg ht)
  linarith only [hfx, e, b, mul_le_mul_of_nonneg_left small ht]

private theorem localPatch (h : LipschitzBoundary U) (op : IsOpen U)
    (p : Fin n → ℝ) (hp : p ∈ closure U) :
    ∃ (r : ℝ) (s V : Set (Fin n → ℝ)), 0 < r ∧ U ∩ ball p r ⊆ s ∧
      IsOpen s ∧ s ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ s ∧
      ∀ x ∈ s, ∀ y ∈ V, segment ℝ x y ⊆ s := by
  by_cases inside : p ∈ U
  · obtain ⟨r,rp,b⟩ := Metric.isOpen_iff.mp op p inside
    exact ⟨r,ball p r,ball p r,rp,inter_subset_right,isOpen_ball,b,isOpen_ball,
      ⟨p,mem_ball_self rp⟩,Subset.rfl,fun _ hx _ hy => (convex_ball p r).segment_subset hx hy⟩
  obtain ⟨u,f,K,R,hR,lip,shift,chart⟩ := h p ⟨hp,fun j => inside (interior_subset j)⟩
  have hc : Continuous (fun t : ℝ => p + t • u) := by fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • u ∈ ball p R :=
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (isOpen_ball.mem_nhds (by simp [hR]))
  obtain ⟨δ,hδ,center⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and near).exists
  let r := δ / (2*((K:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have small : (K:ℝ)*(2*r) ≤ δ := by
    have e : r*(2*((K:ℝ)+1)) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [hr,e]
  let B := U ∩ ball p (min r R)
  let V := ball p R ∩ ball (p + δ • u) r
  have vn : V.Nonempty := ⟨_,center,mem_ball_self hr⟩
  have bn : B.Nonempty := by
    obtain ⟨x,hx,dist⟩ := Metric.mem_closure_iff.mp hp _ (lt_min hr hR)
    exact ⟨x,hx,mem_ball.mpr ((dist_comm x p).trans_lt dist)⟩
  refine ⟨min r R,convexJoin ℝ B V,V,lt_min hr hR,subset_convexJoin_left vn,
    openJoin (op.inter isOpen_ball) (isOpen_ball.inter isOpen_ball),?_,
    isOpen_ball.inter isOpen_ball,vn,subset_convexJoin_right bn,
    starJoin ((convex_ball _ _).inter (convex_ball _ _))⟩
  intro z hz
  obtain ⟨x,hx,y,hy,hz'⟩ := mem_convexJoin.mp hz
  exact chartSegment lip shift chart small hx hy hz'

/-- A bounded open Lipschitz domain admits a finite open cover by patches,
each star-shaped with respect to every point of a nonempty open core. -/
theorem starCover (h : LipschitzBoundary U) (op : IsOpen U) (bd : Bornology.IsBounded U) :
    ∃ (m : ℕ) (s V : Fin m → Set (Fin n → ℝ)), U = (⋃ i, s i) ∧
      ∀ i, IsOpen (s i) ∧ s i ⊆ U ∧ IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ s i ∧
      ∀ x ∈ s i, ∀ y ∈ V i, segment ℝ x y ⊆ s i := by
  classical
  choose r s V rp inc props using fun p : closure U => h.localPatch op p.val p.property
  let B := fun p : closure U => ball p.val (r p)
  have cov : closure U ⊆ ⋃ p, B p :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp ⟨x,hx⟩)⟩
  obtain ⟨t,cover⟩ := bd.isCompact_closure.elim_finite_subcover B (fun _ => isOpen_ball) cov
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨Fintype.card ↥t,fun i => s (e i).val,fun i => V (e i).val,?_,fun i => props _⟩
  refine Subset.antisymm ?_ (iUnion_subset fun i => (props (e i).val).2.1)
  intro x hx
  obtain ⟨p,q⟩ := mem_iUnion.mp (cover (subset_closure hx))
  obtain ⟨j,b⟩ := mem_iUnion.mp q
  refine mem_iUnion.mpr ⟨e.symm ⟨p,j⟩,inc _ ⟨hx,?_⟩⟩
  simpa only [e.apply_symm_apply] using b

end LipschitzBoundary
end SpatialRDAttractor.Entry

