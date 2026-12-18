module

public import SpatialRelaxation.LocalCaps
public import SpatialRelaxation.FlowExclude
public import SpatialRelaxation.FlowTrace
public import SpatialRelaxation.FlowTube

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

variable {γ : ℝ}

/-- It suffices to construct caps for a face witnessed by a compatible
edge-equal point. The resident lower bound can be arbitrarily small. -/
def Barrier (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ) (lo hi B : ℝ) : Prop :=
  ∀ (Z : Finset S), Z.Nonempty → ∀ z : S → ℝ, (∀ i ∈ Z, z i = 0) →
    (∀ i ∉ Z, 0 < z i) → N.SameClass z q → N.EdgeEqual z q →
    ∀ δ : ℝ, 0 < δ → Nonempty (LocalCaps U N q lo hi B Z δ)

/-- Sufficiency at regular times, conditional only on the local analytic
cap construction. No bound on an entire compatibility class is used. -/
theorem uniform_of_barrier (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ)
    (caps : Barrier U N q lo hi B) : UniformAE U N q lo hi B γ := by
  let _ := domainProbability op bd conn.nonempty
  by_contra bad
  obtain ⟨h⟩ := failure_of_not_uniform op bd conn lip hq hl hh hb hg bad
  obtain ⟨z,hz,Z,ne,zero,pos,δ,dp,res,M,floor⟩ := h.face op bd conn lip hq hl
  have state := (h.realize op bd conn lip hq hl hz).1
  obtain ⟨p⟩ := caps Z ne z zero pos state.2.2.1 state.2.2.2.1 δ dp
  let r := min δ p.s / 2
  have rp : 0 < r := half_pos (lt_min dp p.sp)
  have rd : r < δ := (half_lt_self (lt_min dp p.sp)).trans_le (min_le_left _ _)
  have rs : r < p.s := (half_lt_self (lt_min dp p.sp)).trans_le (min_le_right _ _)
  have box (y) (mem : y ∈ h.limits) (st : BoundaryState N q B h.ε y)
      (low : (∑ i ∈ Z, y i) ≤ r) : Box q B Z δ p.s y :=
    ⟨fun i => ⟨st.1 i,st.2.1 i⟩,res y mem (low.trans_lt rd),low.trans_lt rs⟩
  choose Q full pay using fun j => p.budget (h.g j) (h.D j) (h.ad j) (h.reg j).toEnergyTimes
  obtain ⟨x,R,cx,dense,rr,link⟩ := h.trace hq Z Q full
  let G := fun e j t => p.G e ((h.g j).u t)
  let L := max M (Fintype.card S + 1)
  refine h.exclude op bd conn lip hq hl Z hz zero x R G cx dense rr
    (fun j t rt tp => ⟨(link j t rt tp).1,(link j t rt tp).2.2⟩)
    (half_pos rp) (half_lt_self rp) p.cp L ?_ ?_ ?_ ?_
  · intro j e c b rc rb vc vb lc cb stay
    have qc := (link j c rc ((h.reg j).positive c vc.1)).2.1
    have qb := (link j b rb ((h.reg j).positive b vb.1)).2.1
    refine pay j e c b qc qb vc.1 vb.1 cb ?_ ?_
    · intro t dt it
      apply h.positive_ae j dt
      have card : Fintype.card S + 1 ≤ L := le_max_right _ _
      exact (show (Fintype.card S:ℝ)+1 ≤ (L:ℝ) by exact_mod_cast card).trans (lc.trans it.1)
    · have agree : ∀ᵐ t : ℝ, 0 < t → x j t = ∑ i ∈ Z, h.mean j t i := by
        filter_upwards [rr j] with t rt tp
        exact (link j t (rt tp) tp).2.2
      have mc := (Nat.cast_le.mpr (show M ≤ L from le_max_left _ _)).trans lc
      filter_upwards [h.tube op bd conn hq floor rd.le mc vb.2 agree stay] with t ht it
      exact ⟨(ht it).1,(ht it).2.1,(ht it).2.2.trans rs⟩
  · apply h.strip_gap op bd conn lip hq hl Z (r/2) r (G 0)
    intro y mem st strip s a va lim
    obtain ⟨_,positive,cont⟩ := p.endpoint 0 y (box y mem st strip.2) st.2.2.1 st.2.2.2.1
    exact ⟨_,positive ((half_pos rp).trans_le strip.1),
      cont (fun j => (h.g (s j)).u (a j)) (fun j => h.slice hq (va j)) lim⟩
  · refine h.common_cap op bd conn lip hq hl Z (r/2) p.P p.mp
      (fun y mem st low => p.near y (box y mem st (low.trans (half_lt_self rp).le)))
      p.k G (fun e j t => p.main e ((h.g j).u t)) ?_
    intro d dpos
    obtain ⟨e,he⟩ := p.plateau d dpos
    exact ⟨e,fun j t vt => he _ (h.slice hq vt)⟩
  · intro e s a va lim
    have zz := Finset.sum_eq_zero zero
    obtain ⟨van,_,cont⟩ := p.endpoint e z (box z hz state (zz.le.trans rp.le))
      state.2.2.1 state.2.2.2.1
    rw [← van zz]
    exact cont (fun j => (h.g (s j)).u (a j)) (fun j => h.slice hq (va j)) lim

end SpatialFlow
end SpatialRDAttractor.Entry
