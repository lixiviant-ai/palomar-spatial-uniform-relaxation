module

public import SpatialRelaxation.HomogeneousClip
public import SpatialRelaxation.HomogeneousEntropy

@[expose] public section

open Real Set Filter Topology
namespace SpatialRDAttractor.Network

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q m : S → ℝ} {u : ℝ → S → ℝ} {B : ℝ}

/-- At a zero concentration every consuming arrow has zero rate. -/
theorem field_inward (N : Network S E) {x : S → ℝ} (nn : ∀ i, 0 ≤ x i)
    {i : S} (z : x i = 0) : 0 ≤ N.field x i := by
  unfold field flux monomial
  refine Finset.sum_nonneg fun e _ => ?_
  by_cases he : N.src e i = 0
  · rw [he,Nat.cast_zero,sub_zero]
    exact mul_nonneg (mul_nonneg (N.positive _).le
      (Finset.prod_nonneg fun j _ => pow_nonneg (nn j) _)) (by positivity)
  have h : ∏ j, x j ^ N.src e j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [z,zero_pow he])
  rw [h,mul_zero,zero_mul]

private theorem clipped_nonneg (bp : 1 ≤ B) (init : ∀ i, 0 ≤ u 0 i)
    (ode : ∀ t, HasDerivAt u (N.field (clip B (u t))) t) :
    ∀ t ≥ (0:ℝ), ∀ i, 0 ≤ u t i := by
  intro t pt i
  let v := fun s => u s i
  have c : Continuous v := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_pi.mp (ode s) i).continuousAt
  let D := Icc 0 t ∩ {s | 0 ≤ v s}
  have k : IsCompact D := isCompact_Icc.inter_right (isClosed_le continuous_const c)
  obtain ⟨s,hs,maxs⟩ := k.exists_isMaxOn ⟨0,⟨le_rfl,pt⟩,init i⟩ continuousOn_id
  have der : MonotoneOn v (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) c.continuousOn
      (fun r _ => (hasDerivAt_pi.mp (ode r) i).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    have neg : v r < 0 := lt_of_not_ge fun h =>
      hr.1.not_ge (maxs (show r ∈ D from ⟨⟨hs.1.1.trans hr.1.le,hr.2.le⟩,h⟩))
    change deriv (fun s => u s i) r ≥ 0
    rw [(hasDerivAt_pi.mp (ode r) i).deriv]
    have b := zero_le_one.trans bp
    exact N.field_inward (x := clip B (u r)) (fun _ => le_min b (le_max_left _ _))
      (by unfold clip; rw [max_eq_left neg.le,min_eq_right b])
  exact le_trans hs.2 (der ⟨le_rfl,hs.1.2⟩ ⟨hs.1.2,le_rfl⟩ hs.1.2)

/-- Global nonnegative trajectory, including initial states on arbitrary
boundary faces. The entropy comparison is needed only up to a first
possible crossing of a strictly larger entropy level. -/
theorem global_reaction (hq : N.Balanced q) (hm : ∀ i, 0 ≤ m i) :
    ∃ u : ℝ → S → ℝ, u 0 = m ∧ Continuous u ∧
      (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ u t i) ∧
      (∀ t ≥ (0:ℝ), HasDerivAt u (N.field (u t)) t) ∧
      ∀ t ≥ (0:ℝ), entropy q (u t) ≤ entropy q m := by
  let L := entropy q m + 1
  obtain ⟨B,bp,box⟩ := entropy_box hq.1 L
  obtain ⟨u,init,ode⟩ := N.clipped_flow bp m
  have ct : Continuous u := continuous_iff_continuousAt.mpr fun t => (ode t).continuousAt
  have nn := clipped_nonneg bp (by rw [init]; exact hm) ode
  let H := fun t => entropy q (u t)
  have ch : Continuous H := (continuous_entropy hq.1).comp ct
  have start : H 0 < L := by unfold H L; rw [init]; exact lt_add_one _
  have free (t) (ht : 0 ≤ t) (small : H t ≤ L) : HasDerivAt u (N.field (u t)) t := by
    have e : clip B (u t) = u t := funext fun i => by
      unfold clip
      rw [max_eq_right (nn t ht i),min_eq_right (box _ (nn t ht) small i)]
    simpa only [e] using ode t
  have compare (T) (ht : 0 ≤ T) (small : ∀ t ∈ Icc 0 T, H t ≤ L) : H T ≤ H 0 :=
    ode_entropy hq ht (fun t h => nn t h.1)
      (fun t h => box _ (nn t h.1) (small t h)) (fun t h => free t h.1 (small t h))
  have safe (T) (ht : 0 ≤ T) : H T < L := by
    by_contra! high
    let D := Icc 0 T ∩ H ⁻¹' {L}
    have k : IsCompact D := isCompact_Icc.inter_right (isClosed_singleton.preimage ch)
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc ht ch.continuousOn ⟨start.le,high⟩
    obtain ⟨s,hs,minS⟩ := k.exists_isMinOn ⟨r,hr,eq⟩ continuousOn_id
    have se : H s = L := hs.2
    refine start.not_ge (se.ge.trans (compare s hs.1.1 ?_))
    intro t h
    by_contra! gt
    obtain ⟨v,hv,ev⟩ := intermediate_value_Icc h.1 ch.continuousOn ⟨start.le,gt.le⟩
    have vs : s ≤ v := minS (show v ∈ D from ⟨⟨hv.1,hv.2.trans (h.2.trans hs.1.2)⟩,ev⟩)
    exact gt.ne (ev.symm.trans (congrArg H (hv.2.antisymm (h.2.trans vs))))
  refine ⟨u,init,ct,nn,fun t ht => free t ht (safe t ht).le,?_⟩
  intro t ht
  exact (compare t ht (fun r hr => (safe r hr.1).le)).trans_eq (congrArg (entropy q) init)

end SpatialRDAttractor.Network
