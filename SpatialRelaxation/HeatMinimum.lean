module

public import SpatialRelaxation.HeatRestart
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Continuity and monotonicity of the minimum catalyst concentration. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

variable {L D γ t x : ℝ} {u ut ux uxx : ℝ → ℝ → ℝ}

noncomputable def spatialMin (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  sInf (u t '' Icc 0 L)

theorem spatialMin_attained (hl : 0 < L) (h : Classical L u ut ux uxx) (ht : 0 < t) :
    ∃ x ∈ Icc 0 L, u t x = spatialMin L u t :=
  (isCompact_Icc.image_of_continuousOn (continuous_slice h.cu ht)).sInf_mem
    ((nonempty_Icc.mpr hl.le).image _)

theorem spatialMin_le (hl : 0 < L) (h : Classical L u ut ux uxx)
    (ht : 0 < t) (hx : x ∈ Icc 0 L) : spatialMin L u t ≤ u t x :=
  ((isCompact_Icc.image_of_continuousOn (continuous_slice h.cu ht)).isLeast_sInf
    ((nonempty_Icc.mpr hl.le).image _)).2 (mem_image_of_mem _ hx)

theorem spatialMin_bounds (hl : 0 < L) (h : Classical L u ut ux uxx) (ht : 0 < t)
    {a b : ℝ} (bounds : ∀ x ∈ Icc 0 L, a ≤ u t x ∧ u t x ≤ b) :
    a ≤ spatialMin L u t ∧ spatialMin L u t ≤ b := by
  obtain ⟨x,hx,e⟩ := spatialMin_attained hl h ht
  rw [← e]
  exact bounds x hx

theorem spatialMin_continuous (hl : 0 < L) (h : Classical L u ut ux uxx) :
    ContinuousOn (spatialMin L u) (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε ep
  have tp : 0 < t := ht
  let J := Icc (t/2) (t+t/2)
  have sub : J ×ˢ Icc 0 L ⊆ Ioi (0:ℝ) ×ˢ Icc 0 L :=
    fun _ hz => ⟨lt_of_lt_of_le (half_pos tp) hz.1.1,hz.2⟩
  have un := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (h.cu.mono sub)
  obtain ⟨δ,dp,close⟩ := Metric.uniformContinuousOn_iff.mp un ε ep
  refine ⟨min δ (t/2),lt_min dp (half_pos tp),?_⟩
  intro s hs d
  obtain ⟨ne,step⟩ := lt_min_iff.mp d
  have tj : t ∈ J := ⟨by linarith,by linarith⟩
  have sj : s ∈ J := by
    rw [Real.dist_eq,abs_lt] at step
    exact ⟨by linarith,by linarith⟩
  have b (x) (hx : x ∈ Icc 0 L) : |u s x - u t x| < ε := by
    rw [← Real.dist_eq]
    exact close (s,x) ⟨sj,hx⟩ (t,x) ⟨tj,hx⟩
      (by simpa [Prod.dist_eq] using ne)
  obtain ⟨x,hx,ex⟩ := spatialMin_attained hl h hs
  obtain ⟨y,hy,ey⟩ := spatialMin_attained hl h ht
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [ex,(abs_lt.mp (b x hx)).1,spatialMin_le hl h ht hx]
  linarith only [ey,(abs_lt.mp (b y hy)).2,spatialMin_le hl h hs hy]

/-- The minimum on a positive-time slice is a spatially constant
subsolution for every later time because the reaction is nonnegative. -/
theorem spatialMin_monotone (hl : 0 < L) (hd : 0 ≤ D) (hg : 0 < γ)
    (h : Classical L u ut ux uxx)
    (box : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ∈ Icc (0:ℝ) 1)
    (logistic : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x - D*uxx t x = γ*u t x*(1-u t x)) :
    MonotoneOn (spatialMin L u) (Ioi 0) := by
  intro a ha b hb ab
  rcases ab.eq_or_lt with e|lt
  · rw [e]
  let m := spatialMin L u a
  have ord : (fun _ => m) ≤ᵐ[volume.restrict (Ioc 0 L)] u a :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      spatialMin_le hl h ha (Ioc_subset_Icc_self hx)
  have cmp : ∀ s, 0 < s → ∀ x ∈ Icc 0 L, m ≤ u (a+s) x := by
    refine heat_compare hl hd (le_refl 0) (classical_constant L m) (h.restart ha)
      (trace_constant L m) (h.restart_trace hl ha) ord ?_
    intro s sp x hx _
    have p := add_pos (show 0 < a from ha) sp
    simp only [Pi.zero_apply,mul_zero,sub_zero,zero_mul,logistic _ p x hx]
    exact sub_nonpos.mpr (mul_nonneg (mul_nonneg hg.le (box _ p x hx).1)
      (sub_nonneg.mpr (box _ p x hx).2))
  obtain ⟨x,hx,e⟩ := spatialMin_attained hl h hb
  rw [← e]
  simpa only [add_sub_cancel] using cmp (b-a) (sub_pos.mpr lt) x hx

end SpatialRDAttractor.Cycle

