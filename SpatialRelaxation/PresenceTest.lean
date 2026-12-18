module

public import SpatialRelaxation.ConePhi
public import SpatialRelaxation.PresenceLog

/-! Smooth ambient extensions for the presence test and its spatial factor. -/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
open EntropyCutoff

variable {S : Type*} [Fintype S] {q : S → ℝ} {H ε K δ : ℝ}

/-- A smooth global realization of the entropy cutoff on a neighborhood of the cone. -/
theorem compact_chi_test (hq : ∀ i, 0 < q i) (hh : 0 < H) (he : 0 < ε) :
    ∃ X : (S → ℝ) → ℝ, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
        X =ᶠ[𝓝 z] fun u => chi (shiftedH q u ε / H) := by
  let d := ε/2
  have hd : 0 < d := half_pos he
  let U := {u : S → ℝ | ∀ i, 0 < u i + d}
  have ho : IsOpen U := by
    rw [show U = ⋂ i, {u : S → ℝ | 0 < u i + d} from (ofPred_forall _)]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).add continuous_const)
  have hc : Ici 0 ⊆ U := fun _ hx i => add_pos_of_nonneg_of_pos (hx i) hd
  let f := fun x => chi (shiftedH q x d / H)
  have hf : ContDiffOn ℝ ∞ f U :=
    chi_smooth.comp_contDiffOn ((shiftedH_smooth hq).div_const _)
  obtain ⟨B, hB, hb⟩ := entropy_box hq (2 * H)
  have hz : ∀ x, 0 ≤ x → B < ‖x‖ → f x = 0 := by
    intro x hx h
    apply chi_zero
    rw [le_div_iff₀ hh]
    by_contra! hlt
    have hub := hb (fun i => x i + d) (fun i => add_nonneg (hx i) hd.le) hlt.le
    apply h.not_ge
    rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]
    exact (le_add_of_nonneg_right hd.le).trans (hub i)
  obtain ⟨ψ,hψ,hs,_,eq,_,_⟩ := compact_cone_test ho hc hf B hz
  let c : S → ℝ := fun _ => d
  refine ⟨fun u => ψ (u+c), hψ.comp (contDiff_id.add contDiff_const),
    hs.comp_homeomorph (Homeomorph.addRight c), ?_⟩
  intro z hz
  have pos : ∀ᶠ u in 𝓝 z, ∀ i, 0 < u i + d := by
    rw [eventually_all]
    exact fun i => (((continuous_apply i).add continuous_const).tendsto z).eventually
      (lt_mem_nhds (add_pos_of_nonneg_of_pos (hz i) hd))
  filter_upwards [pos] with u hu
  have hmem : u+c ∈ Ici 0 := fun i => (hu i).le
  have shift : shiftedH q (u+c) d = shiftedH q u ε := by
    unfold shiftedH
    congr 1
    funext i
    simp only [Pi.add_apply,c,d]
    ring
  change ψ (u+c) = _
  rw [eq hmem]
  simp only [f,shift]

/-- For a compact cutoff X the product with the logarithmic factor has a
compact smooth extension. Apply this to X and X² separately. -/
theorem compact_log_test {X : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ X)
    (kg : HasCompactSupport X) (i : S) (K : ℝ) (hd : 0 < δ) :
    ∃ g : (S → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ z : S → ℝ, (∀ j, 0 ≤ z j) →
        g =ᶠ[𝓝 z] fun u => X u * logPresence K δ (u i) := by
  let d : S → ℝ := fun _ => δ/2
  let U := {u : S → ℝ | 0 < (u-d) i + δ}
  have ho : IsOpen U := isOpen_lt continuous_const
    (show Continuous (fun u : S → ℝ => (u-d) i + δ) by fun_prop)
  have hc : Ici 0 ⊆ U := by
    intro u hu
    change 0 < u i - δ/2 + δ
    linarith [show 0 ≤ u i from hu i]
  let f := fun u => X (u-d) * logPresence K δ ((u-d) i)
  have hf : ContDiffOn ℝ ∞ f U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact (sm.comp (contDiff_id.sub contDiff_const)).contDiffAt.mul
      ((logPresence_smooth K hd hx).comp x
        ((contDiffAt_apply ℝ (fun _ : S => ℝ) i (x-d)).comp x
          (contDiffAt_id.sub contDiffAt_const)))
  have hs : HasCompactSupport (fun u => X (u-d)) :=
    kg.comp_homeomorph (Homeomorph.subRight d)
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hz : ∀ x, 0 ≤ x → B < ‖x‖ → f x = 0 := by
    intro x _ h
    apply mul_eq_zero_of_left
    apply image_eq_zero_of_notMem_tsupport (f := fun u => X (u-d))
    intro hx
    exact h.not_ge (by simpa [Metric.mem_closedBall] using hB hx)
  obtain ⟨ψ,hψ,hk,_,eq,_,_⟩ := compact_cone_test ho hc hf B hz
  refine ⟨fun u => ψ (u+d), hψ.comp (contDiff_id.add contDiff_const),
    hk.comp_homeomorph (Homeomorph.addRight d), ?_⟩
  intro z h
  have pos : ∀ᶠ u in 𝓝 z, ∀ j, 0 < u j + d j := by
    rw [eventually_all]
    exact fun j => (((continuous_apply j).add continuous_const).tendsto z).eventually
      (lt_mem_nhds (add_pos_of_nonneg_of_pos (h j) (half_pos hd)))
  filter_upwards [pos] with u hu
  have hx : u+d ∈ Ici 0 := fun j => (hu j).le
  change ψ (u+d) = _
  rw [eq hx]
  simp only [f,add_sub_cancel_right]

end SpatialRDAttractor.Entry
