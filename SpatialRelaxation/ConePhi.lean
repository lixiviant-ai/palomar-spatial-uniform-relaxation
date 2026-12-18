module

public import SpatialRelaxation.ConeTest
public import SpatialRelaxation.EntropyPhi
public import SpatialRelaxation.TensorRateCore

/-! Concentration tests for the entropy inequality. Translating the cone
by half the shift ensures agreement in an ambient neighborhood of each
nonnegative state, including states with zero coordinates. -/

@[expose] public section

open Real Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor

namespace EntropyCutoff

/-- Value of the cutoff primitive after its derivative has switched off. -/
noncomputable def plateau (M : ℝ) := phi M (exp (exp (1 + L M)))

theorem phi_plateau {M s : ℝ} (hm : 0 < M) (hs : exp (exp (1 + L M)) ≤ s) :
    phi M s = plateau M := by
  let B := exp (exp (1 + L M))
  have hc := (slope_smooth hm).continuous
  have hz : (∫ x in B..s, slope M x) = 0 := by
    calc
      _ = ∫ _x in B..s, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hs]
        intro x hx
        rw [← phi_deriv hm, phi_deriv_zero hm hx.1]
      _ = 0 := by simp
  unfold plateau phi
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 B) (hc.intervalIntegrable B s), hz, add_zero]

end EntropyCutoff

namespace Entry

open EntropyCutoff

variable {S : Type*} [Fintype S] {q : S → ℝ} {M ε : ℝ}

theorem shiftedH_smooth (hq : ∀ i, 0 < q i) :
    ContDiffOn ℝ ∞ (fun u => shiftedH q u ε) {u | ∀ i, 0 < u i + ε} := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  unfold shiftedH entropy rel
  apply ContDiffAt.sum
  intro i _
  have hi : ContDiffAt ℝ ∞ (fun u : S → ℝ => u i + ε) x :=
    (contDiffAt_apply ℝ (fun _ : S => ℝ) i x).add contDiffAt_const
  exact ((hi.mul ((hi.div_const _).log (div_pos (hx i) (hq i)).ne')).sub hi).add
    contDiffAt_const

/-- The compactly supported part of the primitive agrees locally on all
faces of the cone with the explicit shifted entropy minus its plateau. -/
theorem compact_phi_test (hq : ∀ i, 0 < q i) (hm : 0 < M) (he : 0 < ε) :
    ∃ g : (S → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
        g =ᶠ[𝓝 z] fun u => phi M (shiftedH q u ε) - plateau M := by
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  let U := {u : S → ℝ | ∀ i, 0 < u i + δ}
  have ho : IsOpen U := by
    rw [show U = ⋂ i, {u : S → ℝ | 0 < u i + δ} from (ofPred_forall _)]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).add continuous_const)
  have hc : Ici 0 ⊆ U := fun _ hx i => add_pos_of_nonneg_of_pos (hx i) hd
  let f := fun x => phi M (shiftedH q x δ) - plateau M
  have hf : ContDiffOn ℝ ∞ f U :=
    ((phi_smooth hm).comp_contDiffOn (shiftedH_smooth hq)).sub contDiffOn_const
  obtain ⟨B, hB, hb⟩ := entropy_box hq (exp (exp (1 + L M)))
  have hz : ∀ x, 0 ≤ x → B < ‖x‖ → f x = 0 := by
    intro x hx h
    apply sub_eq_zero.mpr
    apply phi_plateau hm
    by_contra! hlt
    have hub := hb (fun i => x i + δ) (fun i => add_nonneg (hx i) hd.le) hlt.le
    apply h.not_ge
    rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]
    exact (le_add_of_nonneg_right hd.le).trans (hub i)
  obtain ⟨ψ, hψ, hs, _, hψf, _, _⟩ := compact_cone_test ho hc hf B hz
  let d : S → ℝ := fun _ => δ
  refine ⟨fun u => ψ (u+d), hψ.comp (contDiff_id.add contDiff_const),
    hs.comp_homeomorph (Homeomorph.addRight d), ?_⟩
  intro z hz
  have hpos : ∀ᶠ u in 𝓝 z, ∀ i, 0 < u i + δ := by
    rw [eventually_all]
    exact fun i => (((continuous_apply i).add continuous_const).tendsto z).eventually
      (lt_mem_nhds (add_pos_of_nonneg_of_pos (hz i) hd))
  filter_upwards [hpos] with u hu
  have hmem : u+d ∈ Ici 0 := fun i => (hu i).le
  have hshift : shiftedH q (u+d) δ = shiftedH q u ε := by
    unfold shiftedH
    congr 1
    funext i
    simp only [Pi.add_apply, d, δ]
    ring
  change ψ (u+d) = _
  rw [hψf hmem]
  simp only [f, hshift]

/-- An admissible entropy test for the weak identity with the local
agreement required by the first and second derivative formulas. -/
theorem exists_phi_test (hq : ∀ i, 0 < q i) (hm : 0 < M) (he : 0 < ε) :
    ∃ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport (fderiv ℝ ψ) ∧
      ∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
        ψ =ᶠ[𝓝 z] fun u => phi M (shiftedH q u ε) := by
  obtain ⟨g, hg, hs, heq⟩ := compact_phi_test hq hm he
  refine ⟨fun u => g u + plateau M, hg.add contDiff_const, ?_, ?_⟩
  · have hder : fderiv ℝ (fun u => g u + plateau M) = fderiv ℝ g := by
      funext x
      exact fderiv_add_const _
    rw [hder]
    exact hs.fderiv ℝ
  · intro z hz
    filter_upwards [heq z hz] with u hu
    exact (congrArg (fun v => v + plateau M) hu).trans (sub_add_cancel _ _)

end Entry
end SpatialRDAttractor

