module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Compact extensions of concentration tests on the closed orthant.
Equality on the cone suffices for equality of ambient derivatives because the
cone is convex with nonempty interior, even at boundary points. -/

@[expose] public section

open Set Filter Topology Function Metric
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S]

/-- The closed cone determines the ambient derivative uniquely at every point. -/
theorem cone_unique : UniqueDiffOn ℝ (Ici (0 : S → ℝ)) := by
  apply uniqueDiffOn_convex (convex_Ici _)
  refine ⟨fun _ => 1, mem_interior_iff_mem_nhds.mpr ?_⟩
  have h : ∀ᶠ x : S → ℝ in 𝓝 (fun _ => 1), ∀ i, 0 < x i := by
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).tendsto _).eventually (lt_mem_nhds zero_lt_one)
  exact h.mono fun x hx i => (hx i).le

private theorem cone_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (S → ℝ) → F} (he : EqOn f g (Ici 0))
    (hf : ∀ x, 0 ≤ x → DifferentiableAt ℝ f x)
    (hg : ∀ x, 0 ≤ x → DifferentiableAt ℝ g x) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) (Ici 0) := by
  intro x hx
  rw [← (hf x hx).fderivWithin (cone_unique x hx),
    ← (hg x hx).fderivWithin (cone_unique x hx)]
  exact fderivWithin_congr' he hx

/-- A compact smooth test agrees with φ through order two on the cone.
Only φ itself need vanish outside the box on the cone. No condition is
imposed on its values beyond the cone, nor on derivatives near the box. -/
theorem compact_cone_test {φ : (S → ℝ) → ℝ} {U : Set (S → ℝ)}
    (hU : IsOpen U) (hc : Ici 0 ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (B : ℝ) (hz : ∀ x, 0 ≤ x → B < ‖x‖ → φ x = 0) :
    ∃ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      HasCompactSupport (fderiv ℝ ψ) ∧ EqOn ψ φ (Ici 0) ∧
      EqOn (fderiv ℝ ψ) (fderiv ℝ φ) (Ici 0) ∧
      EqOn (fderiv ℝ (fderiv ℝ ψ)) (fderiv ℝ (fderiv ℝ φ)) (Ici 0) := by
  let K := Ici (0 : S → ℝ) ∩ closedBall 0 B
  have hK : IsClosed K := isClosed_Ici.inter isClosed_closedBall
  have hsub : K ⊆ U ∩ ball 0 (B+1) := fun _ hx =>
    ⟨hc hx.1, closedBall_subset_ball (lt_add_one B) hx.2⟩
  obtain ⟨V, hV, hKV, hcl⟩ := normal_exists_closure_subset hK (hU.inter isOpen_ball) hsub
  obtain ⟨χ, hχ, _, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK hKV
  let ψ := fun x => χ x * φ x
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closure V
    · exact hχ.contDiffAt.mul (hφ.contDiffAt (hU.mem_nhds (hcl hx).1))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hzero : χ y = 0 := notMem_support.mp (by rw [hs]; exact fun h => hy (subset_closure h))
      simp [ψ, hzero]
  have hcomp : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (B+1))
    intro x hx
    have hx' : x ∈ support χ := left_ne_zero_of_mul (show χ x * φ x ≠ 0 from hx)
    rw [hs] at hx'
    exact ball_subset_closedBall (hcl (subset_closure hx')).2
  have he : EqOn ψ φ (Ici 0) := by
    intro x hx
    by_cases h : ‖x‖ ≤ B
    · have hmem : x ∈ K := ⟨hx, mem_closedBall_zero_iff.mpr h⟩
      simp [ψ, (hone x).mp hmem]
    · simp [ψ, hz x hx (lt_of_not_ge h)]
  have hf (x) (hx : 0 ≤ x) : ContDiffAt ℝ ∞ φ x :=
    hφ.contDiffAt (hU.mem_nhds (hc hx))
  have hd := cone_eq_fderiv he (fun _ _ => hψ.contDiffAt.differentiableAt (by simp))
    (fun x hx => (hf x hx).differentiableAt (by simp))
  refine ⟨ψ, hψ, hcomp, hcomp.fderiv ℝ, he, hd, cone_eq_fderiv hd ?_ ?_⟩
  · intro x _
    exact (hψ.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  · intro x hx
    exact ((hf x hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero


/-- An eventual constant may be restored after cutting off the test.
The derivative remains compactly supported, as required by WeakIdentity. -/
theorem constant_cone_test {φ : (S → ℝ) → ℝ} {U : Set (S → ℝ)}
    (hU : IsOpen U) (hc : Ici 0 ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (B c : ℝ) (hz : ∀ x, 0 ≤ x → (∃ i, B < x i) → φ x = c) :
    ∃ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport (fderiv ℝ ψ) ∧
      EqOn ψ φ (Ici 0) ∧ EqOn (fderiv ℝ ψ) (fderiv ℝ φ) (Ici 0) ∧
      EqOn (fderiv ℝ (fderiv ℝ ψ)) (fderiv ℝ (fderiv ℝ φ)) (Ici 0) := by
  have hh : ContDiffOn ℝ ∞ (fun x => φ x - c) U := hφ.sub contDiffOn_const
  have hzero : ∀ x : S → ℝ, 0 ≤ x → max B 0 < ‖x‖ → φ x - c = 0 := by
    intro x hx h
    apply sub_eq_zero.mpr
    apply hz x hx
    by_contra! hn
    apply h.not_ge
    rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hx i)]
    exact (hn i).trans (le_max_left _ _)
  obtain ⟨g, hg, _, hg', he, _, _⟩ := compact_cone_test hU hc hh (max B 0) hzero
  let ψ := fun x => g x + c
  have hψ : ContDiff ℝ ∞ ψ := hg.add contDiff_const
  have hder : fderiv ℝ ψ = fderiv ℝ g := by
    funext x
    exact fderiv_add_const c
  have he' : EqOn ψ φ (Ici 0) := fun x hx => by simp [ψ, he hx]
  have hf (x) (hx : 0 ≤ x) : ContDiffAt ℝ ∞ φ x :=
    hφ.contDiffAt (hU.mem_nhds (hc hx))
  have hd := cone_eq_fderiv he' (fun _ _ => hψ.contDiffAt.differentiableAt (by simp))
    (fun x hx => (hf x hx).differentiableAt (by simp))
  refine ⟨ψ, hψ, hder.symm ▸ hg', he', hd, cone_eq_fderiv hd ?_ ?_⟩
  · intro x _
    exact (hψ.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  · intro x hx
    exact ((hf x hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero

end SpatialRDAttractor.Entry

