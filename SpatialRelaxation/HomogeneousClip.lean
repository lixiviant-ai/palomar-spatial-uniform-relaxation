module

public import SpatialRelaxation.Network
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Global bounded truncation of the mass-action ODE. -/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal

namespace SpatialRDAttractor.Network

/-- A bounded Lipschitz field admits Picard solutions on intervals of
arbitrary length. Uniqueness makes the choice of interval immaterial. -/
private theorem bounded_picard {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (F : X → X) {K L : ℝ≥0} (lip : LipschitzWith K F)
    (bd : ∀ x, ‖F x‖ ≤ L) (m : X) :
    ∃ u : ℝ → X, u 0 = m ∧ ∀ t, HasDerivAt u (F (u t)) t := by
  let R (t : ℝ) : ℝ≥0 := ⟨|t|+1,by positivity⟩
  have hp (t) : 0 < (R t : ℝ) := by change 0 < |t|+1; positivity
  have ht (t) : t ∈ Ioo (-(R t : ℝ)) (R t : ℝ) :=
    abs_lt.mp (lt_add_one |t|)
  have local_sol (s : ℝ) : ∃ u : ℝ → X, u 0 = m ∧
      ∀ t ∈ Ioo (-(R s : ℝ)) (R s : ℝ), HasDerivAt u (F (u t)) t := by
    let t₀ : Icc (-(R s : ℝ)) (R s : ℝ) := ⟨0,neg_nonpos.mpr (hp s).le,(hp s).le⟩
    have h : IsPicardLindelof (fun _ => F) t₀ m (L*R s) 0 L K := by
      refine ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,
        fun _ _ x _ => bd x,?_⟩
      simp [t₀]
    obtain ⟨u,zero,der⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u,zero,fun t hmem => (der t (Ioo_subset_Icc_self hmem)).hasDerivAt
      (Icc_mem_nhds hmem.1 hmem.2)⟩
  choose u zero der using local_sol
  refine ⟨fun t => u t t,zero 0,?_⟩
  intro t
  refine (der t t (ht t)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (ht t)] with s hs
  let b := min (R s : ℝ) (R t : ℝ)
  have bp : 0 < b := lt_min (hp s) (hp t)
  have mem : s ∈ Ioo (-b) b := abs_lt.mp (lt_min (abs_lt.mpr (ht s)) (abs_lt.mpr hs))
  have sub (r : ℝ) (le : b ≤ R r) : Ioo (-b) b ⊆ Ioo (-(R r : ℝ)) (R r : ℝ) :=
    Ioo_subset_Ioo (neg_le_neg le) le
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
    (fun _ _ => lip.lipschitzOnWith)
    (show (0:ℝ) ∈ Ioo (-b) b from ⟨neg_neg_of_pos bp,bp⟩)
    (fun _ h => ⟨der s _ (sub s (min_le_left _ _) h),trivial⟩)
    (fun _ h => ⟨der t _ (sub t (min_le_right _ _) h),trivial⟩)
    ((zero s).trans (zero t).symm) mem

variable {S E : Type*}

noncomputable def clip (B : ℝ) (x : S → ℝ) : S → ℝ := fun i => min B (max 0 (x i))

variable [Fintype S] [Fintype E] (N : Network S E)

omit [Fintype E] in
theorem clip_lipschitz (B : ℝ) : LipschitzWith 1 (clip (S := S) B) := by
  have c : LipschitzWith 1 (fun t : ℝ => min B (max 0 t)) :=
    (LipschitzWith.id.const_max 0).const_min B
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr fun i =>
    c.dist_le_mul_of_le (dist_le_pi_dist x y i) |>.trans (by simp)

theorem clipped_flow {B : ℝ} (bp : 1 ≤ B) (m : S → ℝ) :
    ∃ u : ℝ → S → ℝ, u 0 = m ∧ ∀ t, HasDerivAt u (N.field (clip B (u t))) t := by
  let D := Icc (0 : S → ℝ) (fun _ => B)
  have mem (x : S → ℝ) : clip B x ∈ D :=
    ⟨fun i => le_min (zero_le_one.trans bp) (le_max_left _ _),fun i => min_le_left _ _⟩
  have c : ContDiff ℝ 1 N.field := by
    unfold field flux monomial
    fun_prop
  have compact : IsCompact D := isCompact_Icc
  obtain ⟨K,lip⟩ := c.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) compact
  obtain ⟨C,b⟩ := compact.exists_bound_of_continuousOn c.continuous.continuousOn
  have l : LipschitzWith K (fun x => N.field (clip B x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := (clip_lipschitz B).dist_le_mul x y
    rw [NNReal.coe_one,one_mul] at h
    exact (lip.dist_le_mul _ (mem x) _ (mem y)).trans (mul_le_mul_of_nonneg_left h K.coe_nonneg)
  exact bounded_picard _ (L := ⟨|C|,abs_nonneg _⟩) l
    (fun x => (b _ (mem x)).trans (le_abs_self C)) m

end SpatialRDAttractor.Network
