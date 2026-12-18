module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
open Filter Set Topology
namespace SpatialRDAttractor.Entry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Weak extraction in the original closed ball, using the Riesz map
to represent the weak-star limit by a vector. -/
theorem euler_weak [SecondCountableTopology V] (v : ℕ → V) {R : ℝ} (bd : ∀ j, ‖v j‖ ≤ R) :
    ∃ (w : V) (σ : ℕ → ℕ), ‖w‖ ≤ R ∧ StrictMono σ ∧ ∀ x : V,
      Tendsto (fun j => inner ℝ (v (σ j)) x) atTop (𝓝 (inner ℝ w x)) := by
  let F := fun j => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ V (v j))
  have mem (j) : F j ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R := by
    change InnerProductSpace.toDual ℝ V (v j) ∈ Metric.closedBall (0 : StrongDual ℝ V) R
    rw [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
    exact bd j
  obtain ⟨f,hf,σ,hσ,lim⟩ := WeakDual.isSeqCompact_closedBall ℝ V 0 R mem
  refine ⟨(InnerProductSpace.toDual ℝ V).symm f.toStrongDual, σ, ?_, hσ, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    change f.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ V) R at hf
    rwa [Metric.mem_closedBall,dist_zero_right] at hf
  intro x
  rw [InnerProductSpace.toDual_symm_apply]
  have eval : Continuous (fun g : WeakDual ℝ V => g x) := WeakDual.eval_continuous x
  exact eval.continuousAt.tendsto.comp lim

/-- A separating functional would contradict weak convergence of the
approximants in the closed convex constraint set. -/
theorem euler_mazur (v : ℕ → V) (w : V)
    (lim : ∀ x : V, Tendsto (fun j => inner ℝ (v j) x) atTop (𝓝 (inner ℝ w x)))
    (s : Set V) (cs : Convex ℝ s) (cl : IsClosed s) (mem : ∀ j, v j ∈ s) : w ∈ s := by
  by_contra hw
  obtain ⟨f,u,lt,gt⟩ := geometric_hahn_banach_closed_point cs cl hw
  have t : Tendsto (fun j => f (v j)) atTop (𝓝 (f w)) := by
    let x := (InnerProductSpace.toDual ℝ V).symm f
    have eq (y : V) : inner ℝ y x = f y := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    simpa only [eq] using lim x
  exact gt.not_ge (le_of_tendsto t (Eventually.of_forall fun j => (lt _ (mem j)).le))

end SpatialRDAttractor.Entry
