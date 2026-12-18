module

public import SpatialRelaxation.SobolevDefs
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

open Set Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- A countable family of bounded smooth tests dense in values and all
first derivatives on K. Restricting to the image before choosing the
dense set keeps the original global bound and compact supports. -/
theorem strong_countable {n : ℕ} {K : Set (Fin n → ℝ)} (ck : IsCompact K) (M : ℝ) :
    ∃ J : Set ((Fin n → ℝ) → ℝ), J.Countable ∧
      (∀ ψ ∈ J, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, |ψ x| ≤ M) ∧
      ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∀ x, |ψ x| ≤ M) → ∃ θ : ℕ → (Fin n → ℝ) → ℝ, (∀ j, θ j ∈ J) ∧
        ∀ j x, x ∈ K → |θ j x - ψ x| ≤ 1/((j:ℝ)+1) ∧
          ∀ k, |coordGradient (θ j) x k - coordGradient ψ x k| ≤ 1/((j:ℝ)+1) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let F := {ψ : (Fin n → ℝ) → ℝ | ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, |ψ x| ≤ M}
  let jet (ψ : F) : C(K, Option (Fin n) → ℝ) :=
    ⟨fun x k => match k with
      | none => ψ.val x.val
      | some i => coordGradient ψ.val x.val i, by
      apply continuous_pi
      intro k
      cases k with
      | none => exact ψ.property.1.continuous.comp continuous_subtype_val
      | some i =>
        have c : Continuous (fun x => coordGradient ψ.val x i) :=
          (ψ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
        exact c.comp continuous_subtype_val⟩
  obtain ⟨s,ct,sub,dense⟩ := TopologicalSpace.exists_countable_dense_subset (range jet)
  have ex (y : s) : ∃ ψ : F, jet ψ = y.val := sub y.property
  choose rep eq using ex
  let _ : Countable s := ct.to_subtype
  refine ⟨range (fun y => (rep y).val),countable_range _,?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact (rep y).property
  intro ψ sm kg bd
  let p : F := ⟨ψ,sm,kg,bd⟩
  have near := Metric.mem_closure_iff.mp (dense (mem_range_self p))
  have pick (j : ℕ) : ∃ y : s, dist (jet (rep y)) (jet p) < 1/((j:ℝ)+1) := by
    obtain ⟨y,hy,h⟩ := near (1/((j:ℝ)+1)) (by positivity)
    refine ⟨⟨y,hy⟩,?_⟩
    rw [eq,dist_comm]
    exact h
  choose y close using pick
  refine ⟨fun j => (rep (y j)).val,fun j => mem_range_self (y j),?_⟩
  intro j x hx
  let a : K := ⟨x,hx⟩
  have err (k : Option (Fin n)) :
      |jet (rep (y j)) a k - jet p a k| ≤ 1/((j:ℝ)+1) := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ k).trans ((ContinuousMap.dist_apply_le_dist a).trans (close j).le)
  exact ⟨err none,fun i => err (some i)⟩

end SpatialRDAttractor.Entry
