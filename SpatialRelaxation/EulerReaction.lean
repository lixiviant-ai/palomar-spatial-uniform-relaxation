module

public import SpatialRelaxation.HomogeneousGlobal
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
open Real Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ}

/-- The reaction substep is continuous in its input at each nonnegative
time. Outside the cone we extend the map by taking positive parts.
Only an entropy sublevel around the given input is used in Gronwall. -/
theorem euler_reaction (hq : N.Balanced q) :
    ∃ Φ : (S → ℝ) → ℝ → S → ℝ,
      (∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)) ∧
      ∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
        (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
        (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
        ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m := by
  let p := fun (m : S → ℝ) i => max 0 (m i)
  have pc : Continuous p := continuous_pi fun i => continuous_const.max (continuous_apply i)
  choose Φ init ct nn ode ent using fun m =>
    Network.global_reaction hq (m := p m) (fun i => le_max_left _ _)
  refine ⟨Φ,?_,?_⟩
  · intro t ht
    refine continuous_iff_continuousAt.mpr fun m => ?_
    let H := fun y => entropy q (p y)
    have ch : Continuous H := (continuous_entropy hq.1).comp pc
    obtain ⟨B,_,box⟩ := entropy_box hq.1 (H m+1)
    let D := Icc (0 : S → ℝ) (fun _ => B)
    have smooth : ContDiff ℝ 1 N.field := by
      unfold Network.field Network.flux Network.monomial
      fun_prop
    have compact : IsCompact D := isCompact_Icc
    obtain ⟨K,lip⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_Icc _ _) compact
    have stay (y) (hy : H y ≤ H m+1) (s : ℝ) (hs : s ∈ Ico 0 t) : Φ y s ∈ D :=
      ⟨nn y s hs.1,box _ (nn y s hs.1) ((ent y s hs.1).trans hy)⟩
    have bound (y) (hy : H y ≤ H m+1) :
        dist (Φ y t) (Φ m t) ≤ dist (p y) (p m) * exp (K*t) := by
      have first : dist (Φ y 0) (Φ m 0) ≤ dist (p y) (p m) := by rw [init,init]
      simpa only [sub_zero] using dist_le_of_trajectories_ODE_of_mem
        (v := fun _ => N.field) (s := fun _ => D) (fun _ _ => lip)
        (ct y).continuousOn (fun s hs => (ode y s hs.1).hasDerivWithinAt)
        (stay y hy) (ct m).continuousOn (fun s hs => (ode m s hs.1).hasDerivWithinAt)
        (stay m (lt_add_one _).le) first t ⟨ht,le_rfl⟩
    have near : ∀ᶠ y in 𝓝 m, H y ≤ H m+1 :=
      ch.continuousAt.eventually (Iic_mem_nhds (lt_add_one _))
    have small : Tendsto (fun y => dist (p y) (p m) * exp (K*t)) (𝓝 m) (𝓝 0) := by
      simpa using ((pc.tendsto m).dist (tendsto_const_nhds (x := p m))).mul_const (exp (K*t))
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (near.mono fun y hy => bound y hy) small)
  intro m hm
  have eq : p m = m := funext fun i => max_eq_right (hm i)
  exact ⟨(init m).trans eq,ct m,nn m,ode m,fun t ht => (ent m t ht).trans_eq
    (congrArg (entropy q) eq)⟩

end SpatialRDAttractor.Entry

