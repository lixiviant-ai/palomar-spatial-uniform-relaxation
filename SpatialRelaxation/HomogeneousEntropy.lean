module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import SpatialRelaxation.EntropyEndpoint
public import SpatialRelaxation.ShiftReactionCutoff

@[expose] public section

open Filter Topology Real Set
namespace SpatialRDAttractor.Network

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {u : ℝ → S → ℝ} {B T : ℝ}

private theorem shifted_path {t ε : ℝ}
    (hq : ∀ i, 0 < q i) (he : 0 < ε) (hn : ∀ i, 0 ≤ u t i)
    (der : HasDerivAt u (N.field (u t)) t) :
    HasDerivAt (fun r => entropy q (fun i => u r i + ε)) (N.shiftedReaction q (u t) ε) t := by
  unfold entropy shiftedReaction
  apply HasDerivAt.fun_sum
  intro i _
  have p := add_pos_of_nonneg_of_pos (hn i) he
  have d := (hasDerivAt_pi.mp der i).add_const ε
  have l := (d.div_const (q i)).log (div_pos p (hq i)).ne'
  unfold rel
  convert! (((d.fun_mul l).sub d).add_const (q i)) using 1
  have pi := hq i
  field_simp
  ring

/-- Entropy comparison on any finite interval on which the original
field applies. Only the logarithm is regularized. Coordinates may vanish
at any time, including both endpoints. -/
theorem ode_entropy (hq : N.Balanced q) (ht : 0 ≤ T)
    (nn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ u t i)
    (box : ∀ t ∈ Icc 0 T, ∀ i, u t i ≤ B)
    (der : ∀ t ∈ Icc 0 T, HasDerivAt u (N.field (u t)) t) :
    entropy q (u T) ≤ entropy q (u 0) := by
  let H := fun ε t => entropy q (fun i => u t i + ε)
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l (t) : Tendsto (fun ε => H ε t) (𝓝[>] 0) (𝓝 (entropy q (u t))) := by
    apply (continuous_entropy hq.1).continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr fun i => by
      simpa using (tendsto_const_nhds (x := u t i)).add
        id0
  have cmp (η : ℝ) (pη : 0 < η) :
      entropy q (u T) - entropy q (u 0) ≤ η * (T-0) := by
    refine le_of_tendsto ((l T).sub (l 0)) ?_
    filter_upwards [N.shiftedReaction_uniform B hq pη,self_mem_nhdsWithin] with ε h pe
    have d (t) (m : t ∈ Icc 0 T) := shifted_path hq.1 (show 0 < ε from pe) (nn t m) (der t m)
    refine (convex_Icc (0:ℝ) T).image_sub_le_mul_sub_of_deriv_le (f := H ε)
      (fun t m => (d t m).continuousAt.continuousWithinAt)
      (fun t m => (d t (interior_subset m)).differentiableAt.differentiableWithinAt)
      ?_ 0 ⟨le_rfl,ht⟩ T ⟨ht,le_rfl⟩ ht
    intro t m
    have mt := interior_subset m
    change deriv (fun t => entropy q (fun i => u t i + ε)) t ≤ η
    rw [(d t mt).deriv]
    have p (i) : 0 < u t i + ε := add_pos_of_nonneg_of_pos (nn t mt i) pe
    have non := (N.defectNonneg hq.1 _).trans (N.defectBound hq.1 p)
    exact (le_add_of_nonneg_right non).trans
      ((le_abs_self _).trans (h.2 _ (nn t mt) (box t mt)).le)
  have lim : Tendsto (fun η : ℝ => η * (T-0)) (𝓝[>] 0) (𝓝 0) := by
    simpa using id0.mul_const (T-0)
  exact sub_nonpos.mp (ge_of_tendsto lim ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).mono cmp))

end SpatialRDAttractor.Network
