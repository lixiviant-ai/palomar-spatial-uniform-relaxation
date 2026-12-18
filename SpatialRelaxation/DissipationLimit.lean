module

public import SpatialRelaxation.Dissipation
public import SpatialRelaxation.TensorLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open Real Filter Topology MeasureTheory
open scoped ENNReal

namespace SpatialRDAttractor

theorem extendedCost_root {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal ((√a - √b)^2) ≤ extendedCost a b := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [extendedCost_zero_source hb, sq_sqrt hb]
  rcases hb.eq_or_lt with h' | h'
  · subst b
    rw [extendedCost_zero_target h]
    exact le_top
  rw [extendedCost_pos h h']
  exact ENNReal.ofReal_le_ofReal (rootEntropy h h')

namespace Network

open EntropyCutoff Entry

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)
    {q z : S → ℝ} {ι : Type*} {l : Filter ι} {M ε : ι → ℝ}

theorem extendedDissipation_root (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i) :
    ENNReal.ofReal (N.rootDefect q z) ≤ N.extendedDissipation q z := by
  have hp (a : S → ℕ) : 0 ≤ monomial (z/q) a :=
    Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (hz i) (hq i).le) _
  unfold rootDefect extendedDissipation
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ =>
    mul_nonneg (N.fluxPos hq e).le (sq_nonneg _))]
  apply Finset.sum_le_sum
  intro e _
  rw [ENNReal.ofReal_mul (N.fluxPos hq e).le]
  exact mul_le_mul_of_nonneg_left (extendedCost_root (hp _) (hp _)) (by simp)

theorem shiftedDissipation_liminf (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 ≤ z i)
    (hpos : ∀ j, 0 < ε j) (hm : Tendsto M l atTop) (he : Tendsto ε l (𝓝 0)) :
    N.extendedDissipation q z ≤ liminf (fun j => ENNReal.ofReal
      (slope (M j) (shiftedH q z (ε j)) * N.dissipation (fun i => z i + ε j) q)) l := by
  have hu : Tendsto (fun j i => z i + ε j) l (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa only [add_zero] using (tendsto_const_nhds (x := z i)).add he
  refine (N.extendedDissipation_liminf hq (fun j i =>
    add_pos_of_nonneg_of_pos (hz i) (hpos j)) hu).trans (liminf_le_liminf ?_)
  filter_upwards [eventually_shiftedH_lt hq z hm he] with j hj
  simp only [slope_one hj.le, one_mul, le_refl]

/-- Reaction part of the integrated entropy inequality on an arbitrary
measure space, including finite space-time cylinders. -/
theorem shiftedDissipation_fatou {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [l.IsCountablyGenerated] {u : X → S → ℝ} (hq : ∀ i, 0 < q i)
    (hu : Measurable u) (hz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i)
    (hpos : ∀ j, 0 < ε j) (hM : ∀ j, 0 < M j)
    (hm : Tendsto M l atTop) (he : Tendsto ε l (𝓝 0)) :
    (∫⁻ x, N.extendedDissipation q (u x) ∂μ) ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal
      (slope (M j) (shiftedH q (u x) (ε j)) *
        N.dissipation (fun i => u x i + ε j) q) ∂μ) l := by
  let F := fun j x => ENNReal.ofReal (slope (M j) (shiftedH q (u x) (ε j)) *
    N.dissipation (fun i => u x i + ε j) q)
  have hF (j : ι) : AEMeasurable (F j) μ := by
    have hs := (slope_smooth (hM j)).continuous.measurable.comp
      ((continuous_shiftedH hq (ε j)).measurable.comp hu)
    have hd : Measurable (fun x => N.dissipation (fun i => u x i + ε j) q) := by
      unfold dissipation directedCost monomial
      simp only [Pi.div_apply]
      fun_prop
    exact (ENNReal.continuous_ofReal.measurable.comp (hs.mul hd)).aemeasurable
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' (u := l) hF)
  filter_upwards [hz] with x hx
  exact N.shiftedDissipation_liminf hq hx hpos hm he

end Network
end SpatialRDAttractor

