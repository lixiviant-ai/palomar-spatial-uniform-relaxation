module

public import SpatialRelaxation.TensorRate
public import SpatialRelaxation.EntropyPhi
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open Real Filter Topology

namespace SpatialRDAttractor.Entry

open EntropyCutoff

variable {S : Type*} [Fintype S] {q : S → ℝ} {n : ℕ}
    {ι : Type*} {l : Filter ι} {M ε : ι → ℝ}

/-- Continuity at zero follows from the continuous extension of x log x. -/
theorem continuous_rel {r : ℝ} (hr : 0 < r) : Continuous (rel r) := by
  have eq : rel r = fun x => r * ((x / r) * log (x / r)) - x + r := by
    funext x
    rw [← mul_assoc, mul_div_cancel₀ _ hr.ne']
    rfl
  rw [eq]
  exact ((continuous_const.mul
    (continuous_mul_log.comp (continuous_id'.div_const r))).sub continuous_id').add continuous_const

theorem continuous_shiftedH (hq : ∀ i, 0 < q i) (a : ℝ) :
    Continuous (fun z => shiftedH q z a) := by
  exact continuous_finsetSum _ fun i _ =>
    (continuous_rel (hq i)).comp ((continuous_apply i).add continuous_const)

theorem tendsto_shiftedH (hq : ∀ i, 0 < q i) (z : S → ℝ) (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun j => shiftedH q z (ε j)) l (𝓝 (entropy q z)) := by
  unfold shiftedH entropy
  apply tendsto_finsetSum
  intro i _
  have lim : Tendsto (fun j => z i + ε j) l (𝓝 (z i)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := z i)).add he
  exact ((continuous_rel (hq i)).tendsto (z i)).comp lim

theorem eventually_shiftedH_lt (hq : ∀ i, 0 < q i) (z : S → ℝ)
    (hm : Tendsto M l atTop) (he : Tendsto ε l (𝓝 0)) :
    ∀ᶠ j in l, shiftedH q z (ε j) < M j := by
  let b := entropy q z + 1
  filter_upwards [(tendsto_shiftedH hq z he).eventually
    (gt_mem_nhds (show entropy q z < b from lt_add_of_pos_right _ zero_lt_one)),
    hm.eventually (eventually_ge_atTop b)] with j hj hj'
  exact lt_of_lt_of_le hj hj'

/-- The formula does not require a rate linking the shift to the cutoff.
At a zero concentration the corresponding square-root gradient must vanish. -/
theorem tendsto_slope_gradient (hq : ∀ i, 0 < q i) {z : S → ℝ} (hz : ∀ i, 0 ≤ z i)
    (A : S → Fin n → Fin n → ℝ) (p : Fin n → S → ℝ)
    (zero : ∀ k i, z i = 0 → p k i = 0) (hm : Tendsto M l atTop)
    (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun j => slope (M j) (shiftedH q z (ε j)) * shiftedGradient A z (ε j) p)
      l (𝓝 (4 * ∑ k, ∑ i, p k i * diffusion A p k i)) := by
  have raw : Tendsto (fun j => shiftedGradient A z (ε j) p)
      l (𝓝 (4 * ∑ k, ∑ i, p k i * diffusion A p k i)) := by
    unfold shiftedGradient
    rw [Finset.mul_sum]
    apply tendsto_finsetSum
    intro k _
    rw [Finset.mul_sum]
    apply tendsto_finsetSum
    intro i _
    rcases (hz i).eq_or_lt with e | e
    · simp only [zero k i e.symm, mul_zero, zero_mul]
      exact tendsto_const_nhds
    have ratio := (tendsto_const_nhds (x := z i) (f := l)).div
      ((tendsto_const_nhds (x := z i)).add he) (by simpa using e.ne')
    simpa only [Pi.div_apply, Pi.add_apply, add_zero, div_self e.ne', mul_one, mul_assoc] using
      (((ratio.const_mul 4).mul_const (p k i)).mul_const (diffusion A p k i))
  apply raw.congr'
  filter_upwards [eventually_shiftedH_lt hq z hm he] with j hj
  rw [slope_one hj.le, one_mul]

/-- The cutoff error eventually vanishes at each fixed concentration. -/
theorem tendsto_cutoff_error (hq : ∀ i, 0 < q i) (z : S → ℝ) (p : Fin n → S → ℝ)
    (C : ℝ) (hm : Tendsto M l atTop) (he : Tendsto ε l (𝓝 0)) :
    Tendsto (fun j => if M j ≤ shiftedH q z (ε j) then C * ‖p‖ ^ 2 else 0)
      l (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_shiftedH_lt hq z hm he] with j hj
  simp [hj.not_ge]

end SpatialRDAttractor.Entry
