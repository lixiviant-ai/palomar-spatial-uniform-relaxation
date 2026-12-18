module

public import SpatialRelaxation.HeatCosineBase
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial

namespace SpatialRDAttractor.Cycle

private def FiniteModes (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ a : ℕ → ℝ, ∀ x, (∑ k ∈ Finset.range n, a k * mode L k x) = f x

variable {L ε : ℝ}

private theorem FiniteModes.add {f g : ℝ → ℝ} (hf : FiniteModes L f) (hg : FiniteModes L g) :
    FiniteModes L (fun x => f x + g x) := by
  filter_upwards [hf,hg] with n h k
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨fun i => a i + b i, fun x => ?_⟩
  simp only [add_mul,Finset.sum_add_distrib,ha,hb]

/-- Induction with a free mode index avoids any choice of a basis for
the polynomial ring. Multiplication by the first mode shifts the index
one step up and one step down. -/
private theorem polynomial_modes (L : ℝ) (p : ℝ[X]) :
    ∀ j : ℕ, FiniteModes L (fun x => p.eval (mode L 1 x) * mode L j x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro j
    filter_upwards [eventually_gt_atTop j] with n hn
    refine ⟨fun k => if k = j then a else 0, fun x => ?_⟩
    simp [ite_mul,hn]
  | add p q hp hq =>
    intro j
    simpa only [eval_add,add_mul] using (hp j).add (hq j)
  | monomial m a h =>
    intro j
    cases j with
    | zero =>
      simpa only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,mode_zero,mul_one,mul_assoc]
        using h 1
    | succ j =>
      have e (x : ℝ) : mode L 1 x * mode L (j+1) x =
          (mode L (j+2) x + mode L j x)/2 := by
        let θ := π/L*x
        have e1 : mode L 1 x = cos θ := by simp [mode,θ]
        have e2 : mode L (j+1) x = cos (((j:ℝ)+1)*θ) := by
          unfold mode θ; push_cast; ring_nf
        have e3 : mode L (j+2) x = cos (((j:ℝ)+1)*θ+θ) := by
          unfold mode θ; push_cast; ring_nf
        have e4 : mode L j x = cos (((j:ℝ)+1)*θ-θ) := by unfold mode θ; ring_nf
        rw [e1,e2,e3,e4,cos_add,cos_sub]
        ring
      filter_upwards [(h (j+2)).add (h j)] with n hn
      obtain ⟨b,hb⟩ := hn
      refine ⟨fun i => (1/2)*b i, fun x => ?_⟩
      simp only [mul_assoc,← Finset.mul_sum,hb,eval_mul,eval_C,eval_pow,eval_X,pow_succ]
      rw [e]
      ring

theorem continuous_modes (hp : 0 < L) {c : ℝ → ℝ} (hc : Continuous c) (ep : 0 < ε) :
    ∃ n : ℕ, ∃ a : ℕ → ℝ, ∀ x ∈ Icc 0 L,
      |(∑ k ∈ Finset.range n, a k * mode L k x) - c x| < ε := by
  let f := fun y => c (arccos y * L / π)
  have cf : Continuous f := hc.comp ((continuous_arccos.mul_const _).div_const _)
  obtain ⟨p,near⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f cf.continuousOn ε ep
  obtain ⟨n,a,eq⟩ := (polynomial_modes L p 0).exists
  refine ⟨n,a,?_⟩
  intro x hx
  have z : 0 ≤ π/L*x := mul_nonneg (by positivity) hx.1
  have top : π/L*x ≤ π := (mul_le_mul_of_nonneg_left hx.2
    (show 0 ≤ π/L by positivity)).trans_eq (div_mul_cancel₀ _ hp.ne')
  have h := near (mode L 1 x) (abs_le.mp (mode_le _ _ _))
  have val : f (mode L 1 x) = c x := by
    unfold f mode
    rw [Nat.cast_one,one_mul,arccos_cos z top]
    congr 1
    field_simp
  simp only [eq,mode_zero,mul_one,← val]
  exact h

/-- Cosine polynomial density for the unnormalized Neumann modes on
a finite interval, including merely measurable initial data. -/
theorem heat_density {c : ℝ → ℝ} (hp : 0 < L)
    (mc : MemLp c 2 (volume.restrict (Ioc 0 L))) (ep : 0 < ε) :
    ∃ n : ℕ, ∃ a : ℕ → ℝ,
      (∫ x in Ioc 0 L, ((∑ k ∈ Finset.range n, a k * mode L k x) - c x)^2) ≤ ε := by
  let μ := volume.restrict (Ioc (0:ℝ) L)
  have h : MemLp c (ENNReal.ofReal 2) μ := by simpa using mc
  obtain ⟨g,err,im⟩ := h.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num) (show 0 < ε/4 by positivity)
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at err
  have mg : MemLp g 2 μ := by simpa using im
  let d := ε/(4*L)
  have dp : 0 < d := by unfold d; positivity
  obtain ⟨n,a,close⟩ := continuous_modes hp g.continuous (sqrt_pos.mpr dp)
  refine ⟨n,a,?_⟩
  have ie : Integrable (fun x => (c x - g x)^2) μ := (mc.sub mg).integrable_sq
  have ic : Integrable (fun _ => 2*d) μ := integrable_const _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (ic.add (ie.const_mul 2)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    let p := ∑ k ∈ Finset.range n, a k * mode L k x
    have sq : (p - g x)^2 ≤ d := by
      have e := pow_le_pow_left₀ (abs_nonneg _) (close x (Ioc_subset_Icc_self hx)).le 2
      rw [sq_abs,sq_sqrt dp.le] at e
      exact e
    change (p - c x)^2 ≤ 2*d + 2*(c x-g x)^2
    nlinarith only [sq,sq_nonneg (p+c x-2*g x)]
  rw [integral_add' ic (ie.const_mul _),integral_const,integral_const_mul,smul_eq_mul]
  have mass : μ.real univ = L := by
    simp [μ,Measure.real,Real.volume_Ioc,hp.le]
  rw [mass]
  have e : L * (2*d) = ε/2 := by unfold d; field_simp; norm_num
  linarith only [e,err]

end SpatialRDAttractor.Cycle
