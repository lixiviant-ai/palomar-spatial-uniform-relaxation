module

public import SpatialRelaxation.HeatCompareTransform

/-! The matching upper comparison for a measurable catalyst profile. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

variable {L D K t : ℝ} {u ut ux uxx v vt vx vxx : ℝ → ℝ → ℝ}

variable {f : ℝ → ℝ} {γ y z : ℝ}

theorem logisticMap_mono (hg : 0 < γ) (ht : 0 ≤ t) (hy : 0 ≤ y) (h : y ≤ z) :
    logisticMap γ t y ≤ logisticMap γ t z := by
  have e := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hg.le ht))
  have hz := hy.trans h
  unfold logisticMap
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (γ*t)).le]

theorem logisticMap_nonneg (hg : 0 < γ) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    0 ≤ logisticMap γ t y := by
  simpa [logisticMap] using logisticMap_mono hg ht le_rfl hy

theorem logisticMap_delta (hg : 0 < γ) (ht : 0 < t) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ logisticMap γ t y - y ∧ logisticMap γ t y - y ≤ exp (γ*t) - 1 := by
  have e := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_pos hg ht).le)
  have q := Logistic.denom_ge hg ht hy.1
  have p := lt_of_lt_of_le one_pos q
  change 0 ≤ exp (γ*t)*y/Logistic.denom γ t y - y ∧
    exp (γ*t)*y/Logistic.denom γ t y - y ≤ exp (γ*t) - 1
  constructor
  · rw [sub_nonneg, le_div_iff₀ p]
    unfold Logistic.denom
    linarith only [mul_nonneg (mul_nonneg e hy.1) (sub_nonneg.mpr hy.2)]
  have b : exp (γ*t)*y/Logistic.denom γ t y ≤ exp (γ*t)*y :=
    div_le_self (mul_nonneg (exp_pos _).le hy.1) q
  linarith only [b,mul_le_mul_of_nonneg_left hy.2 e]

theorem Trace.map_logistic (tr : Trace L u f) (hl : 0 < L) (hg : 0 < γ)
    (h : Classical L u ut ux uxx)
    (box : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ∈ Icc (0:ℝ) 1) :
    Trace L (fun t x => logisticMap γ t (u t x)) f := by
  refine ⟨tr.1,?_⟩
  have j := Logistic.classical hg h (fun t ht x hx => (box t ht x hx).1)
  have c : Continuous (fun t => (exp (γ*t)-1)^2) := by fun_prop
  have b := (((c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul L).add tr.2).const_mul 2
  simp only [mul_zero,exp_zero,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
    (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg hl.le fun _ _ => sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have i := ((h.memLp_slice hl ht).sub tr.1).integrable_sq
  have a := ((j.memLp_slice hl ht).sub tr.1).integrable_sq
  simp only [Pi.sub_apply] at i a
  have v := integrable_const (μ := volume.restrict (Ioc 0 L)) ((exp (γ*t)-1)^2)
  simp only [intervalIntegral.integral_of_le hl.le]
  refine (integral_mono_ae a ((v.add i).const_mul 2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨e,l⟩ := logisticMap_delta hg ht (box t ht x (Ioc_subset_Icc_self hx))
    change (logisticMap γ t (u t x) - f x)^2 ≤ 2*((exp (γ*t)-1)^2+(u t x-f x)^2)
    linarith only [pow_le_pow_left₀ e l 2,sq_nonneg (logisticMap γ t (u t x)-u t x-(u t x-f x))]
  simp only [Pi.add_apply,integral_const_mul,integral_add v i,setIntegral_const,
    Real.volume_real_Ioc_of_le hl.le,sub_zero,smul_eq_mul,le_refl]

theorem logistic_upper (hl : 0 < L) (hd : 0 ≤ D) (hg : 0 < γ)
    (h : Classical L u ut ux uxx) (j : Classical L v vt vx vxx)
    (tr : Trace L u f) (sr : Trace L v f)
    (heat : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x = D*uxx t x)
    (logistic : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, vt t x - D*vxx t x = γ*v t x*(1-v t x))
    (init : ∀ᵐ x ∂volume.restrict (Ioc 0 L), f x ∈ Icc (0:ℝ) 1) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, v t x ≤ logisticMap γ t (u t x) := by
  have lo := heat_nonnegative hl hd h tr (init.mono fun _ e => e.1) heat
  have hi := heat_le_one hl hd h tr (init.mono fun _ e => e.2) heat
  refine heat_compare hl hd hg.le j (Logistic.classical hg h lo) sr
    (tr.map_logistic hl hg h fun t ht x hx => ⟨lo t ht x hx,hi t ht x hx⟩) EventuallyLE.rfl ?_
  intro t ht x hx weak
  rw [logistic t ht x hx,heat t ht x hx]
  have r := Logistic.residual hg ht (lo t ht x hx) hd (ux t x) (uxx t x)
  have e := pow_le_pow_left₀ (logisticMap_nonneg hg ht.le (lo t ht x hx)) weak.le 2
  linarith only [r,mul_le_mul_of_nonneg_left e hg.le]

end SpatialRDAttractor.Cycle

