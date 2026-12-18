module

public import SpatialRelaxation.RootVarianceCore

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace SpatialRDAttractor.Entry

/-- A single slice estimate. Its right side uses only the mean and the
variance of the square root, with no positive lower bound on either. -/
theorem root_variance_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {v : X → ℝ} (nn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (iv : Integrable v μ) (hv : MemLp (fun x => √(v x)) 2 μ) (z : ℝ) :
    let m := ∫ x, v x ∂μ
    let V := ∫ x, (√(v x) - ∫ y, √(v y) ∂μ)^2 ∂μ
    (∫ x, |v x - z| ∂μ) ≤ √V * √(4*m) + |m - V - z| := by
  let f := fun x => √(v x)
  let c := ∫ x, f x ∂μ
  let m := ∫ x, v x ∂μ
  let V := ∫ x, (f x - c)^2 ∂μ
  have sq : (∫ x, f x ^ 2 ∂μ) = m :=
    integral_congr_ae (nn.mono fun x hx => sq_sqrt hx)
  have shift := shiftVariance (hv.integrable (by norm_num)) hv.integrable_sq
  have cv : m - V = c ^ 2 := by
    unfold V f c
    unfold f at sq
    rw [(shift _).2, sq]
    ring
  have vn : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have maxplus : (∫ x, (f x - -c)^2 ∂μ) ≤ 4*m := by
    rw [(shift _).2, sq]
    change m - 2 * -c * c + (-c)^2 ≤ 4*m
    nlinarith only [cv, vn]
  have mem (a : ℝ) : MemLp (fun x => |f x - a|) (ENNReal.ofReal 2) μ := by
    simpa [Real.norm_eq_abs, f] using (hv.sub (memLp_const a)).norm
  have cs : (∫ x, |f x - c| * |f x - -c| ∂μ) ≤
      √V * √(∫ x, (f x - -c)^2 ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun x => abs_nonneg (f x - c))
      (Eventually.of_forall fun x => abs_nonneg (f x - -c)) (mem c) (mem (-c))
    simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h
  have dev : (∫ x, |v x - c^2| ∂μ) ≤ √V * √(4*m) := by
    apply le_trans _ (cs.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt maxplus) (sqrt_nonneg _)))
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [nn] with x hx
    rw [← abs_mul, sub_neg_eq_add, mul_comm, ← sq_sub_sq, show f x ^ 2 = v x from sq_sqrt hx]
  change (∫ x, |v x - z| ∂μ) ≤ √V * √(4*m) + |m - V - z|
  rw [cv]
  have ic : Integrable (fun x => |v x - c^2|) μ := (iv.sub (integrable_const _)).abs
  have iz : Integrable (fun x => |v x - z|) μ := (iv.sub (integrable_const _)).abs
  have ib : Integrable (fun _ : X => |c^2 - z|) μ := integrable_const _
  have h := integral_mono iz (ic.add ib) (fun x => abs_sub_le (v x) (c^2) z)
  simp only [Pi.add_apply] at h
  rw [integral_add ic ib, integral_const, probReal_univ, one_smul] at h
  exact h.trans (add_le_add_left dev _)

/-- Small square-root gradient energy and convergence of the means force
L¹ convergence to the constant limiting mean. -/
theorem root_convergence {n : ℕ} {U : Set (Fin n → ℝ)}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) {v : ℕ → (Fin n → ℝ) → ℝ}
    {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} {z : ℝ}
    (nn : ∀ j, ∀ᵐ x ∂domainMeasure U, 0 ≤ v j x)
    (iv : ∀ j, Integrable (v j) (domainMeasure U))
    (hg : ∀ j, SobolevGradient (domainMeasure U) (fun x => √(v j x)) (p j))
    (small : Tendsto (fun j => ∫ x, ∑ k, (p j x k)^2 ∂domainMeasure U) atTop (𝓝 0))
    (means : Tendsto (fun j => ∫ x, v j x ∂domainMeasure U) atTop (𝓝 z)) :
    Tendsto (fun j => ∫ x, |v j x - z| ∂domainMeasure U) atTop (𝓝 0) := by
  let μ := domainMeasure U
  let _ := domainProbability op bd conn.1
  obtain ⟨P, _, bound⟩ := rootPoincare op bd conn lip
  let V := fun j => ∫ x, (√(v j x) - ∫ y, √(v j y) ∂μ)^2 ∂μ
  have top := small.const_mul P
  rw [mul_zero] at top
  have tv : Tendsto V atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun j => integral_nonneg fun x => sq_nonneg _) (fun j => bound _ _ (hg j))
  have up := (tv.sqrt.mul (means.const_mul 4).sqrt).add (((means.sub tv).sub_const z).abs)
  rw [sqrt_zero, zero_mul, zero_add, sub_zero, sub_self, abs_zero] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
    (fun j => integral_nonneg fun x => abs_nonneg _)
    (fun j => root_variance_bound (nn j) (iv j) (hg j).1 z)

end SpatialRDAttractor.Entry
