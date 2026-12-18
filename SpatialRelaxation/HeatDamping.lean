module

public import SpatialRelaxation.HeatRestart

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

variable {L D M : ℝ} {u ut ux uxx r : ℝ → ℝ → ℝ} {f F d : ℝ → ℝ}

/-- Compare both signs of the deviation from one. The same spatially
varying damping appears on the left and on the proposed envelope. -/
theorem damped_compare (hl : 0 < L) (hd : 0 ≤ D)
    (h : Classical L u ut ux uxx) (tr : Trace L u f)
    (df : ∀ t, 0 < t → HasDerivAt F (d t) t)
    (cd : ContinuousOn d (Ioi 0)) (cf : ContinuousAt F 0)
    (ini : ∀ᵐ x ∂volume.restrict (Ioc 0 L), |f x - 1| ≤ F 0)
    (nn : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 ≤ r t x)
    (b : ∀ t, 0 < t → ∀ x ∈ Icc 0 L,
      |ut t x - D*uxx t x + r t x*(u t x-1)| ≤ d t + r t x*F t) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, |u t x-1| ≤ F t := by
  have plus := scalar_classical L (f := fun t => 1+F t) (d := d)
    (fun t ht => (df t ht).const_add 1) cd
  have minus := scalar_classical L (f := fun t => 1-F t) (d := fun t => -d t)
    (fun t ht => (df t ht).const_sub 1) cd.neg
  have upper := heat_compare hl hd (le_refl (0:ℝ)) h plus tr
    (scalar_trace L (f := fun t => 1+F t) (continuousAt_const.add cf))
    (ini.mono fun x hx => show f x ≤ 1+F 0 by linarith only [(abs_le.mp hx).2])
  have lower := heat_compare hl hd (le_refl (0:ℝ)) minus h
    (scalar_trace L (f := fun t => 1-F t) (continuousAt_const.sub cf)) tr
    (ini.mono fun x hx => show 1-F 0 ≤ f x by linarith only [(abs_le.mp hx).1])
  intro t ht x hx
  refine abs_le.mpr ⟨?_,?_⟩
  · have step : 1-F t ≤ u t x := by
      apply lower _ t ht x hx
      intro s sp y hy z
      simp only [Pi.zero_apply,mul_zero,sub_zero,zero_mul]
      linarith only [(abs_le.mp (b s sp y hy)).1,
        mul_le_mul_of_nonneg_left z.le (nn s sp y hy)]
    linarith only [step]
  have step : u t x ≤ 1+F t := by
    apply upper _ t ht x hx
    intro s sp y hy z
    simp only [Pi.zero_apply,mul_zero,sub_zero,zero_mul]
    linarith only [(abs_le.mp (b s sp y hy)).2,
      mul_le_mul_of_nonneg_left z.le (nn s sp y hy)]
  linarith only [step]

theorem damped_box (hl : 0 < L) (hd : 0 ≤ D)
    (h : Classical L u ut ux uxx) (tr : Trace L u f)
    (ini : ∀ᵐ x ∂volume.restrict (Ioc 0 L), |f x - 1| ≤ M)
    (nn : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 ≤ r t x)
    {v : ℝ → ℝ → ℝ} (box : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, |v t x - 1| ≤ M)
    (eq : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x - D*uxx t x = r t x*(v t x - u t x)) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, |u t x-1| ≤ M := by
  refine damped_compare hl hd h tr (F := fun _ => M) (d := fun _ => 0)
    (fun t _ => hasDerivAt_const _ _) continuousOn_const continuousAt_const ini nn ?_
  intro t ht x hx
  rw [eq t ht x hx,← mul_add,sub_add_sub_cancel,zero_add,abs_mul,abs_of_nonneg (nn t ht x hx)]
  exact mul_le_mul_of_nonneg_left (box t ht x hx) (nn t ht x hx)

end SpatialRDAttractor.Cycle

