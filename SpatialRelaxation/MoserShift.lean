module

public import SpatialRelaxation.TimeLaw

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

theorem moser_translate {P : ℝ → Prop} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᵐ t : ℝ, 0 < t → P t) :
    ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 → P (a+t) := by
  filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae h] with t ht mem
  exact ht (add_pos_of_nonneg_of_pos ha mem.1)

/-- Translate the lower endpoint of the primitive as well as the integrand,
so the identity holds on the whole line before restriction to the window. -/
theorem moser_shift {V : ℝ → ℝ} {b a : ℝ} (ha : 0 ≤ a)
    (loc : ∀ T : ℝ, 0 < T → IntervalIntegrable V volume 0 T) :
    AbsolutelyContinuousOnInterval (fun t => primitive b V (a+t)) 0 1 ∧
    ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 →
      HasDerivAt (fun s => primitive b V (a+s)) (V (a+t)) t := by
  have iv : IntervalIntegrable (fun s => V (a+s)) volume (-a) 1 := by
    simpa only [zero_sub,add_sub_cancel_left] using
      (loc (a+1) (by positivity)).comp_add_left a
  have sub : uIcc (0:ℝ) 1 ⊆ uIcc (-a) 1 := by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (by linarith : -a ≤ 1)]
    exact Icc_subset_Icc (neg_nonpos.mpr ha) le_rfl
  have eq : (fun t => primitive b V (a+t)) =
      fun t => b + ∫ s in (-a)..t, V (a+s) := by
    funext t
    rw [primitive,intervalIntegral.integral_comp_add_left,add_neg_cancel]
  rw [eq]
  constructor
  · have c : ContDiffOn ℝ 1 (fun _ : ℝ => b) (uIcc 0 1) := contDiffOn_const
    exact c.absolutelyContinuousOnInterval.add
      ((iv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).mono sub)
  filter_upwards [iv.ae_hasDerivAt_integral] with t ht mem
  have tm : t ∈ uIcc (0:ℝ) 1 := Icc_subset_uIcc (Ioc_subset_Icc_self mem)
  exact (ht (sub tm) (-a) left_mem_uIcc).const_add b

end SpatialRDAttractor.Entry

