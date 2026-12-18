module

public import SpatialRelaxation.StrongControl

@[expose] public section

open MeasureTheory Real Set Filter Topology
namespace SpatialRDAttractor.Entry

/-- The sliding unit integral is a difference of continuous primitives.
Right approximation also covers the window beginning at zero. -/
theorem unit_extend {M β : ℝ} {f : ℝ → ℝ} (mp : 0 ≤ M) (βp : 0 < β)
    (loc : ∀ T, 0 < T → IntegrableOn f (Ioc 0 T))
    (h : ∀ᵐ t : ℝ, 0 < t → (∫ s in Ioc t (t+1), f s) ≤ M*exp (-β*t)) :
    ∀ t : ℝ, 0 ≤ t → (∫ s in Ioc t (t+1), f s) ≤ M*exp (-β*t) := by
  intro t ht
  have law : LocalTimeIntegral f := loc
  have ex (j : ℕ) : ∃ r ∈ Ioo t (t + (M+β)/((j:ℝ)+1)),
      0 < r → (∫ s in Ioc r (r+1), f s) ≤ M*exp (-β*r) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_of_pos_right _ (by positivity))).ne'
      (ae_restrict_of_ae h)
  choose r mem good using ex
  have rp (j) := ht.trans_lt (mem j).1
  have l : Tendsto r atTop (𝓝 t) := by
    have b := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M+β)).const_add t
    rw [mul_zero,add_zero] at b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      (fun j => (mem j).1.le) (fun j => ?_)
    rw [← mul_div_assoc,mul_one]
    exact (mem j).2.le
  have a := (law.continuous t ht).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ l
      (Eventually.of_forall fun j => (rp j).le))
  have b := (law.continuous (t+1) (show 0 ≤ t+1 by positivity)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (l.add_const 1)
      (Eventually.of_forall fun j => (rp j).le.trans (lt_add_one _).le))
  rw [← law.diff ht (lt_add_one t).le]
  apply le_of_tendsto_of_tendsto' (b.sub a) (((Real.continuous_exp.tendsto _).comp (l.const_mul (-β))).const_mul M)
  intro j
  change primitive 0 f (r j+1) - primitive 0 f (r j) ≤ M*exp (-β*r j)
  rw [law.diff (rp j).le (lt_add_one (r j)).le]
  exact good j (rp j)

end SpatialRDAttractor.Entry
