module

public import SpatialRelaxation.EulerBlendLocal
public import SpatialRelaxation.NeumannProductLimit

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

private theorem blend_sq (x y c s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ((1-s)*x+s*y-c)^2 ≤ (x-c)^2 + (y-c)^2 := by
  have p := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (x-y))
  have q := mul_nonneg hs.1 (sq_nonneg (x-c))
  have r := mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (y-c))
  linarith only [p,q,r]

private theorem blend_test_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : ℕ → X → ℝ} {c F : X → ℝ} (mc : MemLp c 2 μ) (mf : MemLp F 2 μ)
    (mw : ∀ j, MemLp (w j) 2 μ)
    (cv : Tendsto (fun j => ∫ z, (w j z-c z)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z, w j z * F z ∂μ) atTop (𝓝 (∫ z, c z * F z ∂μ)) := by
  have s := cv.sqrt.mul_const (Real.sqrt (∫ z, (F z)^2 ∂μ))
  rw [Real.sqrt_zero,zero_mul] at s
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) s
  have il : Integrable (fun z => w j z * F z) μ := (mw j).integrable_mul mf
  have ir : Integrable (fun z => c z * F z) μ := mc.integrable_mul mf
  rw [← integral_sub il ir]
  simp_rw [← sub_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  have a := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun z => w j z - c z) (ENNReal.ofReal 2) μ by
      simpa using
        (show MemLp (fun z => w j z - c z) 2 μ from (mw j).sub mc))
    (show MemLp F (ENNReal.ofReal 2) μ by simpa using mf)
  simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow] using a

/-- The two endpoint approximations determine the same strong limit.
The interpolating ramp can vary with the mesh. -/
theorem euler_blend_strong {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {h : ℕ → ℝ} {m : ℕ → ℕ} {T : ℝ}
    (hp : ∀ j, 0 < h j) (mt : ∀ j, (m j:ℝ)*h j = T)
    (b : ℕ → ℕ → (Fin n → ℝ) → ℝ)
    {c F : ℝ × (Fin n → ℝ) → ℝ} (mc : MemLp c 2 (cylMeasure U T))
    (mf : MemLp F 2 (cylMeasure U T)) :
    let bL := fun j (z : ℝ × (Fin n → ℝ)) => b j ⌊z.1/h j⌋₊ z.2
    let bR := fun j (z : ℝ × (Fin n → ℝ)) => b j (⌊z.1/h j⌋₊+1) z.2
    (∀ j, MemLp (bL j) 2 (cylMeasure U T)) →
    (∀ j, MemLp (bR j) 2 (cylMeasure U T)) →
    Tendsto (fun j => ∫ z, (bL j z-c z)^2 ∂cylMeasure U T) atTop (𝓝 0) →
    Tendsto (fun j => ∫ z, (bR j z-c z)^2 ∂cylMeasure U T) atTop (𝓝 0) →
    Tendsto (fun j => ∫ z, cellBlend (h j) (m j) (b j) z * F z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, c z * F z ∂cylMeasure U T)) := by
  intro bL bR ml mr cl cr
  let s := fun j (z : ℝ × (Fin n → ℝ)) => cellRamp (h j) ⌊z.1/h j⌋₊ z.1
  have ms (j) : Measurable (s j) := by
    have a : Measurable (fun z : ℝ × (Fin n → ℝ) => (⌊z.1/h j⌋₊ : ℝ)) :=
      (show Measurable (fun k : ℕ => (k:ℝ)) from measurable_of_countable _).comp
        (Nat.floor_mono.measurable.comp (measurable_fst.div_const (h j)))
    unfold s cellRamp
    fun_prop
  have hs (j z) : s j z ∈ Icc (0:ℝ) 1 := cell_ramp_range _ _ _
  have az : ∀ᵐ z ∂cylMeasure U T, z.1 ∈ Ico (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  let w := fun j => cellBlend (h j) (m j) (b j)
  have eq (j) : w j =ᵐ[cylMeasure U T] fun z => (1-s j z)*bL j z+s j z*bR j z :=
    az.mono fun z hz => euler_blend_local (hp j) (m j) (mt j) hz (fun i => b j i z.2)
  have mw (j) : MemLp (w j) 2 (cylMeasure U T) := by
    have a := bounded_mul_L2 (s := fun z => 1-s j z) (K := 1)
      ((measurable_const.sub (ms j)).aestronglyMeasurable) (ae_of_all _ fun z => by
        rw [abs_of_nonneg (sub_nonneg.mpr (hs j z).2)]
        exact sub_le_self _ (hs j z).1) (ml j)
    have d := bounded_mul_L2 (K := 1) (ms j).aestronglyMeasurable
      (ae_of_all _ fun z => (abs_of_nonneg (hs j z).1).le.trans (hs j z).2) (mr j)
    exact (a.add d).ae_eq (eq j).symm
  apply blend_test_limit mc mf mw
  have l := cl.add cr
  rw [add_zero] at l
  refine squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) l
  have il : Integrable (fun z => (bL j z-c z)^2) (cylMeasure U T) := ((ml j).sub mc).integrable_sq
  have ir : Integrable (fun z => (bR j z-c z)^2) (cylMeasure U T) := ((mr j).sub mc).integrable_sq
  rw [← integral_add il ir]
  apply integral_mono_ae ((mw j).sub mc).integrable_sq (il.add ir)
  filter_upwards [eq j] with z hz
  change (w j z-c z)^2 ≤ (bL j z-c z)^2 + (bR j z-c z)^2
  rw [hz]
  exact blend_sq _ _ _ _ (hs j z)

end SpatialRDAttractor.Entry
