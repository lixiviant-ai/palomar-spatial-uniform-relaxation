module

public import SpatialRelaxation.EulerBlendLimit
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)] {T : ℝ}

private theorem blend_spatial_pair {f : ℕ → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    (mf : ∀ l, MemLp (f l) 2 (domainMeasure U)) (mg : MemLp g 2 (domainMeasure U))
    (cv : Tendsto (fun l => ∫ x, (f l x-g x)^2 ∂domainMeasure U) atTop (𝓝 0))
    {F : ℝ × (Fin n → ℝ) → ℝ} (mF : MemLp F 2 (cylMeasure U T)) :
    Tendsto (fun l => ∫ z, f l z.2 * F z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, g z.2 * F z ∂cylMeasure U T)) := by
  let ν := volume.restrict (Ico (0:ℝ) T)
  let r := fun l (z : ℝ × (Fin n → ℝ)) => f l z.2 - g z.2
  have mr (l) : MemLp (r l) 2 (cylMeasure U T) := ((mf l).sub mg).comp_snd ν
  have sq : Tendsto (fun l => ∫ z, (r l z)^2 ∂cylMeasure U T) atTop (𝓝 0) := by
    have h := cv.const_mul (volume.real (Ico (0:ℝ) T))
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun l => ?_)
    have a := (mr l).integrable_sq
    unfold cylMeasure at a ⊢
    simp only [integral_prod _ a,r,setIntegral_const,smul_eq_mul]
  have estimate (l) : ‖(∫ z, f l z.2 * F z ∂cylMeasure U T) -
      (∫ z, g z.2 * F z ∂cylMeasure U T)‖ ≤
      Real.sqrt (∫ z, (r l z)^2 ∂cylMeasure U T) * Real.sqrt (∫ z, (F z)^2 ∂cylMeasure U T) := by
    have il : Integrable (fun z => f l z.2 * F z) (cylMeasure U T) :=
      ((mf l).comp_snd ν).integrable_mul mF
    have ig : Integrable (fun z => g z.2 * F z) (cylMeasure U T) :=
      (mg.comp_snd ν).integrable_mul mF
    rw [← integral_sub il ig]
    simp_rw [← sub_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_mul]
    have a := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (show MemLp (r l) (ENNReal.ofReal 2) (cylMeasure U T) by simpa using mr l)
      (show MemLp F (ENNReal.ofReal 2) (cylMeasure U T) by simpa using mF)
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← Real.sqrt_eq_rpow] using a
  have s := sq.sqrt.mul_const (Real.sqrt (∫ z, (F z)^2 ∂cylMeasure U T))
  rw [Real.sqrt_zero,zero_mul] at s
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ => norm_nonneg _) estimate s

/-- For a fixed mesh the blend pairing is a finite combination of
continuous spatial pairings. No pointwise convergence of the nodes is needed. -/
theorem euler_blend_spatial_limit (m : ℕ) (τ : ℝ)
    {b : ℕ → ℕ → (Fin n → ℝ) → ℝ} {c : ℕ → (Fin n → ℝ) → ℝ}
    (mb : ∀ l j, MemLp (b l j) 2 (domainMeasure U)) (mc : ∀ j, MemLp (c j) 2 (domainMeasure U))
    (cv : ∀ j, Tendsto (fun l => ∫ x, (b l j x-c j x)^2 ∂domainMeasure U) atTop (𝓝 0))
    {F : ℝ × (Fin n → ℝ) → ℝ} (mf : MemLp F 2 (cylMeasure U T)) :
    Tendsto (fun l => ∫ z, cellBlend τ m (b l) z * F z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, cellBlend τ m c z * F z ∂cylMeasure U T)) := by
  let G := fun j (z : ℝ × (Fin n → ℝ)) => cellRamp τ j z.1 * F z
  have mg (j) : MemLp (G j) 2 (cylMeasure U T) := by
    have ct : Continuous (fun z : ℝ × (Fin n → ℝ) => cellRamp τ j z.1) := by
      unfold cellRamp
      fun_prop
    apply mf.of_le (ct.aestronglyMeasurable.mul mf.aestronglyMeasurable)
    filter_upwards with z
    change ‖cellRamp τ j z.1 * F z‖ ≤ ‖F z‖
    rw [norm_mul,Real.norm_eq_abs (cellRamp _ _ _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold cellRamp
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  let J := fun (w : (Fin n → ℝ) → ℝ) (A : ℝ × (Fin n → ℝ) → ℝ) =>
    ∫ z, w z.2 * A z ∂cylMeasure U T
  have eq (w : ℕ → (Fin n → ℝ) → ℝ) (mw : ∀ j, MemLp (w j) 2 (domainMeasure U)) :
      (∫ z, cellBlend τ m w z * F z ∂cylMeasure U T) =
      J (w 0) F + ∑ j ∈ Finset.range m, (J (w (j+1)) (G j) - J (w j) (G j)) := by
    have ip (j) {A : ℝ × (Fin n → ℝ) → ℝ} (ma : MemLp A 2 (cylMeasure U T)) :
        Integrable (fun z => w j z.2 * A z) (cylMeasure U T) :=
      ((mw j).comp_snd (volume.restrict (Ico (0:ℝ) T))).integrable_mul ma
    let D := fun j (z : ℝ × (Fin n → ℝ)) => w (j+1) z.2 * G j z - w j z.2 * G j z
    have id (j) : Integrable (D j) (cylMeasure U T) := (ip _ (mg j)).sub (ip _ (mg j))
    have e (z) : cellBlend τ m w z * F z = w 0 z.2 * F z + ∑ j ∈ Finset.range m, D j z := by
      simp only [cellBlend,nodeBlend,add_mul,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      unfold D G
      ring
    simp_rw [e]
    rw [integral_add (ip 0 mf) (integrable_finsetSum _ fun j _ => id j),
      integral_finsetSum _ fun j _ => id j]
    congr 1
    exact Finset.sum_congr rfl fun j _ => integral_sub (ip _ (mg j)) (ip _ (mg j))
  simp_rw [fun l => eq (b l) (mb l),eq c mc]
  have pair (j) {A : ℝ × (Fin n → ℝ) → ℝ} (ma : MemLp A 2 (cylMeasure U T)) :
      Tendsto (fun l => J (b l j) A) atTop (𝓝 (J (c j) A)) :=
    blend_spatial_pair (fun l => mb l j) (mc j) (cv j) ma
  exact (pair 0 mf).add (tendsto_finsetSum _ fun j _ => (pair (j+1) (mg j)).sub (pair j (mg j)))

end SpatialRDAttractor.Entry
