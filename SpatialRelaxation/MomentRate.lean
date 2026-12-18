module

public import SpatialRelaxation.MomentRateCore
public import SpatialRelaxation.WindowEnergy

/-! Small entropy dissipation bounds the spatial average of a weak test rate. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff ENNReal

namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ}
    {φ : (S → ℝ) → ℝ} {lo : ℝ}

private theorem mean_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {r : Y → ℝ} {L : Y → ℝ≥0∞} {K B δ : ℝ}
    (hm : μ.real univ ≤ 1) (ir : Integrable r μ) (br : ∀ᵐ y ∂μ, |r y| ≤ B)
    (hk : 0 ≤ K) (hd : 0 ≤ δ)
    (cost : ∀ᵐ y ∂μ, ENNReal.ofReal (r y ^ 2) ≤ ENNReal.ofReal K * L y)
    (loss : (∫⁻ y, L y ∂μ) ≤ ENNReal.ofReal δ) :
    |∫ y, r y ∂μ| ≤ √K * √δ := by
  have isq : Integrable (fun y => r y ^ 2) μ := by
    refine (integrable_const (B^2)).mono' (by
      simp only [pow_two]
      exact ir.aestronglyMeasurable.mul ir.aestronglyMeasurable) ?_
    filter_upwards [br] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have bound : (∫ y, r y ^ 2 ∂μ) ≤ K * δ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk hd)).mp
    rw [ofReal_integral_eq_lintegral_ofReal isq (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.ofReal_mul hk]
    refine (lintegral_mono_ae cost).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right loss _
  let m := ∫ z, r z ∂μ
  have v : (∫ y, 2*m*r y ∂μ) ≤ ∫ y, r y^2 + m^2 ∂μ := by
    refine integral_mono (ir.const_mul _) (isq.add (integrable_const _)) ?_
    intro y
    change 2*m*r y ≤ r y^2 + m^2
    linarith only [sq_nonneg (r y - m)]
  rw [integral_const_mul, integral_add isq (integrable_const _), integral_const, smul_eq_mul] at v
  rw [← sqrt_mul hk]
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  have z := mul_le_mul_of_nonneg_right hm (sq_nonneg m)
  unfold m at v z
  linarith only [v,bound,z]

/-- For a fixed smooth test whose differential has compact support, the same
constant works on all subprobability spaces and for all admissible data. -/
theorem moment_rate_finite (n : ℕ) (hq : N.Balanced q) (hl : 0 < lo) (hi : ℝ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
      {u : Y → S → ℝ} {p : Y → Fin n → S → ℝ} {A : Y → S → Fin n → Fin n → ℝ} {δ : ℝ},
      μ.real univ ≤ 1 → Measurable u → Measurable p → Measurable A → (∀ᵐ y ∂μ, ∀ i, 0 ≤ u y i) →
      Integrable (fun y => ‖p y‖^2) μ → (∀ᵐ y ∂μ, Elliptic lo hi (A y)) → 0 ≤ δ →
      (∫⁻ y, totalLoss N q (u y) (p y) (A y) ∂μ) ≤ ENNReal.ofReal δ →
      |∫ y, rate N φ (u y) (p y) (A y) ∂μ| ≤ C * (δ + √δ) := by
  obtain ⟨K,hk,bk⟩ := reaction_square_bound hq sm kg
  obtain ⟨D,hd,bd⟩ := moment_diffusion_bound n N sm kg hi
  obtain ⟨B,_,bb⟩ := rate_bound (n := n) N φ sm kg hi
  let C := D / (4 * lo) + √K + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro Y _ μ _ u p A δ hm mu mp ma nn ip ha hδ loss
  let r := fun y => rate N φ (u y) 0 (A y)
  let g := fun y => rate N φ (u y) (p y) (A y)
  have ig : Integrable g μ := integrable_rate N mu mp ma ha ip sm kg
  have ir : Integrable r μ :=
    integrable_rate N mu (w := fun _ => 0) measurable_const ma ha (by simp) sm kg
  have br : ∀ᵐ y ∂μ, |r y| ≤ B := by
    filter_upwards [ha] with y hy
    simpa [r] using bb (u y) 0 (A y) hy.norm_le
  have mr : |∫ y, r y ∂μ| ≤ √K * √δ := by
    refine mean_bound hm ir br hk hδ ?_ loss
    filter_upwards [nn] with y hy
    have z : r y = fderiv ℝ φ (u y) (N.field (u y)) := by
      have ez : gradient (u y) (0 : Fin n → S → ℝ) = 0 := by ext; simp [gradient]
      simp [r,rate,ez]
    rw [z]
    refine (ENNReal.ofReal_le_ofReal (bk (u y) hy)).trans ?_
    rw [ENNReal.ofReal_mul hk]
    exact mul_le_mul_right ((N.extendedDissipation_root hq.1 hy).trans
      (le_add_of_nonneg_right bot_le)) _
  have md : |(∫ y, g y ∂μ) - ∫ y, r y ∂μ| ≤ D / (4 * lo) * δ := by
    rw [← integral_sub ig ir]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae (ig.sub ir).abs (ip.const_mul D)
      (ha.mono fun y hy => bd (u y) (p y) (A y) hy.norm_le)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_gradient_le ip ha hl hδ loss) hd).trans ?_
    exact le_of_eq (by ring)
  change |∫ y, g y ∂μ| ≤ _
  have gd := abs_sub_le (∫ y, g y ∂μ) (∫ y, r y ∂μ) 0
  rw [sub_zero,sub_zero] at gd
  refine gd.trans ((add_le_add md mr).trans ?_)
  rw [mul_add C]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by unfold C; linarith [sqrt_nonneg K]) hδ)
    (mul_le_mul_of_nonneg_right (by unfold C; linarith [show 0 ≤ D / (4 * lo) by positivity])
      (sqrt_nonneg _))

/-- For a fixed smooth test whose differential has compact support, the same
constant works on all probability spaces and for all admissible data. -/
theorem moment_rate (n : ℕ) (hq : N.Balanced q) (hl : 0 < lo) (hi : ℝ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
      {u : Y → S → ℝ} {p : Y → Fin n → S → ℝ} {A : Y → S → Fin n → Fin n → ℝ} {δ : ℝ},
      Measurable u → Measurable p → Measurable A → (∀ᵐ y ∂μ, ∀ i, 0 ≤ u y i) →
      Integrable (fun y => ‖p y‖^2) μ → (∀ᵐ y ∂μ, Elliptic lo hi (A y)) → 0 ≤ δ →
      (∫⁻ y, totalLoss N q (u y) (p y) (A y) ∂μ) ≤ ENNReal.ofReal δ →
      |∫ y, rate N φ (u y) (p y) (A y) ∂μ| ≤ C * (δ + √δ) := by
  obtain ⟨C,hC,b⟩ := moment_rate_finite n hq hl hi sm kg
  refine ⟨C,hC,?_⟩
  intro Y _ μ _ u p A δ
  exact b (by simp)

end SpatialRDAttractor.Entry
