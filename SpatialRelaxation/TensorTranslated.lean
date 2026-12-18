module

public import SpatialRelaxation.Rate
public import SpatialRelaxation.TensorBoundCore

/-! Translated tests for the tensor equation. The compact support argument
follows the scalar translated Fisher estimate in the companion SelectorJets. -/

@[expose] public section

open Set MeasureTheory Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] (N : Network S E)

private theorem translatedRate_eq (ψ : (S → ℝ) → ℝ) (c z : S → ℝ)
    (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ) :
    rate N (fun x => ψ (x+c)) z p A = fderiv ℝ ψ (z+c) (N.field z) -
      ∑ k, fderiv ℝ (fderiv ℝ ψ) (z+c) (gradient z p k) (diffusion A (gradient z p) k) := by
  have he : fderiv ℝ (fun x => ψ (x + c)) = fun x => fderiv ℝ ψ (x + c) :=
    funext fun _ => fderiv_comp_add_right _
  unfold rate
  rw [he, fderiv_comp_add_right]

theorem continuous_translatedRate (ψ : (S → ℝ) → ℝ) (sm : ContDiff ℝ 2 ψ) :
    Continuous (fun y : (S → ℝ) × (S → ℝ) × (Fin n → S → ℝ) × (S → Fin n → Fin n → ℝ) =>
      rate N (fun x => ψ (x + y.1)) y.2.1 y.2.2.1 y.2.2.2) := by
  have c1 : ContDiff ℝ 1 (fderiv ℝ ψ) := sm.fderiv_right (by norm_num)
  have c2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    (c1.fderiv_right (m := 0) (by norm_num)).continuous
  have cz : Continuous (fun y : (S → ℝ) × (S → ℝ) × (Fin n → S → ℝ) ×
      (S → Fin n → Fin n → ℝ) => y.2.1 + y.1) := by fun_prop
  simp only [translatedRate_eq]
  refine ((c1.continuous.comp cz).clm_apply
    (N.continuousField.comp continuous_snd.fst)).sub ?_
  refine continuous_finsetSum _ fun k _ => ?_
  refine ((c2.comp cz).clm_apply ?_).clm_apply ?_
  · unfold gradient
    fun_prop
  · unfold diffusion gradient
    fun_prop

/-- A common integrable majorant for compactly many translations and all
admissible tensors, with quadratic dependence on the square-root gradients. -/
theorem tensor_translatedFisher (lo hi : ℝ) (ψ : (S → ℝ) → ℝ) (sm : ContDiff ℝ 2 ψ)
    (sp : HasCompactSupport ψ) (T : Set (S → ℝ)) (ht : IsCompact T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ T, ∀ z (p : Fin n → S → ℝ) (A : S → Fin n → Fin n → ℝ),
      Elliptic lo hi A → |rate N (fun x => ψ (x+c)) z p A| ≤ C * (1 + ‖p‖^2) := by
  let Z := (fun y : (S → ℝ) × (S → ℝ) => y.1 - y.2) '' (tsupport ψ ×ˢ T)
  have hz : IsCompact Z := (sp.prod ht).image (continuous_fst.sub continuous_snd)
  have compact := ht.prod (hz.prod ((isCompact_closedBall (0 : Fin n → S → ℝ) 1).prod
    (isCompact_closedBall (0 : S → Fin n → Fin n → ℝ) hi)))
  obtain ⟨B,hb⟩ := compact.exists_bound_of_continuousOn
    (continuous_translatedRate N ψ sm).continuousOn
  refine ⟨2 * |B|, by positivity, ?_⟩
  intro c hc z p A ha
  by_cases mem : z + c ∈ tsupport ψ
  · have hZ : z ∈ Z := ⟨(z+c,c),⟨mem,hc⟩,add_sub_cancel_right z c⟩
    let φ := fun x => ψ (x+c)
    have unit (v : Fin n → S → ℝ) (hv : ‖v‖ ≤ 1) : |rate N φ z v A| ≤ |B| := by
      have e := hb (c,z,v,A) ⟨hc,hZ,by simpa [Metric.mem_closedBall] using hv,
        by simpa [Metric.mem_closedBall] using ha.norm_le⟩
      exact (Real.norm_eq_abs _).symm.le.trans (e.trans (le_abs_self B))
    rcases le_or_gt ‖p‖ 1 with small | big
    · exact (unit p small).trans (by nlinarith only [abs_nonneg B, mul_nonneg (abs_nonneg B) (sq_nonneg ‖p‖)])
    have pos : 0 < ‖p‖ := zero_lt_one.trans big
    let v := ‖p‖⁻¹ • p
    have hv : ‖v‖ ≤ 1 := by
      rw [show v = ‖p‖⁻¹ • p from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
        inv_mul_cancel₀ pos.ne']
    have eq := rate_scale N φ z A v ‖p‖
    rw [show ‖p‖ • v = p from smul_inv_smul₀ pos.ne' p] at eq
    change |rate N φ z p A| ≤ _
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p‖)]
    have zero := unit 0 (by simp)
    have diff := (abs_sub _ _).trans (add_le_add (unit v hv) zero)
    nlinarith only [zero, mul_le_mul_of_nonneg_left diff (sq_nonneg ‖p‖), abs_nonneg B]
  · have no : z + c ∉ tsupport (fderiv ℝ ψ) := fun h => mem (tsupport_fderiv_subset ℝ h)
    rw [translatedRate_eq, fderiv_of_notMem_tsupport ℝ no, fderiv_of_notMem_tsupport ℝ mem]
    simp only [zero_apply, Finset.sum_const_zero, sub_zero, abs_zero]
    positivity

/-- Integrability survives measurable sampling of centers, states, square-root
gradients and diffusion tensors on a finite measure space. -/
theorem tensor_sampledVelocityInt {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (m : Measure X) [IsFiniteMeasure m] (lo hi : ℝ)
    (ψ : (S → ℝ) → ℝ) (sm : ContDiff ℝ 2 ψ) (sp : HasCompactSupport ψ)
    (c : Y → S → ℝ) (cc : Continuous c) (y : X → Y) (my : Measurable y)
    (z : X → S → ℝ) (mz : Measurable z) (p : X → Fin n → S → ℝ) (mp : Measurable p)
    (A : X → S → Fin n → Fin n → ℝ) (ma : Measurable A)
    (ell : ∀ᵐ x ∂m, Elliptic lo hi (A x)) (he : Integrable (fun x => ‖p x‖^2) m) :
    Integrable (fun x => rate N (fun q => ψ (q + c (y x))) (z x) (p x) (A x)) m := by
  obtain ⟨C,_,hC⟩ := tensor_translatedFisher (n := n) N lo hi ψ sm sp
    (range c) (isCompact_range cc)
  have bound := ((integrable_const (μ := m) (1 : ℝ)).add he).const_mul C
  have meas := (continuous_translatedRate (n := n) N ψ sm).measurable.comp
    ((cc.measurable.comp my).prodMk (mz.prodMk (mp.prodMk ma)))
  refine bound.mono' meas.aestronglyMeasurable ?_
  filter_upwards [ell] with x hx
  exact (Real.norm_eq_abs _).le.trans (hC (c (y x)) ⟨y x,rfl⟩ (z x) (p x) (A x) hx)

end SpatialRDAttractor.Entry
