module

public import SpatialRelaxation.TensorCoefficients
public import SpatialRelaxation.EulerAmbientTest
public import SpatialRelaxation.HomogeneousWeak

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} {lo hi Z : ℝ}

private theorem tensor_slice_zero (D : TensorCoefficients U S lo hi Z)
    {T : ℝ} {η : ℝ × (Fin n → ℝ) → ℝ} (sm : ContDiff ℝ ∞ η)
    (kg : HasCompactSupport η) (off : ∀ t ≥ T, ∀ x, η (t,x) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), ∀ c : ℝ,
      (∫ x, (fderiv ℝ η (t,x) (1,0) + fderiv ℝ η (t,x) (0,D.b (t,x))) * c ∂domainMeasure U) =
        ∫ x, fderiv ℝ η (t,x) (1,0) * c ∂domainMeasure U := by
  obtain ⟨_,L,_,_,_,dt,_,_,grad,_,dte⟩ := euler_ambient_test (U := U) sm kg off
  have sub : Ioc (0:ℝ) T ⊆ Ico (0:ℝ) (T+1) := fun _ hx =>
    ⟨hx.1.le,hx.2.trans_lt (lt_add_one _)⟩
  have hh := ae_mono (Measure.restrict_mono sub le_rfl)
    (Measure.ae_ae_of_ae_prod (D.hb (T+1)))
  have dx := ae_mono (Measure.restrict_mono
    (show Ioc (0:ℝ) T ⊆ Ici 0 from fun _ h => h.1.le) le_rfl) D.div
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hh,dx] with t ht hb div c
  let a := fun x (k : Fin n) => fderiv ℝ η (t,x) (0,Pi.single k 1)
  have hg := grad t ht.1.le
  obtain ⟨w,_,hw⟩ := hg.exists_form
  have it : Integrable (fun x => fderiv ℝ η (t,x) (1,0)) (domainMeasure U) := by
    have ct := ((sm.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := ((1:ℝ),(0:Fin n → ℝ))))).comp
        (continuous_const (y := t) |>.prodMk continuous_id')
    refine Integrable.of_bound ct.aestronglyMeasurable L (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,← dte]
    exact dt t ht.1.le x
  have ia (k : Fin n) (_ : k ∈ Finset.univ) :
      Integrable (fun x => D.b (t,x) k * a x k) (domainMeasure U) :=
    ((hg.2.1 k).integrable (by norm_num)).bdd_mul (c := Z)
      ((measurable_pi_apply k).comp (D.mb.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (hb.mono fun _ h => h k)
  have e (x) : fderiv ℝ η (t,x) (0,D.b (t,x)) = ∑ k, D.b (t,x) k * a x k := by
    have ex : ((0:ℝ),D.b (t,x)) = ∑ k, D.b (t,x) k • ((0,Pi.single k 1) : ℝ × (Fin n → ℝ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      simp only [Prod.snd_sum,Prod.smul_snd,← Pi.single_smul',smul_eq_mul,mul_one,
        Finset.univ_sum_single]
    rw [ex]
    simp only [map_sum,map_smul,smul_eq_mul,a]
  have z : (∑ k, ∫ x, D.b (t,x) k * a x k ∂domainMeasure U) = 0 := by
    rw [← div w]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [hw k] with x hx
    rw [hx]
  simp_rw [e]
  rw [integral_mul_const,integral_mul_const,integral_add it (integrable_finsetSum _ ia),
    integral_finsetSum _ ia,z,add_zero]

/-- Transport and diffusion can be prescribed without changing a spatially
constant weak solution with zero gradient. -/
theorem tensor_homogeneous_weak [Fintype S] [Fintype E] (D : TensorCoefficients U S lo hi Z)
    {N : Network S E} {u : ℝ → S → ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    (weak : WeakIdentity (domainMeasure U) N A (fun _ _ => 0)
      (fun _ => u 0) (fun t _ => u t) (fun _ _ => 0)) :
    WeakIdentity (domainMeasure U) N (fun t x => D.A (t,x)) (fun t x => D.b (t,x))
      (fun _ => u 0) (fun t _ => u t) (fun _ _ => 0) := by
  intro φ sm kg T tp η smooth supp off
  have h := weak φ sm kg T tp η smooth supp off
  have gz (z : S → ℝ) : gradient z (0 : Fin n → S → ℝ) = 0 := by
    ext
    simp [gradient]
  have dz (B : S → Fin n → Fin n → ℝ) (k : Fin n) : diffusion B 0 k = 0 := by
    ext
    simp [diffusion]
  simp only [rate,gz,dz,Pi.zero_apply,map_zero,mul_zero,Finset.sum_const_zero,
    sub_zero,show ((0:ℝ),(0:Fin n → ℝ)) = 0 from rfl,add_zero] at h ⊢
  refine h.trans (congrArg₂ (· - ·) rfl ?_)
  rw [intervalIntegral.integral_of_le tp.le,intervalIntegral.integral_of_le tp.le]
  exact integral_congr_ae ((tensor_slice_zero D smooth supp off).mono
    fun t ht => (ht (φ (u t))).symm)

end SpatialRDAttractor.Entry
