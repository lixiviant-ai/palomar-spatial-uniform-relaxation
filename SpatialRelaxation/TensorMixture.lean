module

public import SpatialRelaxation.TensorSample

/-! Commutation of the tensor-valued diffusion operator with a smooth
signed mixture of product tests. Adapted from Spatial.Part02 of the
Apache-2.0 conservative companion. -/

@[expose] public section

open MeasureTheory Set Filter
open SpatialBarrier (jetIntegrable SmoothMixture frozenFactor mixtureKernel
  mixtureSlice sampleVelocity spatialRate)
namespace SpatialRDAttractor.Entry

variable {Y S E : Type*} [MeasurableSpace Y] [Fintype S] [Fintype E] {n : ℕ}

private theorem jetApply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {ν : Measure Y} {f : Y → A →L[ℝ] B}
    (h : jetIntegrable f ν) (x : A) : jetIntegrable (fun y => f y x) ν :=
  (ContinuousLinearMap.apply ℝ B x).integrable_comp h

/-- All derivatives with respect to one sample can pass inside the mixture. -/
theorem tensor_velocityIntegral (ν : Measure Y) (F : Y → (S → ℝ) → ℝ)
    (h : SmoothMixture ν F) (N : Network S E) (A : S → Fin n → Fin n → ℝ)
    (u : S → ℝ) (p : Fin n → S → ℝ) :
    rate N (fun z => ∫ y, F y z ∂ν) u p A =
      ∫ y, rate N (F y) u p A ∂ν := by
  obtain ⟨H, hi, hh⟩ := h.bound
  have d1 : fderiv ℝ (fun z => ∫ y, F y z ∂ν) =
      fun z => ∫ y, fderiv ℝ (F y) z ∂ν := by
    funext z
    apply HasFDerivAt.fderiv
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => F y x) (F' := fun x y => fderiv ℝ (F y) x)
      (s := univ) univ_mem (Eventually.of_forall fun x => (h.int x).aestronglyMeasurable)
      (h.int z) (h.first z).aestronglyMeasurable
      (hh.mono fun y hy x _ => (hy x).1) hi ?_
    exact Eventually.of_forall fun y x _ =>
      ((h.smooth y).differentiable (by norm_num) x).hasFDerivAt
  have d2 : fderiv ℝ (fun z => ∫ y, fderiv ℝ (F y) z ∂ν) u =
      ∫ y, fderiv ℝ (fderiv ℝ (F y)) u ∂ν := by
    apply HasFDerivAt.fderiv
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x y => fderiv ℝ (F y) x)
      (F' := fun x y => fderiv ℝ (fderiv ℝ (F y)) x)
      (s := univ) univ_mem (Eventually.of_forall fun x => (h.first x).aestronglyMeasurable)
      (h.first u) (h.second u).aestronglyMeasurable
      (hh.mono fun y hy x _ => (hy x).2) hi ?_
    exact Eventually.of_forall fun y x _ =>
      (((h.smooth y).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  let g := gradient u p
  let w := diffusion A g
  have ip : Integrable (fun y => fderiv ℝ (F y) u (N.field u)) ν :=
    (ContinuousLinearMap.apply ℝ ℝ (N.field u)).integrable_comp (h.first u)
  have ij (k : Fin n) : jetIntegrable
      (fun y => fderiv ℝ (fderiv ℝ (F y)) u (g k)) ν :=
    jetApply (h.second u) (g k)
  have ik (k : Fin n) (_ : k ∈ Finset.univ) : Integrable
      (fun y => fderiv ℝ (fderiv ℝ (F y)) u (g k) (w k)) ν :=
    jetApply (ij k) (w k)
  unfold rate
  rw [d1, d2, ContinuousLinearMap.integral_apply (h.first u),
    integral_sub ip (integrable_finsetSum _ ik), integral_finsetSum _ ik]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.integral_apply (h.second u), ContinuousLinearMap.integral_apply (ij k)]

theorem rate_smul (N : Network S E) (A : S → Fin n → Fin n → ℝ)
    (φ : (S → ℝ) → ℝ) (u : S → ℝ) (p : Fin n → S → ℝ) (a : ℝ) :
    rate N (a • φ) u p A = a * rate N φ u p A := by
  unfold rate
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := φ) a,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ φ) a]
  simp only [Pi.smul_apply, smul_apply,
    smul_eq_mul, mul_sub, Finset.mul_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensor_kernelSliceRate (ν : Measure Y) (w : Y → ℝ) (φ : Y → ι → (S → ℝ) → ℝ)
    (N : Network S E) (A : ι → S → Fin n → Fin n → ℝ) (z : ι → S → ℝ)
    (p : ι → Fin n → S → ℝ)
    (h : ∀ i, SmoothMixture ν (frozenFactor w φ z i))
    (hi : ∀ i, Integrable (fun y => rate N
      (frozenFactor w φ z i y) (z i) (p i) (A i)) ν) :
    (∫ y, w y * ∑ i : ι, ∏ j : ι,
      (if j = i then rate N (φ y j) (z j) (p j) (A j) else φ y j (z j)) ∂ν) =
    ∑ i, rate N (fun q => ∫ y, frozenFactor w φ z i y q ∂ν) (z i) (p i) (A i) := by
  have step (i : ι) := tensor_velocityIntegral ν _ (h i) N (A i) (z i) (p i)
  simp_rw [step]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ite_eq_left rfl]
  unfold frozenFactor
  rw [rate_smul, ← mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1

/-- A spatial tensor field may be evaluated separately at each sampled point. -/
theorem tensor_mixtureRate {Ω : Type*} (ν : Measure Y) (w : Y → ℝ)
    (φ : Y → ι → (S → ℝ) → ℝ) (N : Network S E)
    (A : ℝ → Ω → S → Fin n → Fin n → ℝ) (u : ℝ → Ω → S → ℝ)
    (p : ℝ → Ω → Fin n → S → ℝ) (t : ℝ) (x : ι → Ω)
    (h : ∀ i, SmoothMixture ν (frozenFactor w φ (u t ∘ x) i))
    (hi : ∀ i, Integrable (fun y => rate N
      (frozenFactor w φ (u t ∘ x) i y) (u t (x i)) (p t (x i)) (A t (x i))) ν) :
    (∫ y, sampleVelocity w (fun y i r a => φ y i (u r a))
      (fun y i r a => rate N (φ y i) (u r a) (p r a) (A r a)) t y x ∂ν) =
      sampleRate N (mixtureKernel ν w φ) (u t ∘ x) (p t ∘ x) (A t ∘ x) := by
  unfold sampleRate
  simp_rw [mixtureSlice]
  rw [← tensor_kernelSliceRate ν w φ N (A t ∘ x) (u t ∘ x) (p t ∘ x) h hi]
  simp only [sampleVelocity, spatialRate, ite_apply, Function.comp_apply]

end SpatialRDAttractor.Entry
