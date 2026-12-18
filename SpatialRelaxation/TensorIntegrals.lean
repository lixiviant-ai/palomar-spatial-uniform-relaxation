module

public import SpatialRelaxation.TensorCoefficients
public import SpatialRelaxation.EulerScalarIntegrals

@[expose] public section
open MeasureTheory Set Real Filter
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T M L lo hi Z : ℝ} {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {v : ℝ × (Fin n → ℝ) → S → ℝ}
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    {η : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ × (Fin n → ℝ) → Fin n → ℝ}

private theorem tensor_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Y : Type*} [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Z : Type*} [Zero Z] {H : Y → Z} (kg : HasCompactSupport H)
    {F : Y → ℝ} (cf : Continuous F) (zero : ∀ y, H y = 0 → F y = 0)
    {w : X → Y} (mw : Measurable w) {r : X → ℝ} (ir : Integrable r μ) :
    Integrable (fun z => F (w z)*r z) μ := by
  have kf : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact kg
    intro z hz
    by_contra a
    exact hz (zero z (notMem_tsupport_iff_eventuallyEq.mp a).self_of_nhds)
  obtain ⟨C,hc⟩ := kf.exists_bound_of_continuous cf
  exact ir.bdd_mul (c := C) (cf.measurable.comp mw).aestronglyMeasurable
    (ae_of_all _ fun z => hc _)

set_option maxHeartbeats 900000 in
theorem tensor_integrals (D : TensorCoefficients U S lo hi Z) (A : ℝ) (N : Network S E)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) (mv : Measurable v)
    (mg : ∀ i, Measurable (g i))
    (mem : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    (me : Measurable η) (ma : Measurable a)
    (be : ∀ z, 0 ≤ z.1 → |η z| ≤ M) (ba : ∀ z, 0 ≤ z.1 → ∀ k, |a z k| ≤ L)
    (i : S) :
    let p := fun z => gradient (v z) (fun l j => g j z l)
    Integrable (fun z => (η z*fderiv ℝ φ (v z) (Pi.single i 1))*N.field (v z) i)
      (cylMeasure U T) ∧
    ∀ k, Integrable (fun z => (η z*fderiv ℝ (fderiv ℝ φ) (v z) (p z k) (Pi.single i 1) +
      fderiv ℝ φ (v z) (Pi.single i 1)*a z k)*((∑ l, D.A z i k l * p z l i) - D.b z k * (v z i - A))) (cylMeasure U T) := by
  intro p
  refine ⟨(euler_scalar_integrals N (fun _ => 1) sm kg mv mg mem me ma be ba i).1,?_⟩
  intro k
  let J := fderiv ℝ φ
  let H := fderiv ℝ J
  let e := fun j => (Pi.single j 1 : S → ℝ)
  have cd : Continuous J := sm.continuous_fderiv (by simp)
  have ch : Continuous H := (sm.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 := by
    unfold cylMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ hx => hx.1)
  have eb : ∀ᵐ z ∂cylMeasure U T, ‖η z‖ ≤ M := pos.mono fun z hz => be z hz
  have ab : ∀ᵐ z ∂cylMeasure U T, ‖a z k‖ ≤ L := pos.mono fun z hz => ba z hz k
  let W := fun z => η z*H (v z) (p z k) (e i) + J (v z) (e i)*a z k
  have weighted (F : (S → ℝ) → ℝ) (cf : Continuous F)
      (r : ℝ × (Fin n → ℝ) → ℝ) (mr : MemLp r 2 (cylMeasure U T)) :
      Integrable (fun z => W z * (F (v z) * r z)) (cylMeasure U T) := by
    let B := fun j y => H y (e j) (e i) * F y * (2 * √(y j))
    have term (j : S) (_ : j ∈ Finset.univ) :
        Integrable (fun z => B j (v z) * (g j z k * r z)) (cylMeasure U T) := by
      have c : Continuous (B j) := by unfold B; fun_prop
      exact tensor_weight (kg.fderiv ℝ) c (by intro y hy; simp [B,H,J,hy]) mv
        ((mem j k).integrable_mul mr)
    have it := (integrable_finsetSum _ term).bdd_mul me.aestronglyMeasurable eb
    let G := fun y => J y (e i) * F y
    have ca : Continuous G := by unfold G; fun_prop
    have ia := tensor_weight kg ca (by intro y hy; simp [G,J,hy]) mv
      (mr.integrable (by norm_num))
    have iw := ia.bdd_mul ((measurable_pi_apply k).comp ma).aestronglyMeasurable ab
    refine (it.add iw).congr (ae_of_all _ fun z => ?_)
    have split : H (v z) (p z k) (e i) = ∑ j, p z k j * H (v z) (e j) (e i) := by
      have h : p z k = ∑ j, p z k j • e j := by
        funext l
        simp [e,Finset.sum_apply,Pi.single_apply]
      conv => lhs; rw [h,map_sum,sum_apply]
      simp only [map_smul,smul_apply,smul_eq_mul]
    change η z * (∑ j, B j (v z)*(g j z k * r z)) + a z k * (G (v z)*r z) = W z * _
    unfold W
    rw [split,add_mul,mul_assoc (η z),Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg (η z * ·) (Finset.sum_congr rfl fun j _ => ?_)) ?_
    · unfold B p gradient
      ring
    unfold G
    ring
  have diff (l : Fin n) (_ : l ∈ Finset.univ) :
      Integrable (fun z => D.A z i k l * (W z * p z l i)) (cylMeasure U T) := by
    have m := (measurable_pi_apply l).comp ((measurable_pi_apply k).comp
      ((measurable_pi_apply i).comp D.ma))
    exact (weighted (fun y => 2 * √(y i)) (by fun_prop) _ (mem i l)).bdd_mul
      (c := hi) m.aestronglyMeasurable ((D.ell T).mono fun _ hz => hz.coeff_le i k l)
  have drift := (weighted (fun y => y i-A) (by fun_prop) (fun _ => 1) (memLp_const 1)).bdd_mul
    (c := Z) ((measurable_pi_apply k).comp D.mb).aestronglyMeasurable
    ((D.hb T).mono fun _ hz => hz k)
  refine ((integrable_finsetSum _ diff).sub drift).congr (ae_of_all _ fun z => ?_)
  change (∑ l, D.A z i k l * (W z * p z l i)) - D.b z k * (W z * ((v z i - A) * 1)) =
    W z * ((∑ l, D.A z i k l * p z l i) - D.b z k * (v z i - A))
  rw [mul_sub,Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun l _ => ?_) (by ring)
  ring

end SpatialRDAttractor.Entry
