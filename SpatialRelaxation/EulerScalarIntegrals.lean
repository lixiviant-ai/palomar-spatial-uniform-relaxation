module

public import SpatialRelaxation.EulerCapFlux
public import SpatialRelaxation.Equilibrium

@[expose] public section
open MeasureTheory Set Real Filter
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T M L : ℝ} {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {v : ℝ × (Fin n → ℝ) → S → ℝ}
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    {η : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ × (Fin n → ℝ) → Fin n → ℝ}

private theorem scalar_weight {X : Type*} [MeasurableSpace X] {μ : Measure X}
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

set_option maxHeartbeats 600000 in
theorem euler_scalar_integrals (N : Network S E) (d : S → ℝ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) (mv : Measurable v)
    (_mg : ∀ i, Measurable (g i))
    (mem : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    (me : Measurable η) (ma : Measurable a)
    (be : ∀ z, 0 ≤ z.1 → |η z| ≤ M) (ba : ∀ z, 0 ≤ z.1 → ∀ k, |a z k| ≤ L)
    (i : S) :
    let p := fun z => gradient (v z) (fun l j => g j z l)
    Integrable (fun z => (η z*fderiv ℝ φ (v z) (Pi.single i 1))*N.field (v z) i)
      (cylMeasure U T) ∧
    ∀ k, Integrable (fun z => (η z*fderiv ℝ (fderiv ℝ φ) (v z) (p z k) (Pi.single i 1) +
      fderiv ℝ φ (v z) (Pi.single i 1)*a z k)*(d i*p z k i)) (cylMeasure U T) := by
  intro p
  let D := fderiv ℝ φ
  let H := fderiv ℝ D
  let e := fun j => (Pi.single j 1 : S → ℝ)
  have cd : Continuous D := sm.continuous_fderiv (by simp)
  have ch : Continuous H := (sm.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 := by
    unfold cylMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ hx => hx.1)
  have eb : ∀ᵐ z ∂cylMeasure U T, ‖η z‖ ≤ M := pos.mono fun z hz => be z hz
  constructor
  · let F := fun y => D y (e i) * N.field y i
    have c : Continuous F := (cd.clm_apply continuous_const).mul
      ((continuous_apply i).comp N.continuousField)
    have ie : Integrable η (cylMeasure U T) :=
      (integrable_const M).mono' me.aestronglyMeasurable eb
    refine (scalar_weight kg c (by intro y hy; simp [F,D,hy]) mv ie).congr
      (ae_of_all _ fun z => ?_)
    unfold F D e
    ring
  intro k
  let B := fun j y => H y (e j) (e i) * (d i * 2 * √(y i)) * (2 * √(y j))
  have term (j : S) (_ : j ∈ Finset.univ) :
      Integrable (fun z => B j (v z) * (g j z k * g i z k)) (cylMeasure U T) := by
    have c : Continuous (B j) := by unfold B; fun_prop
    exact scalar_weight (kg.fderiv ℝ) c (by intro y hy; simp [B,H,D,hy]) mv
      ((mem j k).integrable_mul (mem i k))
  have it := (integrable_finsetSum _ term).bdd_mul me.aestronglyMeasurable eb
  let A := fun y => D y (e i) * (d i * 2 * √(y i))
  have ca : Continuous A := by unfold A; fun_prop
  have ia := scalar_weight kg ca (by intro y hy; simp [A,D,hy]) mv
    ((mem i k).integrable (by norm_num))
  have ab : ∀ᵐ z ∂cylMeasure U T, ‖a z k‖ ≤ L := pos.mono fun z hz => ba z hz k
  have iw := ia.bdd_mul ((measurable_pi_apply k).comp ma).aestronglyMeasurable ab
  refine (it.add iw).congr (ae_of_all _ fun z => ?_)
  have split : H (v z) (p z k) (e i) = ∑ j, p z k j * H (v z) (e j) (e i) := by
    have h : p z k = ∑ j, p z k j • e j := by
      funext l
      simp [e,Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [h,map_sum,sum_apply]
    simp only [map_smul,smul_apply,smul_eq_mul]
  change η z * (∑ j, B j (v z)*(g j z k * g i z k)) + a z k * (A (v z)*g i z k) =
    (η z*H (v z) (p z k) (e i) + D (v z) (e i)*a z k)*(d i*p z k i)
  rw [split,add_mul,mul_assoc (η z),Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg (η z * ·) (Finset.sum_congr rfl fun j _ => ?_)) ?_
  · unfold B p gradient
    ring
  unfold A p gradient
  ring

end SpatialRDAttractor.Entry
