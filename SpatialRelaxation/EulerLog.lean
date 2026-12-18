module

public import SpatialRelaxation.NeumannChainBase
public import SpatialRelaxation.ConeTest
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
open MeasureTheory Set Metric Filter Topology
namespace SpatialRDAttractor.Entry

set_option maxHeartbeats 600000 in
/-- Extend the regularized entropy slope off the concentration interval.
The outer cutoff vanishes on a neighborhood of the logarithmic singularity. -/
private theorem log_cut (K : ℝ) {δ q : ℝ} (dp : 0 < δ) (qp : 0 < q) :
    ∃ f : (Unit → ℝ) → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      ∀ z : Unit → ℝ, z () ∈ Icc (0 : ℝ) K →
        f z = Real.log ((z () + δ)/q) ∧
        ∀ v, fderiv ℝ f z v = v () / (z () + δ) := by
  let c : Unit → ℝ := fun _ => |K|
  obtain ⟨χ,sm,_,supp,one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_ball isClosed_closedBall
      (closedBall_subset_ball (x := c) (show |K| + δ/4 < |K| + δ/2 by linarith))
  have kg : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (|K|+δ/2))
    rw [supp]
    exact ball_subset_closedBall
  let g := fun x : Unit → ℝ => Real.log (x () + δ) - Real.log q
  let f := fun x => χ x * g x
  refine ⟨f,?_,kg.mul_right (f' := g),?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x () + δ = 0
    · have lt : |K| + δ/2 < dist x c := by
        have a := dist_le_pi_dist x c ()
        rw [Real.dist_eq] at a
        change |x () - (|K|)| ≤ dist x c at a
        linarith [neg_le_abs (x () - |K|)]
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(show ContinuousAt (fun y => dist y c) x by fun_prop).eventually (lt_mem_nhds lt)] with y hy
      have ny : y ∉ Function.support χ := by
        rw [supp,mem_ball]
        exact not_lt.mpr (le_of_lt hy)
      simp [f, show χ y = 0 from not_not.mp ny]
    exact sm.contDiffAt.mul ((((contDiff_apply ℝ (fun _ : Unit => ℝ) ()).contDiffAt.add
      contDiffAt_const).log hx).sub contDiffAt_const)
  intro z hz
  have mem : closedBall c (|K|+δ/4) ∈ 𝓝 z := by
    apply closedBall_mem_nhds_of_mem
    rw [mem_ball,dist_eq_norm]
    apply (pi_norm_lt_iff (by positivity)).mpr
    intro i
    cases i
    change ‖z () - |K|‖ < _
    rw [Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hz.1,hz.2,le_abs_self K,abs_nonneg K]
  have eq : f =ᶠ[𝓝 z] g := by
    filter_upwards [mem] with y hy
    simp [f,(one y).mp hy]
  have nz := (add_pos_of_nonneg_of_pos hz.1 dp).ne'
  refine ⟨eq.eq_of_nhds.trans (Real.log_div nz qp.ne').symm,?_⟩
  intro v
  have dg := ((((hasFDerivAt_apply (𝕜 := ℝ) () z).add_const δ).log nz).sub_const
    (Real.log q))
  rw [eq.fderiv_eq,show fderiv ℝ g z = _ from dg.fderiv]
  simp [div_eq_mul_inv,mul_comm]

theorem euler_log {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {u : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} {K δ q : ℝ}
    (h : SobolevGradient (domainMeasure U) u p)
    (box : ∀ᵐ x ∂domainMeasure U, u x ∈ Icc (0:ℝ) K) (dp : 0 < δ) (qp : 0 < q) :
    SobolevGradient (domainMeasure U) (fun x => Real.log ((u x + δ)/q))
      (fun x i => p x i / (u x + δ)) := by
  obtain ⟨f,sm,kg,eq⟩ := log_cut K dp qp
  obtain ⟨w,hw,ha⟩ := (form_vector_chain (v := fun x (_ : Unit) => u x)
    (p := fun x i _ => p x i) (fun _ => h) sm kg).exists_form
  apply (mem_neumannForm_iff (v := w.val) (f := fun x => Real.log ((u x + δ)/q))
    (a := fun x i => p x i / (u x + δ)) ?_ ?_).mp w.property
  · refine hw.trans ?_
    filter_upwards [box] with x hx using (eq (fun _ => u x) hx).1
  intro i
  refine (ha i).trans ?_
  filter_upwards [box] with x hx using (eq (fun _ => u x) hx).2 (fun _ => p x i)

end SpatialRDAttractor.Entry
