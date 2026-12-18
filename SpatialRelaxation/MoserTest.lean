module

public import SpatialRelaxation.MomentTests
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
open Set Filter Topology Metric
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {S : Type*} [Fintype S]

set_option maxHeartbeats 500000 in
private theorem moser_jet (q : S → ℝ) (i : S) (m : ℕ) (z : S → ℝ)
    {g : (S → ℝ) → ℝ} (eq : g =ᶠ[𝓝 z] fun y => (y i-q i)^m) :
    (∀ v, fderiv ℝ g z v = (m:ℝ)*(z i-q i)^(m-1)*v i) ∧
    (∀ v w, fderiv ℝ (fderiv ℝ g) z v w =
      (m:ℝ)*((m-1:ℕ):ℝ)*(z i-q i)^(m-2)*v i*w i) := by
  let L : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have fd (x : S → ℝ) :
      fderiv ℝ (fun y : S → ℝ => (y i-q i)^m) x = ((m:ℝ)*(x i-q i)^(m-1)) • L := by
    rw [(((hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (q i)).pow m).fderiv,nsmul_eq_mul]
  refine ⟨?_,?_⟩
  · intro v
    rw [eq.fderiv_eq,fd]
    rfl
  intro v w
  have df : fderiv ℝ g =ᶠ[𝓝 z] fun x => ((m:ℝ)*(x i-q i)^(m-1)) • L := by
    filter_upwards [eventually_eventually_nhds.mpr eq] with y hy
    exact (Filter.EventuallyEq.fderiv_eq (show g =ᶠ[𝓝 y] _ from hy)).trans (fd y)
  have d := ((((hasFDerivAt_apply (𝕜 := ℝ) i z).sub_const (q i)).pow (m-1)).const_mul
    (m:ℝ)).smul_const L
  rw [df.fderiv_eq,d.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,
    nsmul_eq_mul,smul_eq_mul,L,ContinuousLinearMap.proj_apply, Nat.sub_sub]
  ring

set_option maxHeartbeats 800000 in
/-- The cutoff is constant on a neighborhood of the whole bounded range.
The first two variations therefore agree there with the uncut polynomial,
including at the equilibrium and at the two smallest exponents. -/
theorem moser_tests (q : S → ℝ) (R : ℝ) :
    ∃ φ : S → ℕ → (S → ℝ) → ℝ, ∀ i m,
      ContDiff ℝ ∞ (φ i m) ∧ HasCompactSupport (φ i m) ∧
      ∀ z, ‖z‖ ≤ R →
        (φ i m =ᶠ[𝓝 z] fun y => (y i-q i)^m) ∧
        (∀ v, fderiv ℝ (φ i m) z v = (m:ℝ)*(z i-q i)^(m-1)*v i) ∧
        (∀ v w, fderiv ℝ (fderiv ℝ (φ i m)) z v w =
          (m:ℝ)*((m-1:ℕ):ℝ)*(z i-q i)^(m-2)*v i*w i) := by
  obtain ⟨χ,sm,_,supp,one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_ball isClosed_closedBall
      (closedBall_subset_ball (x := (0 : S → ℝ)) (lt_add_one (R+1)))
  have kg : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R+1+1))
    rw [supp]
    exact ball_subset_closedBall
  let φ := fun (i : S) (m : ℕ) (x : S → ℝ) => χ x*(x i-q i)^m
  refine ⟨φ,?_⟩
  intro i m
  have t : ContDiff ℝ ∞ (fun x : S → ℝ => (x i-q i)^m) :=
    ((by fun_prop : ContDiff ℝ ∞ (fun x : S → ℝ => x i-q i))).pow m
  unfold φ
  refine ⟨?_,?_,?_⟩
  · exact sm.mul t
  · exact kg.mul_right (f' := fun x => (x i-q i)^m)
  intro z hz
  have eq : φ i m =ᶠ[𝓝 z] fun y => (y i-q i)^m := by
    have mem : closedBall (0 : S → ℝ) (R+1) ∈ 𝓝 z :=
      closedBall_mem_nhds_of_mem (by rw [mem_ball,dist_zero_right]; exact hz.trans_lt (lt_add_one R))
    filter_upwards [mem] with y hy
    simp only [φ,(one y).mp hy,one_mul]
  exact ⟨eq,moser_jet q i m z eq⟩

end SpatialRDAttractor.Entry

