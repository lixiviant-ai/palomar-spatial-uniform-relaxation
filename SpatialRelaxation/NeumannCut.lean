module

public import SpatialRelaxation.Weak
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S]

noncomputable def cutCoordinate (q : S → ℝ) (χ : (S → ℝ) → ℝ) (i : S) (z : S → ℝ) :=
  χ z * ((z i-q i) / Real.sqrt (q i))

theorem cutCoordinate_fderiv {q z : S → ℝ} {χ : (S → ℝ) → ℝ}
    (h : χ =ᶠ[𝓝 z] 1) (i : S) (v : S → ℝ) :
    fderiv ℝ (cutCoordinate q χ i) z v = v i / Real.sqrt (q i) := by
  have e : cutCoordinate q χ i =ᶠ[𝓝 z] fun y => (y i-q i) * (Real.sqrt (q i))⁻¹ := by
    filter_upwards [h] with y hy
    simp only [cutCoordinate,hy,Pi.one_apply,one_mul,div_eq_mul_inv]
  rw [e.fderiv_eq,(((hasFDerivAt_apply (𝕜 := ℝ) i z).sub_const (q i)).mul_const
    (Real.sqrt (q i))⁻¹).fderiv,div_eq_mul_inv]
  simp [mul_comm]

/-- The outer shell test is identically one wherever differentiation
of the cutoff can mix diffusion coefficients. -/
theorem neumann_cut (q : S → ℝ) :
    ∃ χ ζ : (S → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (χ =ᶠ[𝓝 q] 1) ∧ (ζ =ᶠ[𝓝 q] 0) ∧
      (∀ z, χ z ∈ Icc (0:ℝ) 1 ∧ ζ z ∈ Icc (0:ℝ) 1) ∧
      (∀ i, ContDiff ℝ ∞ (cutCoordinate q χ i) ∧ HasCompactSupport (cutCoordinate q χ i)) ∧
      ∀ z, ζ z ≠ 1 → ∀ (i : S) (n : ℕ) (d : S → ℝ) (g : Fin n → S → ℝ) (k : Fin n),
        fderiv ℝ (cutCoordinate q χ i) z
          (diffusion (fun j a b => if a = b then d j else 0) g k) =
        d i * fderiv ℝ (cutCoordinate q χ i) z (g k) := by
  let a : ContDiffBump q := ⟨1,2,by norm_num,by norm_num⟩
  let χ : ContDiffBump q := ⟨3,4,by norm_num,by norm_num⟩
  let b : ContDiffBump q := ⟨5,6,by norm_num,by norm_num⟩
  let ζ := fun z => b z * (1-a z)
  refine ⟨χ,ζ,χ.contDiff,χ.hasCompactSupport,b.contDiff.mul (contDiff_const.sub a.contDiff),
    b.hasCompactSupport.mul_right,χ.eventuallyEq_one,?_,?_,?_,?_⟩
  · filter_upwards [a.eventuallyEq_one] with z hz
    simp [ζ,hz]
  · intro z
    exact ⟨⟨χ.nonneg,χ.le_one⟩,mul_nonneg b.nonneg (sub_nonneg.mpr a.le_one),
      (mul_le_of_le_one_right b.nonneg (sub_le_self _ a.nonneg)).trans b.le_one⟩
  · intro i
    refine ⟨χ.contDiff.mul ?_,χ.hasCompactSupport.mul_right⟩
    fun_prop
  intro z hz i n d g k
  by_cases near : dist z q < 3
  · have h : (χ : (S → ℝ) → ℝ) =ᶠ[𝓝 z] 1 := χ.eventuallyEq_one_of_mem_ball near
    rw [cutCoordinate_fderiv h,cutCoordinate_fderiv h]
    simp [diffusion,ite_mul,mul_div_assoc]
  have far : 4 < dist z q := by
    by_contra! le
    have az : a z = 0 := a.zero_of_le_dist (show 2 ≤ dist z q by linarith)
    have bz : b z = 1 := b.one_of_mem_closedBall (show dist z q ≤ 5 by linarith)
    exact hz (by simp [ζ,az,bz])
  have off : cutCoordinate q χ i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds far)]
      with y hy
    have yz : χ y = 0 := χ.zero_of_le_dist (show (4:ℝ) < dist y q from hy).le
    simp [cutCoordinate,yz]
  rw [off.fderiv_eq]
  simp

end SpatialRDAttractor.Entry
