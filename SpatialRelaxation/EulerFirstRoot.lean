module

public import SpatialRelaxation.EulerSigned
public import SpatialRelaxation.EulerRootField
public import SpatialRelaxation.EulerTestsAE

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Express the first-order diffusion term against the regularized
square-root gradients, using the profile at the end of the diffusion step. -/
theorem EulerPath.first_root {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {E : Type*} [Fintype E] {N : Network S E}
    {q d : S → ℝ} {τ H : ℝ} (p : EulerPath U N q d τ H) (φ : (S → ℝ) → ℝ)
    (a : ℕ → (Fin n → ℝ) → Fin n → ℝ) (T : ℝ) :
    ∀ᵐ z ∂cylMeasure U T,
      eulerFirst d φ (p.g ⌊z.1/τ⌋₊) (a ⌊z.1/τ⌋₊) z.2 =
        ∑ k, ∑ i, p.rootField i z k * (d i * 2 * √(p.profile z i+τ) *
          a ⌊z.1/τ⌋₊ z.2 k * fderiv ℝ φ (p.profile z) (Pi.single i 1)) := by
  filter_upwards [p.cyl_nn T] with z hz
  let j := ⌊z.1/τ⌋₊
  have eq : p.profile z = (fun i => formInclusion U (p.g j i) z.2) :=
    congrFun (p.pair j).1 z.2
  unfold eulerFirst
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  have r : 0 < √(p.profile z i+τ) := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hz i) p.tp)
  change d i * (p.g j i).val.snd k z.2 * a j z.2 k *
    fderiv ℝ φ (fun l => formInclusion U (p.g j l) z.2) (Pi.single i 1) =
      (p.g j i).val.snd k z.2 / (2 * √(p.profile z i+τ)) *
        (d i * 2 * √(p.profile z i+τ) * a j z.2 k * fderiv ℝ φ (p.profile z) (Pi.single i 1))
  rw [← eq]
  field_simp

/-- Compactness bounds the coefficient uniformly, including the limit
at zero shift and the boundary of the nonnegative cone. -/
theorem euler_first_bound (d : S → ℝ) {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (i : S) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : S → ℝ) (τ b : ℝ), 0 ≤ τ → τ ≤ 1 → |b| ≤ M →
      |d i * 2 * √(y i + τ) * b * fderiv ℝ φ y (Pi.single i 1)| ≤ C := by
  let F := fun y => fderiv ℝ φ y (Pi.single i 1)
  have cf : Continuous F := (sm.continuous_fderiv (by simp)).clm_apply continuous_const
  have kf : HasCompactSupport F := kg.fderiv_apply ℝ (Pi.single i 1)
  let G := fun p : (S → ℝ) × ℝ × ℝ =>
    d i * 2 * √(p.1 i + p.2.1) * p.2.2 * F p.1
  have cg : Continuous G := by unfold G; fun_prop
  have K : IsCompact (tsupport F ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (-M) M)) :=
    IsCompact.prod kf (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨A,hA⟩ := K.exists_bound_of_continuousOn cg.continuousOn
  refine ⟨|A|+1,by positivity,?_⟩
  intro y τ b t0 t1 hb
  change |d i * 2 * √(y i + τ) * b * F y| ≤ _
  by_cases hy : y ∈ tsupport F
  · rw [← Real.norm_eq_abs]
    exact (hA (y,τ,b) ⟨hy,⟨t0,t1⟩,abs_le.mp hb⟩).trans
      ((le_abs_self _).trans (lt_add_one _).le)
  rw [image_eq_zero_of_notMem_tsupport hy,mul_zero,abs_zero]
  positivity

end SpatialRDAttractor.Entry
