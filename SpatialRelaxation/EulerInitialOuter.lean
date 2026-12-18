module

public import SpatialRelaxation.NeumannGradient
public import SpatialRelaxation.NeumannForm
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

/-- Compact support of the derivative gives global Lipschitz control
even when the test itself has a nonzero plateau. -/
theorem euler_initial_outer {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)] {S : Type*} [Fintype S]
    {φ : (S → ℝ) → ℝ} {M : ℝ} (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport (fderiv ℝ φ)) (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w u : (Fin n → ℝ) → S → ℝ,
      (∀ i, MemLp (fun x => w x i) 2 (domainMeasure U)) →
      (∀ i, MemLp (fun x => u x i) 2 (domainMeasure U)) →
      ∀ η : (Fin n → ℝ) → ℝ, Measurable η → (∀ x, |η x| ≤ M) →
      ∀ δ : ℝ, 0 ≤ δ → (∀ i, (∫ x, |w x i-u x i| ∂domainMeasure U) ≤ δ) →
      |(∫ x, φ (w x) * η x ∂domainMeasure U) -
        (∫ x, φ (u x) * η x ∂domainMeasure U)| ≤ C*δ := by
  obtain ⟨B,hB⟩ := kg.exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  have lip (y z : S → ℝ) : |φ y-φ z| ≤ |B| * ∑ i, |y i-z i| := by
    have h := (convex_univ (𝕜 := ℝ) (E := S → ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => sm.differentiable (by simp) x) (fun x _ => (hB x).trans (le_abs_self B))
      (mem_univ z) (mem_univ y)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg B))
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
    exact Finset.single_le_sum (f := fun i => |y i-z i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  refine ⟨|B| * M * (Fintype.card S : ℝ),by positivity,?_⟩
  intro w u mw mu η me be δ _ err
  have pair (f : (Fin n → ℝ) → S → ℝ)
      (mf : ∀ i, MemLp (fun x => f x i) 2 (domainMeasure U)) :
      Integrable (fun x => φ (f x)*η x) (domainMeasure U) := by
    have af : AEMeasurable f (domainMeasure U) :=
      aemeasurable_pi_iff.mpr fun i => (mf i).aemeasurable
    have i₁ (i) : Integrable (fun x => |f x i|) (domainMeasure U) :=
      ((mf i).integrable (by norm_num)).abs
    have ip : Integrable (fun x => φ (f x)) (domainMeasure U) := by
      refine (((integrable_finsetSum Finset.univ (fun i _ => i₁ i)).const_mul |B|).add
        (integrable_const |φ 0|)).mono'
          (sm.continuous.comp_aestronglyMeasurable af.aestronglyMeasurable) ?_
      filter_upwards with x
      have h := lip (f x) 0
      simp only [Pi.zero_apply,sub_zero] at h
      exact (norm_le_norm_sub_add (φ (f x)) (φ 0)).trans (add_le_add h le_rfl)
    simp_rw [mul_comm (φ _)]
    exact ip.bdd_mul (c := M) me.aestronglyMeasurable (ae_of_all _ be)
  have idiff (i) : Integrable (fun x => |w x i-u x i|) (domainMeasure U) :=
    (((mw i).sub (mu i)).integrable (by norm_num)).abs
  have total := integrable_finsetSum Finset.univ (fun i _ => idiff i)
  rw [← integral_sub (pair w mw) (pair u mu)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, |B| * M * ∑ i, |w x i-u x i| ∂domainMeasure U := by
      apply integral_mono ((pair w mw).sub (pair u mu)).abs (total.const_mul _)
      intro x
      change |φ (w x)*η x-φ (u x)*η x| ≤ |B| * M * ∑ i, |w x i-u x i|
      rw [← sub_mul,abs_mul,mul_right_comm (|B|) M]
      exact mul_le_mul (lip _ _) (be _) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => idiff i),mul_assoc (|B| * M) _ δ]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => err i)

end SpatialRDAttractor.Entry
