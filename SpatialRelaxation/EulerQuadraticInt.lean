module

public import SpatialRelaxation.EulerCapDefect

@[expose] public section
open MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

theorem euler_quadratic_int {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S] {φ : (S → ℝ) → ℝ}
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (d : S → ℝ)
    (g : S → neumannForm U) : Integrable (eulerQuadratic d φ g) (domainMeasure U) := by
  let z := fun x i => formInclusion U (g i) x
  let r := fun k x i => (g i).val.snd k x
  let H := fderiv ℝ (fderiv ℝ φ)
  let e := fun j => (Pi.single j 1 : S → ℝ)
  have ch : Continuous H := (sm.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero
  have mz : Measurable z := Measurable.of_eval fun i =>
    (Lp.stronglyMeasurable (formInclusion U (g i))).measurable
  refine integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun i _ => ?_
  let b := fun j x => H (z x) (e j) (e i)
  have term (j : S) (_ : j ∈ Finset.univ) :
      Integrable (fun x => b j x * (d i * (r k x i * r k x j))) (domainMeasure U) := by
    have cj : Continuous (fun y => H y (e j)) := ch.clm_apply continuous_const
    obtain ⟨C,hC⟩ := ((kg.fderiv ℝ).fderiv_apply ℝ (e j)).exists_bound_of_continuous cj
    have mb : Measurable (b j) := (cj.clm_apply continuous_const).measurable.comp mz
    refine (((Lp.memLp ((g i).val.snd k)).integrable_mul (Lp.memLp ((g j).val.snd k))).const_mul
      (d i)).bdd_mul (c := C * ‖e i‖) mb.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact ((H (z x) (e j)).le_opNorm (e i)).trans
      (mul_le_mul_of_nonneg_right (hC (z x)) (norm_nonneg _))
  refine (integrable_finsetSum _ term).congr (ae_of_all _ fun x => ?_)
  change ∑ j, b j x * (d i * (r k x i * r k x j)) = d i * r k x i * H (z x) (r k x) (e i)
  have eq : r k x = ∑ j, r k x j • e j := by
    funext l
    simp [e,Finset.sum_apply,Pi.single_apply]
  conv => rhs; arg 2; arg 1; rw [eq]
  rw [map_sum,sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [b,map_smul,smul_apply,smul_eq_mul]
  ring

end SpatialRDAttractor.Entry
