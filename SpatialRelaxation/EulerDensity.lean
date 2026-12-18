module

public import SpatialRelaxation.EulerFlux

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]

noncomputable def eulerDensity (g : S → neumannForm U) (x : Fin n → ℝ) :=
  ∑ k, floorSum (fun j => formInclusion U (g j) x) (fun j => (g j).val.snd k x)

theorem euler_density (g : S → neumannForm U)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ j, 0 ≤ formInclusion U (g j) x) :
    Integrable (eulerDensity g) (domainMeasure U) ∧
    (∫ x, eulerDensity g x ∂domainMeasure U) = ∑ j, eulerCost (g j) 1 := by
  let t := fun j k x => ((g j).val.snd k x)^2 / (formInclusion U (g j) x+1)
  have it (j k) : Integrable (t j k) (domainMeasure U) := by
    refine (Lp.memLp ((g j).val.snd k)).integrable_sq.mono' ?_ ?_
    · exact (((Lp.stronglyMeasurable _).measurable.pow_const (2:ℕ)).div
        ((Lp.stronglyMeasurable _).measurable.add_const 1)).aestronglyMeasurable
    filter_upwards [nn] with x hx
    have p : 1 ≤ formInclusion U (g j) x + 1 := le_add_of_nonneg_left (hx j)
    unfold t
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans p))]
    exact div_le_self (sq_nonneg _) p
  have eq : eulerDensity g = fun x => ∑ j, ∑ k, t j k x := by
    funext x
    exact Finset.sum_comm
  rw [eq]
  have ii (j) := integrable_finsetSum Finset.univ fun k _ => it j k
  exact ⟨integrable_finsetSum _ fun j _ => ii j,integral_finsetSum _ fun j _ => ii j⟩

theorem euler_integrate (g : S → neumannForm U)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ j, 0 ≤ formInclusion U (g j) x)
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    {H : (Fin n → ℝ) → Fin n → ℝ} {C : ℝ}
    (bound : ∀ᵐ x ∂domainMeasure U, ∀ k, |H x k| ≤ C * ((a x k)^2 +
      floorSum (fun j => formInclusion U (g j) x) (fun j => (g j).val.snd k x))) :
    |∫ x, ∑ k, H x k ∂domainMeasure U| ≤
      C*((∫ x, ∑ k, (a x k)^2 ∂domainMeasure U) + ∑ j, eulerCost (g j) 1) := by
  obtain ⟨ig,eq⟩ := euler_density g nn
  have ia := integrable_finsetSum Finset.univ fun k _ => (hv.2.1 k).integrable_sq
  rw [← eq,← integral_add ia ig,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) ((ia.add ig).const_mul C) ?_)
  filter_upwards [bound] with x hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun k _ => hx k)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact le_rfl

end SpatialRDAttractor.Entry
