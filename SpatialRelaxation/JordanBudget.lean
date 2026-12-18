module

public import SpatialRelaxation.JordanTrajectory

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [Fintype E] (N : Network S E) (q d : S → ℝ) (μ : ℝ)

theorem lifted_budget (C : S → ℝ) (cp : ∀ i, 0 < C i) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : ModePath S) (a H : ℝ), 0 ≤ a → 0 ≤ H →
    (∀ i, (∫ t in Ioc a (a+1), |y.forcing N q d μ i t|) ≤ C i*H) →
    (∫ t in Ioc a (a+1), ‖y.liftedForce N q d μ t‖) ≤ K*H := by
  let L := LinearMap.toContinuousLinearMap (modeLift N q μ)
  have cn : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (cp i).le
  refine ⟨‖L‖*(∑ i, C i)+1,by positivity,?_⟩
  intro y a H ap hp h
  let F := fun i t => |y.forcing N q d μ i t|
  have fi (i : S) (_ : i ∈ Finset.univ) : IntegrableOn (F i) (Ioc a (a+1)) volume :=
    IntegrableOn.mono_set (t := Ioc 0 (a+1)) (y.forcing_local N q d μ i (show 0 < a+1 by positivity)).1.abs
      (Ioc_subset_Ioc ap le_rfl)
  have b : (∫ t in Ioc a (a+1), ‖y.liftedForce N q d μ t‖) ≤
      ∫ t in Ioc a (a+1), ‖L‖ * ∑ i, F i t := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_finsetSum _ fi).const_mul _) ?_
    refine ae_of_all _ fun t => ?_
    have pos (i) (_ : i ∈ Finset.univ) : 0 ≤ F i t := abs_nonneg _
    refine (L.le_opNorm (fun i => y.forcing N q d μ i t)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg pos)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum pos (Finset.mem_univ i)
  rw [integral_const_mul,integral_finsetSum _ fi] at b
  have w : (∑ i, ∫ t in Ioc a (a+1), F i t) ≤ (∑ i, C i)*H := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => h i
  calc
    _ ≤ _ := b
    _ ≤ ‖L‖ * ((∑ i, C i)*H) := mul_le_mul_of_nonneg_left w (norm_nonneg L)
    _ = ‖L‖ * (∑ i, C i)*H := (mul_assoc _ _ _).symm
    _ ≤ (‖L‖*(∑ i, C i)+1)*H := mul_le_mul_of_nonneg_right (lt_add_one _).le hp

end SpatialRDAttractor.Entry

