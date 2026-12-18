module

public import SpatialRelaxation.JordanLift
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry.ModePath

variable {S E : Type*} [Fintype S] [Fintype E] (y : ModePath S)
    (N : Network S E) (q d : S → ℝ) (μ : ℝ) {a b : ℝ}

omit [Fintype E] in
theorem value_ac (ap : 0 ≤ a) (ab : a ≤ b) (bp : 0 < b) :
    AbsolutelyContinuousOnInterval y.value a b := by
  classical
  have sub : uIcc a b ⊆ uIcc 0 b := by
    rw [uIcc_of_le ab,uIcc_of_le bp.le]
    exact Icc_subset_Icc ap le_rfl
  have term (i : S) : AbsolutelyContinuousOnInterval
      (fun t => y.value t i • (Pi.single i (1:ℝ) : S → ℝ)) a b := by
    have c : AbsolutelyContinuousOnInterval (fun _ : ℝ => (Pi.single i (1:ℝ) : S → ℝ)) a b :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((y.ac i b bp).mono sub).smul c
  refine (ac_finset_sum Finset.univ _ (fun i _ => term i)).congr ?_
  intro t _
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

omit [Fintype E] in
theorem lifted_ac (ap : 0 ≤ a) (ab : a ≤ b) (bp : 0 < b) :
    AbsolutelyContinuousOnInterval (fun t => modeLift N q μ (y.value t)) a b :=
  (LinearMap.toContinuousLinearMap (modeLift N q μ)).lipschitzWith.comp_absolutelyContinuousOnInterval
    (y.value_ac ap ab bp)

noncomputable def liftedForce (t : ℝ) :=
  modeLift N q μ (fun i => y.forcing N q d μ i t)

theorem lifted_integrable (ap : 0 ≤ a) (bp : 0 < b) :
    IntegrableOn (y.liftedForce N q d μ) (Ioc a b) := by
  have i : IntegrableOn (fun t i => y.forcing N q d μ i t) (Ioc a b) volume := by
    apply integrable_pi_iff.mpr
    intro i
    exact (y.forcing_local N q d μ i bp).1.mono_set (Ioc_subset_Ioc ap le_rfl)
  exact (LinearMap.toContinuousLinearMap (modeLift N q μ)).integrable_comp i

theorem lifted_variation (ap : 0 ≤ a) (ab : a ≤ b) (bp : 0 < b)
    (mem : ∀ t, 0 ≤ t → μ = 0 → N.meanMode q (y.value t)) :
    modeLift N q μ (y.value b) =
      jordanOperator (N.modeEnd q d μ) (b-a) (modeLift N q μ (y.value a)) +
      ∫ t in Ioc a b, jordanOperator (N.modeEnd q d μ) (b-t) (y.liftedForce N q d μ t) := by
  refine jordan_variation _ ab (y.lifted_ac N q μ ap ab bp)
    (y.lifted_integrable N q d μ ap bp) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (y.equation N q d μ)] with t ht eq
  have tp := ap.trans_lt ht.1
  have der : HasDerivAt y.value
      (blockAction N q d μ (y.value t) + fun i => y.forcing N q d μ i t) t :=
    hasDerivAt_pi.mpr (eq tp)
  rw [← modeLift_block N q μ d (mem t tp.le)]
  unfold liftedForce
  rw [← map_add]
  exact (LinearMap.toContinuousLinearMap (modeLift N q μ)).hasFDerivAt.comp_hasDerivAt t der

end SpatialRDAttractor.Entry.ModePath

