module

public import SpatialRelaxation.TensorCoefficients
public import SpatialRelaxation.EulerGridNode
public import SpatialRelaxation.NeumannProduct

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} {lo hi Z M T L : ℝ}

theorem tensor_divergence (D : TensorCoefficients U S lo hi Z)
    {a : ℝ × (Fin n → ℝ) → Fin n → ℝ} {u : ℝ × (Fin n → ℝ) → ℝ}
    (ia : ∀ k, Integrable (fun z => a z k) (cylMeasure U T))
    (grad : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T),
      SobolevGradient (domainMeasure U) (fun x => u (t,x)) (fun x k => a (t,x) k)) :
    let F := fun z => ∑ k, D.b z k * a z k
    Integrable F (cylMeasure U T) ∧ (∫ z, F z ∂cylMeasure U T) = 0 := by
  intro F
  have it (k : Fin n) (_ : k ∈ Finset.univ) :
      Integrable (fun z => D.b z k * a z k) (cylMeasure U T) :=
    (ia k).bdd_mul (c := Z) ((measurable_pi_apply k).comp D.mb).aestronglyMeasurable
      ((D.hb T).mono fun _ h => h k)
  have iF := integrable_finsetSum _ it
  refine ⟨iF,?_⟩
  let _ : IsFiniteMeasure (volume.restrict (Ico (0:ℝ) T)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ico])
  have sub : volume.restrict (Ico (0:ℝ) T) ≤ volume.restrict (Ici (0:ℝ)) :=
    Measure.restrict_mono Ico_subset_Ici_self le_rfl
  have ii : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), ∀ k,
      Integrable (fun x => D.b (t,x) k * a (t,x) k) (domainMeasure U) :=
    ae_all_iff.mpr fun k => (it k (Finset.mem_univ k)).prod_right_ae
  unfold cylMeasure
  rw [integral_prod F iF]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [grad,ae_mono sub D.div,ii] with t ht hdiv hi'
  obtain ⟨w,_,hw⟩ := ht.exists_form
  unfold F
  rw [integral_finsetSum _ (fun k _ => hi' k)]
  refine Eq.trans ?_ (hdiv w)
  refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
  filter_upwards [hw k] with x hx
  rw [hx]

end SpatialRDAttractor.Entry
