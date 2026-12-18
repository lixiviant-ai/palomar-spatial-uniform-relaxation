module

public import SpatialRelaxation.EulerGraph
public import SpatialRelaxation.NeumannFormInjective

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

theorem cylGraph_unique {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T : ℝ} (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    {v w : CylJet U T} (hv : v ∈ cylGraph U T) (hw : w ∈ cylGraph U T)
    (eq : v none = w none) : v = w := by
  apply WithLp.ofLp_injective 2
  funext i
  change v i = w i
  cases i with
  | none => exact eq
  | some k =>
    apply Lp.ext
    have ms : MeasurableSet {z | v (some k) z = w (some k) z} :=
      measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    unfold cylMeasure
    apply (Measure.ae_prod_iff_ae_ae ms).mpr
    simp only [cylGraph,mem_ofPred_eq] at hv hw
    filter_upwards [hv,hw] with t ht ht'
    obtain ⟨a,ha,da⟩ := ht.exists_form
    obtain ⟨b,hb,db⟩ := ht'.exists_form
    rw [eq] at ha
    have ab : a = b := form_injective op bd ne (Lp.ext (ha.trans hb.symm))
    subst b
    exact (da k).symm.trans (db k)

end SpatialRDAttractor.Entry
