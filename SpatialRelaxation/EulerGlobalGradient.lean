module

public import SpatialRelaxation.EulerGraphUnique

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Glue the gradients on integer horizons. A single exceptional set of
times suffices because there are only countably many horizons. -/
theorem euler_global_gradient {n : ℕ} {U : Set (Fin n → ℝ)}
    [IsProbabilityMeasure (domainMeasure U)]
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (y : ∀ m : ℕ, Fin n → Lp ℝ 2 (cylMeasure U m))
    (f : ℝ × (Fin n → ℝ) → ℝ)
    (grad : ∀ m : ℕ, ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) m),
      SobolevGradient (domainMeasure U) (fun x => f (t,x)) (fun x k => y m k (t,x))) :
    ∃ g : ℝ × (Fin n → ℝ) → Fin n → ℝ, Measurable g ∧
      ∀ (m : ℕ) (k : Fin n), (fun z => g z k) =ᵐ[cylMeasure U m] y m k := by
  let g := fun (z : ℝ × (Fin n → ℝ)) (k : Fin n) => y (⌊z.1⌋₊+1) k z
  have mg (k) : Measurable (fun z => g z k) := by
    have h : Measurable (fun z : (ℝ × (Fin n → ℝ)) × ℕ => y (z.2+1) k z.1) :=
      measurable_from_prod_countable_left fun j => (Lp.stronglyMeasurable (y (j+1) k)).measurable
    exact h.comp (measurable_id.prodMk (Nat.floor_mono.measurable.comp measurable_fst))
  refine ⟨g,Measurable.of_eval mg,?_⟩
  intro m k
  have ms : MeasurableSet {z | g z k = y m k z} :=
    measurableSet_eq_fun (mg k) (Lp.stronglyMeasurable _).measurable
  unfold cylMeasure
  apply (Measure.ae_prod_iff_ae_ae ms).mpr
  have h := ae_all_iff.mpr fun j => ae_imp_of_ae_restrict (grad j)
  filter_upwards [grad m,ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ico] with t ht hj hm
  have tm : t ∈ Ico (0:ℝ) ((⌊t⌋₊+1 : ℕ) : ℝ) := by
    exact ⟨hm.1,by simpa using Nat.lt_floor_add_one t⟩
  obtain ⟨a,ha,da⟩ := (hj _ tm).exists_form
  obtain ⟨b,hb,db⟩ := ht.exists_form
  have eq : a = b := form_injective op bd ne (Lp.ext (ha.trans hb.symm))
  subst b
  exact (da k).symm.trans (db k)

end SpatialRDAttractor.Entry
