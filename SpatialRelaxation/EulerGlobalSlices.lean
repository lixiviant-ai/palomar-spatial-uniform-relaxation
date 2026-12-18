module

public import SpatialRelaxation.EulerGraphUnique

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

theorem euler_global_slices {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    (f : ℝ × (Fin n → ℝ) → ℝ) (g : ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (y : ∀ m : ℕ, Fin n → Lp ℝ 2 (cylMeasure U m))
    (grad : ∀ m : ℕ, ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) m), SobolevGradient (domainMeasure U)
      (fun x => f (t,x)) (fun x k => y m k (t,x)))
    (eq : ∀ (m : ℕ) (k : Fin n), (fun z => g z k) =ᵐ[cylMeasure U m] y m k) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
      (fun x => f (t,x)) (fun x k => g (t,x) k) := by
  have step (m : ℕ) : ∀ᵐ t : ℝ, t ∈ Ico (0:ℝ) m → SobolevGradient (domainMeasure U)
      (fun x => f (t,x)) (fun x k => g (t,x) k) := by
    apply (ae_restrict_iff' measurableSet_Ico).mp
    have same (k : Fin n) : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) m),
        (fun x => g (t,x) k) =ᵐ[domainMeasure U] (fun x => y m k (t,x)) :=
      Measure.ae_ae_of_ae_prod (eq m k)
    filter_upwards [grad m,ae_all_iff.mpr same] with t ht he
    obtain ⟨v,hv,dv⟩ := ht.exists_form
    exact (mem_neumannForm_iff (v := v.val) (a := fun x k => g (t,x) k)
      hv (fun k => (dv k).trans (he k).symm)).mp v.property
  apply (ae_restrict_iff' measurableSet_Ici).mpr
  filter_upwards [ae_all_iff.mpr step] with t ht ht0
  obtain ⟨m,hm⟩ := exists_nat_gt t
  exact ht m ⟨ht0,hm⟩

end SpatialRDAttractor.Entry
