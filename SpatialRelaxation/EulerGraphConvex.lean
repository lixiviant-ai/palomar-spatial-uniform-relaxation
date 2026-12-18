module

public import SpatialRelaxation.EulerGraph
public import SpatialRelaxation.NeumannFormEnergy

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

private theorem coe_comb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a b : ℝ) {v w : Lp ℝ 2 μ} {f g : X → ℝ}
    (hv : v =ᵐ[μ] f) (hw : w =ᵐ[μ] g) :
    ⇑(a • v + b • w) =ᵐ[μ] fun x => a • f x + b • g x :=
  (Lp.coeFn_add (a • v) (b • w)).trans
    (((Lp.coeFn_smul a v).trans (hv.const_smul a)).add
      ((Lp.coeFn_smul b w).trans (hw.const_smul b)))

/-- Slice the almost-everywhere linear combination identities before
taking the corresponding linear combination in the Neumann form. -/
theorem cylGraph_convex {n : ℕ} (U : Set (Fin n → ℝ)) (T : ℝ)
    [IsProbabilityMeasure (domainMeasure U)] : Convex ℝ (cylGraph U T) := by
  intro v hv w hw a b _ _ _
  have h (k : Option (Fin n)) : ∀ᵐ z ∂cylMeasure U T,
      (a • v + b • w) k z = a • v k z + b • w k z :=
    coe_comb a b (v := v k) (w := w k) (ae_eq_refl _) (ae_eq_refl _)
  have hs := ae_all_iff.mpr fun k => Measure.ae_ae_of_ae_prod (h k)
  unfold cylGraph at hv hw ⊢
  simp only [mem_ofPred_eq] at hv hw ⊢
  filter_upwards [hv,hw,hs] with t ht ht' he
  obtain ⟨V,hV,dV⟩ := ht.exists_form
  obtain ⟨W,hW,dW⟩ := ht'.exists_form
  refine (mem_neumannForm_iff (v := (a • V + b • W).val) ?_ ?_).mp (a • V + b • W).property
  · exact (coe_comb a b (v := V.val.fst) (w := W.val.fst) hV hW).trans
      (Filter.EventuallyEq.symm (he none))
  · intro i
    exact (coe_comb a b (v := V.val.snd i) (w := W.val.snd i) (dV i) (dW i)).trans
      (Filter.EventuallyEq.symm (he (some i)))

end SpatialRDAttractor.Entry
