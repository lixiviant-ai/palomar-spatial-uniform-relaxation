module

public import SpatialRelaxation.EulerGraph
public import SpatialRelaxation.NeumannFormEnergy

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)] {T : ℝ}

/-- Package the concentration and its derivatives as a single space-time jet. -/
theorem euler_pack {f : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (mf : MemLp f 2 (cylMeasure U T))
    (ma : ∀ i, MemLp (fun z => a z i) 2 (cylMeasure U T))
    (h : ∀ t, SobolevGradient (domainMeasure U) (fun x => f (t,x)) (fun x i => a (t,x) i)) :
    ∃ v : CylJet U T, v ∈ cylGraph U T ∧ v none = mf.toLp f ∧
      ∀ i, v (some i) = (ma i).toLp (fun z => a z i) := by
  let w : Option (Fin n) → Lp ℝ 2 (cylMeasure U T)
    | none => mf.toLp f
    | some i => (ma i).toLp (fun z => a z i)
  refine ⟨WithLp.toLp 2 w,?_,rfl,fun _ => rfl⟩
  have hs := ae_all_iff.mpr fun i => Measure.ae_ae_of_ae_prod (ma i).coeFn_toLp
  unfold cylGraph
  simp only [mem_ofPred_eq]
  filter_upwards [Measure.ae_ae_of_ae_prod mf.coeFn_toLp,hs] with t hf ha
  obtain ⟨V,hV,dV⟩ := (h t).exists_form
  exact (mem_neumannForm_iff (v := V.val) (hV.trans (Filter.EventuallyEq.symm hf))
    (fun i => (dV i).trans (Filter.EventuallyEq.symm (ha i)))).mp V.property

/-- Replace the value coordinate by any space-time representative while
retaining the gradient coordinates on almost every time slice. -/
theorem euler_unpack (v : CylJet U T) (mem : v ∈ cylGraph U T)
    {f : ℝ × (Fin n → ℝ) → ℝ} (eq : v none =ᵐ[cylMeasure U T] f) :
    ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), SobolevGradient (domainMeasure U)
      (fun x => f (t,x)) (fun x i => v (some i) (t,x)) := by
  unfold cylGraph at mem
  simp only [mem_ofPred_eq] at mem
  filter_upwards [mem,Measure.ae_ae_of_ae_prod eq] with t ht he
  obtain ⟨V,hV,dV⟩ := ht.exists_form
  exact (mem_neumannForm_iff (v := V.val) (hV.trans he) dV).mp V.property

end SpatialRDAttractor.Entry
