module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import SpatialRelaxation.SobolevDefs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

noncomputable section

variable {n : ℕ} (U : Set (Fin n → ℝ))

abbrev DomainL2 := Lp ℝ 2 (domainMeasure U)

abbrev JetL2 := WithLp 2 (DomainL2 U × PiLp 2 (fun _ : Fin n => DomainL2 U))

/-- Ambient C¹ jets whose values and coordinate derivatives are square integrable. -/
def smoothJets : Submodule ℝ (JetL2 U) where
  carrier := {v | ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f ∧
    v.fst =ᵐ[domainMeasure U] f ∧
    ∀ i, v.snd i =ᵐ[domainMeasure U] (fun x => coordGradient f x i)}
  zero_mem' := by
    refine ⟨0,contDiff_const,Lp.coeFn_zero ℝ 2 (domainMeasure U),fun i => ?_⟩
    change ⇑(0 : DomainL2 U) =ᵐ[domainMeasure U] _
    simp [coordGradient]
    exact Lp.coeFn_zero ℝ 2 (domainMeasure U)
  add_mem' := by
    rintro v w ⟨f,hf,a,b⟩ ⟨g,hg,c,d⟩
    refine ⟨f+g,hf.add hg,(Lp.coeFn_add v.fst w.fst).trans (a.add c),fun i => ?_⟩
    refine (Lp.coeFn_add (v.snd i) (w.snd i)).trans (((b i).add (d i)).trans ?_)
    apply Eventually.of_forall
    intro x
    simp [coordGradient,fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  smul_mem' := by
    rintro r v ⟨f,hf,a,b⟩
    refine ⟨r • f,hf.const_smul r,(Lp.coeFn_smul r v.fst).trans (a.const_smul r),fun i => ?_⟩
    refine (Lp.coeFn_smul r (v.snd i)).trans (((b i).const_smul r).trans ?_)
    apply Eventually.of_forall
    intro x
    simp [coordGradient,fderiv_const_smul (hf.differentiable one_ne_zero x)]

/-- The closed graph giving the Neumann form domain its Hilbert norm. -/
def neumannForm : Submodule ℝ (JetL2 U) := (smoothJets U).topologicalClosure

instance : CompleteSpace (neumannForm U) :=
  (Submodule.isClosed_topologicalClosure (smoothJets U)).completeSpace_coe

/-- Forget the derivative components. -/
def formInclusion : neumannForm U →L[ℝ] DomainL2 U :=
  (WithLp.fstL 2 ℝ _ _).comp (neumannForm U).subtypeL

@[simp] theorem formInclusion_apply {U : Set (Fin n → ℝ)} (v : neumannForm U) :
    formInclusion U v = v.val.fst := rfl

end

end SpatialRDAttractor.Entry
