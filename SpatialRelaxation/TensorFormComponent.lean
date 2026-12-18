module

public import SpatialRelaxation.NeumannFormInner
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section
namespace SpatialRDAttractor.Entry

/-- Each derivative component is a continuous projection of the form domain. -/
theorem tensor_form_component {n : ℕ} (U : Set (Fin n → ℝ)) (k : Fin n) :
    ∃ J : (neumannForm U) →L[ℝ] DomainL2 U, ∀ u, J u = u.val.snd k :=
  ⟨(PiLp.proj 2 (fun _ : Fin n => DomainL2 U) k).comp
    ((WithLp.sndL 2 ℝ _ _).comp (neumannForm U).subtypeL),fun _ => rfl⟩

/-- Pull back the two arguments of a bounded pairing independently. -/
theorem tensor_pull_pair {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (J K : V →L[ℝ] H)
    (B : H →L[ℝ] H →L[ℝ] ℝ) :
    ∃ A : V →L[ℝ] V →L[ℝ] ℝ, ∀ u v, A u v = B (J u) (K v) :=
  ⟨B.bilinearComp J K,fun _ _ => rfl⟩

end SpatialRDAttractor.Entry
