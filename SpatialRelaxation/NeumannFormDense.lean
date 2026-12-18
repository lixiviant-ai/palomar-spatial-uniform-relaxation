module

public import SpatialRelaxation.NeumannForm
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- Smooth compactly supported representatives suffice even for the global
inclusion, since the gradients of such functions also have compact support. -/
theorem form_dense {n : ℕ} (U : Set (Fin n → ℝ)) [IsFiniteMeasure (domainMeasure U)] :
    DenseRange (formInclusion U) := by
  refine (Lp.dense_hasCompactSupport_contDiff (μ := domainMeasure U) (F := ℝ)
    (p := 2) (by norm_num)).mono ?_
  rintro v ⟨g,hg,kg,sg⟩
  have a (i : Fin n) : MemLp (fun x => coordGradient g x i) 2 (domainMeasure U) :=
    ((sg.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (kg.fderiv_apply ℝ (Pi.single i 1))
  let j : JetL2 U := WithLp.toLp 2 (v, WithLp.toLp 2 (fun i => (a i).toLp))
  have mem : j ∈ smoothJets U := ⟨g,sg.of_le (by simp),hg,fun i => (a i).coeFn_toLp⟩
  exact ⟨⟨j,(smoothJets U).le_topologicalClosure mem⟩,rfl⟩

end SpatialRDAttractor.Entry
