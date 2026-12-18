module

public import SpatialRelaxation.SlowExpansion
public import SpatialRelaxation.SlowRealSum
public import SpatialRelaxation.SlowInput

@[expose] public section
open MeasureTheory Set Real
open scoped ComplexConjugate
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {μ ρ α : ℝ}

omit [Fintype E] in
theorem modeLift_real (N : Network S E) (q : S → ℝ) (μ : ℝ) (x : S → ℝ) :
    modeConj N q μ (modeLift N q μ x) = modeLift N q μ x := by
  apply Subtype.ext
  funext i
  rw [modeConj_apply]
  exact Complex.conj_ofReal _

theorem slowStart_real {v y : ℝ → N.modeSpace q μ}
    (h : WeightedPath (N.modeEnd q d μ) α v y) (gap : ρ < α)
    (vy : modeConj N q μ (y 0) = y 0) (vv : ∀ t, modeConj N q μ (v t) = v t) :
    modeConj N q μ (slowStart (N.modeEnd q d μ) ρ v (y 0)) =
      slowStart (N.modeEnd q d μ) ρ v (y 0) := by
  let A := N.modeEnd q d μ
  let F := fun c : ℂ => if c.re = -ρ then primaryStart A c v (y 0) else 0
  have symm (c : ℂ) (hc : c ∈ jordanSpectrum A) : F (conj c) = modeConj N q μ (F c) := by
    by_cases eq : c.re = -ρ
    · have slow : -α < c.re := by linarith
      obtain ⟨C,cp,b⟩ := jordanPart_backward A α c slow
      have int := (h.tail_estimate hc cp b le_rfl).1
      simp only [F,Complex.conj_re,ite_eq_left eq,primaryStart,map_add,primaryTail]
      rw [← (modeConj N q μ).integral_comp_comm int]
      simp only [A,primary_conj,jordanOperator_conj,vy,vv]
    simp [F,eq]
  have e : slowStart A ρ v (y 0) =
      ∑ c ∈ jordanSpectrum A, if c.re = -ρ then F c else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases he : c.re = -ρ <;> simp [F,he]
  rw [e]
  exact sum_real d ρ F symm

omit [Fintype E] in
theorem real_mode_value {x : N.modeSpace q μ} (h : modeConj N q μ x = x) (i : S) :
    ((x.val i).re : ℂ) = x.val i := by
  have e := congrArg (fun z : N.modeSpace q μ => (z.val i).im) h
  simp only [modeConj_apply,Complex.conj_im] at e
  apply Complex.ext
  · exact Complex.ofReal_re _
  rw [Complex.ofReal_im]
  linarith

end SpatialRDAttractor.Entry

