module

public import SpatialRelaxation.SlowReal

@[expose] public section

open scoped ComplexConjugate

namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ} {μ : ℝ}

/-- The real structure commutes with the modal flow, by uniqueness of
the orbit through a prescribed initial point. -/
theorem jordanOperator_conj (d : S → ℝ) (t : ℝ) (x : N.modeSpace q μ) :
    modeConj N q μ (jordanOperator (N.modeEnd q d μ) t x) =
      jordanOperator (N.modeEnd q d μ) t (modeConj N q μ x) := by
  let A := N.modeEnd q d μ
  let y := fun u => modeConj N q μ (jordanOperator A u x)
  let f := fun u => jordanOperator A (t-u) (y u)
  have df (u : ℝ) : HasDerivAt f 0 u := by
    have line : HasDerivAt (fun s => jordanOperator A s x) (A (jordanOperator A u x)) u := by
      rw [← jordanOperator_comm]
      simpa only [jordanOperator_apply] using jordanFlow_deriv A x u
    have hy : HasDerivAt y (A (y u) + 0) u := by
      rw [add_zero]
      have h := (modeConj N q μ).hasFDerivAt.comp_hasDerivAt u line
      rw [show modeConj N q μ (A (jordanOperator A u x)) = A (y u) from
        modeConj_end d (jordanOperator A u x)] at h
      exact h
    simpa only [map_zero,f] using jordan_backward A t hy
  have e := is_const_of_deriv_eq_zero (fun u => (df u).differentiableAt)
    (fun u => (df u).deriv) t 0
  simpa only [f,y,sub_self,sub_zero,jordanOperator_zero] using e

theorem sum_real (d : S → ℝ) (ρ : ℝ) (F : ℂ → N.modeSpace q μ)
    (symm : ∀ c ∈ jordanSpectrum (N.modeEnd q d μ), F (conj c) = modeConj N q μ (F c)) :
    modeConj N q μ (∑ c ∈ jordanSpectrum (N.modeEnd q d μ), if c.re = -ρ then F c else 0) =
      ∑ c ∈ jordanSpectrum (N.modeEnd q d μ), if c.re = -ρ then F c else 0 := by
  rw [map_sum]
  refine Finset.sum_nbij' (conj : ℂ →+* ℂ) (conj : ℂ →+* ℂ)
    (fun _ h => jordanSpectrum_conj h) (fun _ h => jordanSpectrum_conj h)
    (fun _ _ => by simp) (fun _ _ => by simp) ?_
  intro c hc
  simp [symm c hc,apply_ite (modeConj N q μ)]

end SpatialRDAttractor.Entry

